import RischTragerBronstein.Mixed.LamTower2

/-!
# Towers over `ℚ(λ₁, …, λₙ)(x)`: several independent constant logarithms (a169)

`log(2x) log(3x) log(5x) log(7x)/x`: after the monomial reading over `log(2x)` the expression has
three constant nodes `log(3/2)`, `log(5/2)`, `log(7/2)`, beyond `lam2Decide` (exactly two).
This file makes a158's `lam2For` generic in the constant field and in the number of constants:

* `frLs` (`frLs_val`), `polyLs` (`polyLs_val`): rational functions and polynomials of `x` over a
  field `R`, the constant nodes of a list `ls : List (UE × R)` read as their partners;
* `atomL1`, `atomL2`, `csL`, `ev_atomL1`, `ev_atomL2`, `genL1`, `genL2`: the atoms of the tower
  nodes and of the constants of the list;
* **`lamLFor`** (`lamLFor_spec`): the shapes of `LamTower.lean` over `R(x)`, correct for any ring
  map `ι : R →+* E` into constants with `ι l = ρ s` for `(s, l) ∈ ls`;
* `QL3 = RFC.RatFuncC (RFC.RatFuncC (RFC.RatFuncC ℚ))` (`λ₁` outermost), the named hypothesis
  **`Lam3Hyp`** (`log c₃` transcendental over `ℚ`, `log c₂` over `ℚ(log c₃)`, `log c₁` over
  `ℚ(log c₃)(log c₂)`, for multiplicatively independent positive `c₁, c₂, c₃`, `baseOK`),
  **`UOKL3`**, **`lam3Decide`**, **`lam3Decide_ok : UOKL3 lam3Decide`** (no axiom);
* the real model: **`lam3_transc_real`** (Schanuel's theorem through
  `algebraicIndependent_real_log`), **`RM.lam3Hyp_real`**, **`RM.uokl3_real`**,
  **`RM.lam3Read_real`** (`RTB.Schanuel.schanuel`, as every real-model theorem).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- The partner of a node in a list of pairs. -/
def lkL {R : Type*} (ls : List (UE × R)) (s : UE) : Option R :=
  (ls.find? fun p ↦ decide (p.1 = s)).map Prod.snd

lemma lkL_spec {R E : Type*} (ls : List (UE × R)) (ρ : UE → E) (ι : R → E)
    (hι : ∀ p ∈ ls, ι p.2 = ρ p.1) {s : UE} {r : R} (h : lkL ls s = some r) : ι r = ρ s := by
  unfold lkL at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hp
  have hq := List.find?_some hp
  simp only [decide_eq_true_eq] at hq
  rw [hι p hm, hq]

namespace UE

/-- A rational function of `x` over a field `R`, the constant nodes of `ls` read as their
partners. -/
def frLs {R : Type*} [Field R] [DecidableEq R] (ls : List (UE × R)) :
    UE → Option (CPoly R × CPoly R)
  | .x => some ([0, 1], [1])
  | .cst q => some ([((q : ℚ) : R)], [1])
  | .add a b => (frLs ls a).bind fun u ↦ (frLs ls b).bind fun v ↦
      some (CPoly.add (CPoly.mul u.1 v.2) (CPoly.mul v.1 u.2), CPoly.mul u.2 v.2)
  | .mul a b => (frLs ls a).bind fun u ↦ (frLs ls b).bind fun v ↦
      some (CPoly.mul u.1 v.1, CPoly.mul u.2 v.2)
  | .neg a => (frLs ls a).bind fun u ↦ some (CPoly.neg u.1, u.2)
  | .inv a => (frLs ls a).bind fun u ↦
      if CPoly.isZero u.1 then none else some (u.2, u.1)
  | .log a => (lkL ls (.log a)).map fun l ↦ ([l], [1])
  | .root _ _ => none
  | .exp _ => none
  | .atan _ => none

lemma frLs_val {R : Type*} [Field R] [DecidableEq R] [CharZero R]
    {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)
    (ls : List (UE × R)) (ι : R →+* E) (hι : ∀ p ∈ ls, ι p.2 = ρ p.1)
    (hinj : ∀ P : R[X], eval₂ ι x P = 0 → P = 0) :
    ∀ (e : UE) (w : CPoly R × CPoly R), frLs ls e = some w →
      toPoly w.2 ≠ 0 ∧ UE.val x ρ e = eval₂ ι x (toPoly w.1) / eval₂ ι x (toPoly w.2)
  | .x, w, h => by
    obtain rfl := Option.some.inj h
    exact ⟨by simp [CPoly.toPoly], by simp [UE.val, CPoly.toPoly]⟩
  | .cst q, w, h => by
    obtain rfl := Option.some.inj h
    exact ⟨by simp [CPoly.toPoly], by simp [UE.val, CPoly.toPoly]⟩
  | .add a b, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frLs_val x ρ ls ι hι hinj a u hu
    obtain ⟨hv0, hvb⟩ := frLs_val x ρ ls ι hι hinj b v hv
    have hu1 : eval₂ ι x (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ ι x (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [UE.val, hua, hvb, toPoly_add, toPoly_mul, toPoly_mul, toPoly_mul, eval₂_add, eval₂_mul,
      eval₂_mul, eval₂_mul]
    field_simp
  | .mul a b, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frLs_val x ρ ls ι hι hinj a u hu
    obtain ⟨hv0, hvb⟩ := frLs_val x ρ ls ι hι hinj b v hv
    have hu1 : eval₂ ι x (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ ι x (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [UE.val, hua, hvb, toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul]
    field_simp
  | .neg a, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frLs_val x ρ ls ι hι hinj a u hu
    exact ⟨hu0, by rw [UE.val, hua, toPoly_neg, eval₂_neg, neg_div]⟩
  | .inv a, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frLs_val x ρ ls ι hι hinj a u hu
    have hn0 : toPoly u.1 ≠ 0 := fun h0 ↦ hz ((CPoly.isZero_iff _).mpr h0)
    exact ⟨hn0, by rw [UE.val, hua, inv_div]⟩
  | .log a, w, h => by
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    rw [UE.val, ← lkL_spec ls ρ ι hι hl]
    simp [CPoly.toPoly]
  | .root _ _, _, h | .exp _, _, h | .atan _, _, h => by cases h

/-- A polynomial in `x` over a field `R`, the constant nodes of `ls` read as their partners. -/
def polyLs {R : Type*} [Field R] [DecidableEq R] (ls : List (UE × R)) : UE → Option (CPoly R)
  | .x => some [0, 1]
  | .cst q => some [((q : ℚ) : R)]
  | .add a b => (polyLs ls a).bind fun p ↦ (polyLs ls b).bind fun q ↦ some (CPoly.add p q)
  | .mul a b => (polyLs ls a).bind fun p ↦ (polyLs ls b).bind fun q ↦ some (CPoly.mul p q)
  | .neg a => (polyLs ls a).bind fun p ↦ some (CPoly.neg p)
  | .inv a => (polyLs ls a).bind fun p ↦
      match trim p with
      | [c] => some [c⁻¹]
      | _ => none
  | .log a => (lkL ls (.log a)).map fun l ↦ [l]
  | .root _ _ => none
  | .exp _ => none
  | .atan _ => none

lemma polyLs_val {R : Type*} [Field R] [DecidableEq R] [CharZero R]
    {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)
    (ls : List (UE × R)) (ι : R →+* E) (hι : ∀ p ∈ ls, ι p.2 = ρ p.1) :
    ∀ (a : UE) (p : CPoly R), polyLs ls a = some p → UE.val x ρ a = eval₂ ι x (toPoly p)
  | .x, p, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val, CPoly.toPoly]
  | .cst q, p, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val, CPoly.toPoly]
  | .add a b, p, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyLs_val x ρ ls ι hι a u hu, polyLs_val x ρ ls ι hι b v hv, toPoly_add,
      eval₂_add]
  | .mul a b, p, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyLs_val x ρ ls ι hι a u hu, polyLs_val x ρ ls ι hι b v hv, toPoly_mul,
      eval₂_mul]
  | .neg a, p, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyLs_val x ρ ls ι hι a u hu, toPoly_neg, eval₂_neg]
  | .inv a, p, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    have hv := polyLs_val x ρ ls ι hι a u hu
    split at h
    · rename_i c hc
      obtain rfl := Option.some.inj h
      have ht : toPoly u = C c := by rw [← toPoly_trim, hc]; simp [CPoly.toPoly]
      rw [UE.val, hv, ht, eval₂_C]
      simp [CPoly.toPoly]
    · cases h
  | .log a, p, h => by
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, ← lkL_spec ls ρ ι hι hl]
    simp [CPoly.toPoly]
  | .root _ _, _, h | .exp _, _, h | .atan _, _, h => by cases h

end UE

/-! ### Atoms: the tower nodes, then the constants of the list -/

/-- The position of a node in a list. -/
def idxL : List UE → UE → Option ℕ
  | [], _ => none
  | r :: rs, s => if s = r then some 0 else (idxL rs s).map (· + 1)

lemma idxL_spec {R E : Type*} [Zero R] (ρ : UE → E) (ι : R → E) :
    ∀ (ls : List (UE × R)), (∀ p ∈ ls, ι p.2 = ρ p.1) →
      ∀ (s : UE) (n : ℕ), idxL (ls.map Prod.fst) s = some n →
        ι ((ls.map Prod.snd).getD n 0) = ρ s
  | [], _, s, n, h => by cases h
  | p :: ls, hι, s, n, h => by
    simp only [List.map_cons, idxL] at h
    split_ifs at h with hs
    · obtain rfl := Option.some.inj h
      simp only [List.map_cons, List.getD_cons_zero]
      rw [hι p (List.mem_cons_self ..), hs]
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.map_cons, List.getD_cons_succ]
      exact idxL_spec ρ ι ls (fun q hq ↦ hι q (List.mem_cons_of_mem _ hq)) s m hm

/-- The constants of the list, by position. -/
def csL {R : Type*} [Zero R] (ls : List (UE × R)) (n : ℕ) : R := (ls.map Prod.snd).getD n 0

/-- Atoms with one tower node: `1 ↦ t₁`, `n + 2 ↦` the `n`-th constant. -/
def atomL1 (rs : List UE) (t₁ : UE) (s : UE) : Option ℕ :=
  if s = t₁ then some 1 else (idxL rs s).map (· + 2)

/-- Atoms with two tower nodes: `1 ↦ t₁`, `2 ↦ t₂`, `n + 3 ↦` the `n`-th constant. -/
def atomL2 (rs : List UE) (t₁ t₂ : UE) (s : UE) : Option ℕ :=
  if s = t₁ then some 1 else if s = t₂ then some 2 else (idxL rs s).map (· + 3)

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma genL1 (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (e t : UE) (rs : List UE)
    (hsub : ∀ s ∈ e.nodes, s ∈ rs ∨ s = t) (hrs : ∀ s ∈ rs, (ρ s)′ = 0)
    (hG : Gen Kc x ρ e) :
    ∀ z : E, z ∈ Subfield.closure (({x, ρ t} : Set E) ∪ {c : E | c′ = 0}) := by
  intro z
  refine Subfield.closure_le.mpr ?_ (hG z)
  rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
  · exact Subfield.subset_closure (Or.inr (by
      change (algebraMap Kc E k)′ = 0; rw [deriv_algebraMap, hC, map_zero]))
  · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
  · rcases hsub s hs with h | rfl
    · exact Subfield.subset_closure (Or.inr (hrs s h))
    · exact Subfield.subset_closure (Or.inl (Or.inr rfl))

lemma genL2 (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (e t₁ t₂ : UE) (rs : List UE)
    (hsub : ∀ s ∈ e.nodes, s ∈ rs ∨ s = t₁ ∨ s = t₂) (hrs : ∀ s ∈ rs, (ρ s)′ = 0)
    (hG : Gen Kc x ρ e) :
    ∀ z : E, z ∈ Subfield.closure (({x, ρ t₁, ρ t₂} : Set E) ∪ {c : E | c′ = 0}) := by
  intro z
  refine Subfield.closure_le.mpr ?_ (hG z)
  rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
  · exact Subfield.subset_closure (Or.inr (by
      change (algebraMap Kc E k)′ = 0; rw [deriv_algebraMap, hC, map_zero]))
  · exact Subfield.subset_closure (Or.inl (Set.mem_insert _ _))
  · rcases hsub s hs with h | rfl | rfl
    · exact Subfield.subset_closure (Or.inr (hrs s h))
    · exact Subfield.subset_closure (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact Subfield.subset_closure
        (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))

lemma ev_atomL1 {R : Type*} [Field R] (ι : R →+* E) (x : E) (ρ : UE → E)
    (ls : List (UE × R)) (hι : ∀ p ∈ ls, ι p.2 = ρ p.1) (t₁ : UE)
    (e : UE) (tr : ME) (ht : toMEc (atomL1 (ls.map Prod.fst) t₁) e = some tr) :
    tr.ev (Tower.envE ι x (ρ t₁) (csL ls)) = UE.val x ρ e := by
  refine toMEc_val x ρ _ _ rfl ?_ e tr ht
  intro s k hs
  unfold atomL1 at hs
  split_ifs at hs with g1
  · obtain rfl := Option.some.inj hs; rw [g1]; rfl
  · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact idxL_spec ρ ι ls hι s n hn

lemma ev_atomL2 {R : Type*} [Field R] (ι : R →+* E) (x : E) (ρ : UE → E)
    (ls : List (UE × R)) (hι : ∀ p ∈ ls, ι p.2 = ρ p.1) (t₁ t₂ : UE)
    (e : UE) (tr : ME) (ht : toMEc (atomL2 (ls.map Prod.fst) t₁ t₂) e = some tr) :
    tr.ev (Tower.envEE ι x (ρ t₁) (ρ t₂) (csL ls)) = UE.val x ρ e := by
  refine toMEc_val x ρ _ _ rfl ?_ e tr ht
  intro s k hs
  unfold atomL2 at hs
  split_ifs at hs with g1 g2
  · obtain rfl := Option.some.inj hs; rw [g1]; rfl
  · obtain rfl := Option.some.inj hs; rw [g2]; rfl
  · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact idxL_spec ρ ι ls hι s n hn

end Spec

/-! ### The decision over `R(x)` -/

/-- The shapes of `LamTower.lean` over `R(x)`, the constant nodes of `ls` read as elements of
`R` (a158's `lam2For` for any constant field and any number of constants). -/
def lamLFor {R : Type} [Field R] [DecidableEq R] [CharZero R] [HasNatTest R] [HasRatRoots R]
    (ls : List (UE × R)) (sh : PKKShape) (e : UE) : Option Bool :=
  let rs := ls.map Prod.fst
  let cs := csL ls
  match sh with
  | .one isA u =>
    (UE.frLs ls u).bind fun w ↦
      let η := etaCR isA w
      let Iη := CPoly.integrateRational η.1 η.2
      if etaCOK isA w η && CPoly.rationalCheck η.1 η.2 Iη && !CPoly.isZero Iη.r then
        (toMEc (atomL1 rs (primNodeNF isA u)) e).map fun tr ↦
          Tower.decidePrim η.1 η.2 Iη cs tr
      else none
  | .exp1 _ => none
  | .hexp1 arg =>
    (UE.frLs ls arg).bind fun w ↦
      let η := etaExpR w
      let μ := Tower.hexpMuR η.1 η.2
      if etaExpOK w η && (Tower.Tower2Spec.hyperexp η.1 η.2 μ).certs then
        (toMEc (atomL1 rs (.exp arg : UE)) e).map fun tr ↦
          Tower.decideHexpNF η.1 η.2 μ cs tr
      else none
  | .two isA₁ u₁ isA₂ u₂ =>
    (UE.frLs ls u₁).bind fun w₁ ↦ (UE.frLs ls u₂).bind fun w₂ ↦
      let η₁ := etaCR isA₁ w₁
      let η₂ := etaCR isA₂ w₂
      let I₁ := CPoly.integrateRational η₁.1 η₁.2
      let I₂ := CPoly.integrateRational η₂.1 η₂.2
      let sp := Tower.Tower3Spec.prim2 η₁.1 η₁.2 η₂.1 η₂.2 I₁ I₂
      if etaCOK isA₁ w₁ η₁ && etaCOK isA₂ w₂ η₂ && sp.certs then
        (toMEc (atomL2 rs (primNodeNF isA₁ u₁) (primNodeNF isA₂ u₂)) e).map fun tr ↦
          Tower.decide3 sp cs tr
      else none
  | .ep isA u arg =>
    (UE.frLs ls u).bind fun w ↦ (UE.polyLs ls arg).bind fun a ↦
      let η := etaCR isA w
      let Iη := CPoly.integrateRational η.1 η.2
      let sp := Tower.Tower3Spec.expPrim η.1 η.2 Iη a
      if etaCOK isA w η && sp.certs then
        (toMEc (atomL2 rs (primNodeNF isA u) (.exp arg : UE)) e).map fun tr ↦
          Tower.decide3 sp cs tr
      else none
  | .exp2 _ _ => none
  | .hp isA u arg =>
    (UE.frLs ls u).bind fun w₁ ↦ (UE.frLs ls arg).bind fun w₂ ↦
      let η := etaCR isA w₁
      let Iη := CPoly.integrateRational η.1 η.2
      let G := etaExpR w₂
      let μ := Tower.hexpMuR G.1 G.2
      let sp := Tower.Tower3Spec.hexpPrim η.1 η.2 Iη G.1 G.2 μ
      if etaCOK isA w₁ η && etaExpOK w₂ G && sp.certs then
        (toMEc (atomL2 rs (primNodeNF isA u) (.exp arg : UE)) e).map fun tr ↦
          Tower.decide3 sp cs tr
      else none
  | .eh argH argE =>
    (UE.frLs ls argH).bind fun w₁ ↦ (UE.polyLs ls argE).bind fun a ↦
      let H := etaExpR w₁
      let μ := Tower.hexpMuR H.1 H.2
      let sp := Tower.Tower3Spec.expHexp H.1 H.2 μ a
      if etaExpOK w₁ H && sp.certs then
        (toMEc (atomL2 rs (.exp argH : UE) (.exp argE : UE)) e).map fun tr ↦
          Tower.decide3 sp cs tr
      else none


section SpecL

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- (the eight shapes, as `lam2For_spec`)
/-- **Correctness of `lamLFor`** over `R(x)`, given a ring map `ι : R →+* E` into the constants
that sends each constant of the list to the value of its node. -/
theorem lamLFor_spec {R : Type} [Field R] [DecidableEq R] [CharZero R] [HasNatTest R]
    [HasRatRoots R] (ls : List (UE × R)) (sh : PKKShape) (e : UE) (ans : Bool)
    (h : lamLFor ls sh e = some ans)
    (hsub : ∀ s ∈ e.nodes, s ∈ ls.map Prod.fst ∨ s ∈ sh.nodes)
    (hmem : ∀ s ∈ sh.nodes, s ∈ e.nodes)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (ι : R →+* E) (hι : ∀ p ∈ ls, ι p.2 = ρ p.1)
    (hιc : ∀ r, (ι r)′ = 0) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  have hrs : ∀ s ∈ ls.map Prod.fst, (ρ s)′ = 0 := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    rw [← hι p hp]; exact hιc _
  letI : Differential R := ⟨0⟩
  have hinj : ∀ P : R[X], eval₂ ι x P = 0 → P = 0 :=
    fun P hP ↦ Tower.transc_x (R := R) (fun _ ↦ rfl) ι hιc x hx P hP
  have hpl : ∀ (a : UE) (p : CPoly R), UE.polyLs ls a = some p →
      UE.val x ρ a = eval₂ ι x (toPoly p) :=
    fun a p hp ↦ UE.polyLs_val x ρ ls ι hι a p hp
  have hs1 : ∀ t : UE, sh.nodes = [t] → ∀ s ∈ e.nodes, s ∈ ls.map Prod.fst ∨ s = t := by
    intro t ht s hs
    rcases hsub s hs with h' | h'
    · exact Or.inl h'
    · rw [ht] at h'; exact Or.inr (List.mem_singleton.mp h')
  have hs2 : ∀ t₁ t₂ : UE, sh.nodes = [t₁, t₂] →
      ∀ s ∈ e.nodes, s ∈ ls.map Prod.fst ∨ s = t₁ ∨ s = t₂ := by
    intro t₁ t₂ ht s hs
    rcases hsub s hs with h' | h'
    · exact Or.inl h'
    · rw [ht] at h'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      exact Or.inr h'
  unfold lamLFor at h
  cases sh with
  | one isA u =>
    dsimp only at h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨hok, hrc⟩, hr0⟩ := hchk
    obtain ⟨hw0, hwv⟩ := UE.frLs_val x ρ ls ι hι hinj u w hw
    have hm : primNodeNF isA u ∈ e.nodes := hmem _ (List.mem_singleton.mpr rfl)
    have htd := etaC_deriv x ρ hx ι hιc hinj isA u w _ hw0 hwv hok e hR hm
    have key := Tower.decidePrim_spec (R := R) (L := E) (fun _ ↦ rfl) _ _ _ hrc hr0
      ι x (ρ (primNodeNF isA u)) hιc hx htd
      (genL1 hC x ρ e _ _ (hs1 _ rfl) hrs hG) (csL ls) tr
    rw [ev_atomL1 ι x ρ ls hι _ e tr htr] at key
    exact key.symm
  | exp1 arg => cases h
  | hexp1 arg =>
    dsimp only at h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hcert⟩ := hchk
    obtain ⟨hw0, hwv⟩ := UE.frLs_val x ρ ls ι hι hinj arg w hw
    have hm : UE.exp arg ∈ e.nodes := hmem _ (List.mem_singleton.mpr rfl)
    have htd := etaExpK_deriv x ρ hx ι hιc hinj arg w _ hw0 hwv hok e hR hm
    have hτ0 := (hR.2.1 arg hm).2
    have key := Tower.decideHexpNF_spec (R := R) (L := E) (fun _ ↦ rfl) _ _ _ hcert
      ι x (ρ (.exp arg)) hιc hx htd hτ0 (genL1 hC x ρ e _ _ (hs1 _ rfl) hrs hG)
      (csL ls) tr
    rw [ev_atomL1 ι x ρ ls hι _ e tr htr] at key
    exact key.symm
  | two isA₁ u₁ isA₂ u₂ =>
    dsimp only at h
    obtain ⟨w₁, hw₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w₂, hw₂, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hok₁, hok₂⟩, hcert⟩ := hchk
    obtain ⟨hw₁0, hw₁v⟩ := UE.frLs_val x ρ ls ι hι hinj u₁ w₁ hw₁
    obtain ⟨hw₂0, hw₂v⟩ := UE.frLs_val x ρ ls ι hι hinj u₂ w₂ hw₂
    have hm₁ : primNodeNF isA₁ u₁ ∈ e.nodes := hmem _ (List.mem_cons_self ..)
    have hm₂ : primNodeNF isA₂ u₂ ∈ e.nodes :=
      hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaC_deriv x ρ hx ι hιc hinj isA₁ u₁ w₁ _ hw₁0 hw₁v hok₁ e hR hm₁
    have ht₂ := etaC_deriv x ρ hx ι hιc hinj isA₂ u₂ w₂ _ hw₂0 hw₂v hok₂ e hR hm₂
    have key := Tower.decide3_prim2_spec (R := R) (L := E) (fun _ ↦ rfl) _ _ _ _ _ _
      hcert ι x (ρ (primNodeNF isA₁ u₁)) (ρ (primNodeNF isA₂ u₂)) hιc hx ht₁ ht₂
      (genL2 hC x ρ e _ _ _ (hs2 _ _ rfl) hrs hG) (csL ls) tr
    rw [ev_atomL2 ι x ρ ls hι _ _ e tr htr] at key
    exact key.symm
  | ep isA u arg =>
    dsimp only at h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hcert⟩ := hchk
    obtain ⟨hw0, hwv⟩ := UE.frLs_val x ρ ls ι hι hinj u w hw
    have hm₁ : primNodeNF isA u ∈ e.nodes := hmem _ (List.mem_cons_self ..)
    have hm₂ : UE.exp arg ∈ e.nodes :=
      hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaC_deriv x ρ hx ι hιc hinj isA u w _ hw0 hwv hok e hR hm₁
    have hτ := hR.2.1 arg hm₂
    have ht₂ : (ρ (.exp arg))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg) := by
      rw [hτ.1, hpl arg a ha, deriv_eval₂_const ι hιc x hx]
    have key := Tower.decide3_expPrim_spec (R := R) (L := E) (fun _ ↦ rfl) _ _ _ a
      hcert ι x (ρ (primNodeNF isA u)) (ρ (.exp arg)) hιc hx ht₁ ht₂ hτ.2
      (genL2 hC x ρ e _ _ _ (hs2 _ _ rfl) hrs hG) (csL ls) tr
    rw [ev_atomL2 ι x ρ ls hι _ _ e tr htr] at key
    exact key.symm
  | exp2 arg₁ arg₂ => cases h
  | hp isA u arg =>
    dsimp only at h
    obtain ⟨w₁, hw₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w₂, hw₂, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hok₁, hok₂⟩, hcert⟩ := hchk
    obtain ⟨hw₁0, hw₁v⟩ := UE.frLs_val x ρ ls ι hι hinj u w₁ hw₁
    obtain ⟨hw₂0, hw₂v⟩ := UE.frLs_val x ρ ls ι hι hinj arg w₂ hw₂
    have hm₁ : primNodeNF isA u ∈ e.nodes := hmem _ (List.mem_cons_self ..)
    have hm₂ : UE.exp arg ∈ e.nodes :=
      hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaC_deriv x ρ hx ι hιc hinj isA u w₁ _ hw₁0 hw₁v hok₁ e hR hm₁
    have ht₂ := etaExpK_deriv x ρ hx ι hιc hinj arg w₂ _ hw₂0 hw₂v hok₂ e hR hm₂
    have hcert' := hcert
    simp only [Tower.Tower3Spec.certs, Bool.and_eq_true, Bool.not_eq_true'] at hcert'
    have h₁0 : ρ (primNodeNF isA u) ≠ 0 :=
      prim_ne_zero_of_cert ι x _ hinj _ _ _ hcert'.1.1.1.1.1 hcert'.1.1.1.1.2 ht₁
    have h₂0 := (hR.2.1 arg hm₂).2
    have key := Tower.decide3_hexpPrim_spec (R := R) (L := E) (fun _ ↦ rfl)
      _ _ _ _ _ _ hcert ι x (ρ (primNodeNF isA u)) (ρ (.exp arg)) hιc hx ht₁ ht₂ h₁0 h₂0
      (genL2 hC x ρ e _ _ _ (hs2 _ _ rfl) hrs hG) (csL ls) tr
    rw [ev_atomL2 ι x ρ ls hι _ _ e tr htr] at key
    exact key.symm
  | eh argH argE =>
    dsimp only at h
    obtain ⟨w₁, hw₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok₁, hcert⟩ := hchk
    obtain ⟨hw₁0, hw₁v⟩ := UE.frLs_val x ρ ls ι hι hinj argH w₁ hw₁
    have hm₁ : UE.exp argH ∈ e.nodes := hmem _ (List.mem_cons_self ..)
    have hm₂ : UE.exp argE ∈ e.nodes :=
      hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaExpK_deriv x ρ hx ι hιc hinj argH w₁ _ hw₁0 hw₁v hok₁ e hR hm₁
    have hτ₁ := hR.2.1 argH hm₁
    have hτ₂ := hR.2.1 argE hm₂
    have ht₂ : (ρ (.exp argE))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp argE) := by
      rw [hτ₂.1, hpl argE a ha, deriv_eval₂_const ι hιc x hx]
    have key := Tower.decide3_expHexp_spec (R := R) (L := E) (fun _ ↦ rfl)
      _ _ _ a hcert ι x (ρ (.exp argH)) (ρ (.exp argE)) hιc hx ht₁ ht₂ hτ₁.2 hτ₂.2
      (genL2 hC x ρ e _ _ _ (hs2 _ _ rfl) hrs hG) (csL ls) tr
    rw [ev_atomL2 ι x ρ ls hι _ _ e tr htr] at key
    exact key.symm

end SpecL

/-! ### Three constant logarithms: `ℚ(λ₃)(λ₂)(λ₁)` -/

/-- The field `ℚ(λ₃)(λ₂)(λ₁)`. -/
abbrev QL3 := RFC.RatFuncC QL2

/-- `λ₁`, the outer variable. -/
def lam3L1 : QL3 := RFC.tvar

/-- `λ₂`. -/
def lam3L2 : QL3 := algebraMap QL2 QL3 RFC.tvar

/-- `λ₃`, the inner variable. -/
def lam3L3 : QL3 := algebraMap QL2 QL3 (algebraMap (RFC.RatFuncC ℚ) QL2 RFC.tvar)

/-- **The named hypothesis**: for multiplicatively independent positive rationals `c₁`, `c₂`,
`c₃` whose logarithms are nodes, `log c₃` is transcendental over `ℚ`, `log c₂` over
`ℚ(log c₃)` and `log c₁` over `ℚ(log c₃)(log c₂)` (i.e. the three are algebraically
independent; true of the real logarithms by Schanuel's theorem, `RM.lam3Hyp_real`). -/
def Lam3Hyp {E : Type*} [Field E] [CharZero E] (ρ : UE → E) (e : UE) : Prop :=
  ∀ c₁ c₂ c₃ : ℚ, UE.log (.cst c₁) ∈ e.nodes → UE.log (.cst c₂) ∈ e.nodes →
    UE.log (.cst c₃) ∈ e.nodes → baseOK [c₁, c₂, c₃] = true →
    ∃ (h₃ : RFC.Transc (algebraMap ℚ E) (ρ (.log (.cst c₃))))
      (h₂ : RFC.Transc (RFC.evalHom h₃) (ρ (.log (.cst c₂)))),
      RFC.Transc (RFC.evalHom h₂) (ρ (.log (.cst c₁)))

/-- A decision function correct on every realization satisfying `Lam3Hyp`. -/
def UOKL3 (D : UE → Option Bool) : Prop :=
  ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
    ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
    [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
    (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
    ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
    Lam3Hyp ρ e₀ →
    (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀))

/-- The list of the three constants. -/
def lam3Ls (c₁ c₂ c₃ : ℚ) : List (UE × QL3) :=
  [(.log (.cst c₁), lam3L1), (.log (.cst c₂), lam3L2), (.log (.cst c₃), lam3L3)]

/-- **Towers of height one or two over `ℚ(λ₁, λ₂, λ₃)(x)`**, `λᵢ = log cᵢ` (exactly three
constant logarithm nodes, `c₁`, `c₂`, `c₃` positive and multiplicatively independent,
`baseOK`): the shapes of `lamShapesOf` read from the other nodes, the first that answers. -/
def lam3Decide (e : UE) : Option Bool :=
  let ns := e.nodes.eraseDups
  match lam2Consts ns with
  | [c₁, c₂, c₃] =>
    if baseOK [c₁, c₂, c₃] then
      let ts := ns.filter fun s ↦ !decide (s = .log (.cst c₁)) && !decide (s = .log (.cst c₂))
        && !decide (s = .log (.cst c₃))
      (lamShapesOf ts).findSome? fun sh ↦
        if (sh.nodes.all fun s ↦ decide (s ∈ ts)) && (ts.all fun s ↦ decide (s ∈ sh.nodes))
        then lamLFor (lam3Ls c₁ c₂ c₃) sh e else none
    else none
  | _ => none

/-- **`lam3Decide` is correct under `Lam3Hyp`** (`UOKL3`). -/
theorem lam3Decide_ok : UOKL3 lam3Decide := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG hH
  unfold lam3Decide at h
  dsimp only at h
  split at h
  · rename_i c₁ c₂ c₃ hcs
    split_ifs at h with hb
    obtain ⟨sh, -, hsh⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at hsh with hnd
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnd
    obtain ⟨hA, hB⟩ := hnd
    have hm₁ : UE.log (.cst c₁) ∈ e.nodes :=
      List.mem_eraseDups.mp (mem_lam2Consts (by rw [hcs]; exact List.mem_cons_self ..))
    have hm₂ : UE.log (.cst c₂) ∈ e.nodes :=
      List.mem_eraseDups.mp (mem_lam2Consts (by rw [hcs]; simp))
    have hm₃ : UE.log (.cst c₃) ∈ e.nodes :=
      List.mem_eraseDups.mp (mem_lam2Consts (by rw [hcs]; simp))
    have hd : ∀ c : ℚ, UE.log (.cst c) ∈ e.nodes → (ρ (.log (.cst c)))′ = 0 := by
      intro c hc
      rw [(hR.2.2.1 (.cst c) hc).1]
      change ((c : F'))′ / (c : F') = 0
      rw [Differential.deriv_ratCast_L, zero_div]
    obtain ⟨h₃, h₂, h₁⟩ := hH c₁ c₂ c₃ hm₁ hm₂ hm₃ hb
    have hMc3 : ∀ k, (RFC.evalHom h₃ k)′ = 0 := fun k ↦ evalHom_deriv _ (hd c₃ hm₃) h₃ k
    have hMc2 : ∀ k, (RFC.evalHom h₂ k)′ = 0 :=
      fun k ↦ evalHomG_deriv _ hMc3 _ (hd c₂ hm₂) h₂ k
    have hιc : ∀ r, (RFC.evalHom h₁ r)′ = 0 :=
      fun r ↦ evalHomG_deriv _ hMc2 _ (hd c₁ hm₁) h₁ r
    refine lamLFor_spec (lam3Ls c₁ c₂ c₃) sh e ans hsh (fun s hs ↦ ?_) (fun s hs ↦ ?_) hC x ρ
      hx hR hG (RFC.evalHom h₁) ?_ hιc
    · have hs' : s ∈ e.nodes.eraseDups := List.mem_eraseDups.mpr hs
      by_cases hs₁ : s = .log (.cst c₁)
      · left; rw [hs₁]; simp [lam3Ls]
      · by_cases hs₂ : s = .log (.cst c₂)
        · left; rw [hs₂]; simp [lam3Ls]
        · by_cases hs₃ : s = .log (.cst c₃)
          · left; rw [hs₃]; simp [lam3Ls]
          · right
            refine hB s (List.mem_filter.mpr ⟨hs', ?_⟩)
            simp [hs₁, hs₂, hs₃]
    · exact List.mem_eraseDups.mp (List.mem_filter.mp (hA s hs)).1
    · intro p hp
      simp only [lam3Ls, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact RFC.evalHom_tvar h₁
      · change RFC.evalHom h₁ (algebraMap QL2 QL3 RFC.tvar) = _
        rw [RFC.evalHom_cst, RFC.evalHom_tvar]
      · change RFC.evalHom h₁ (algebraMap QL2 QL3 (algebraMap (RFC.RatFuncC ℚ) QL2 RFC.tvar)) = _
        rw [RFC.evalHom_cst, RFC.evalHom_cst, RFC.evalHom_tvar]
  · cases h

/-! ### The functions: `Lam3Hyp` by Schanuel's theorem -/

section Real

variable {E : Type*} [Field E] [CharZero E] [Algebra ℝ E]

/-- `log c₁`, `log c₂`, `log c₃` algebraically independent in `E`. -/
lemma algIndep_log₃_E {c : Fin 3 → ℚ} (hpos : ∀ i, 0 < c i)
    (hind : ∀ k : Fin 3 → ℤ, ∏ i, c i ^ k i = 1 → k = 0) :
    AlgebraicIndependent ℚ (fun i ↦ algebraMap ℝ E (Real.log (c i))) :=
  (RTB.Schanuel.algebraicIndependent_real_log c hpos hind).map'
    (f := (algebraMap ℝ E).toRatAlgHom) (algebraMap ℝ E).injective

/-- **The three constants of `lam3Decide`** (`ℚ(λ₃)(λ₂)(λ₁)`): `log c₃` transcendental over
`ℚ`, `log c₂` over `ℚ(log c₃)`, `log c₁` over `ℚ(log c₃)(log c₂)`, for multiplicatively
independent positive rationals (from Schanuel's theorem). -/
theorem lam3_transc_real {c : Fin 3 → ℚ} (hpos : ∀ i, 0 < c i)
    (hind : ∀ k : Fin 3 → ℤ, ∏ i, c i ^ k i = 1 → k = 0) :
    ∃ (h₃ : RFC.Transc (algebraMap ℚ E) (algebraMap ℝ E (Real.log (c 2))))
      (h₂ : RFC.Transc (RFC.evalHom h₃) (algebraMap ℝ E (Real.log (c 1)))),
      RFC.Transc (RFC.evalHom h₂) (algebraMap ℝ E (Real.log (c 0))) := by
  set v : Fin 3 → E := fun i ↦ algebraMap ℝ E (Real.log (c i)) with hv
  have hA : AlgebraicIndependent ℚ v := algIndep_log₃_E hpos hind
  -- `λ₃` over `ℚ`
  have h3t : Transcendental ℚ (v 2) := hA.transcendental 2
  have h₃ : RFC.Transc (algebraMap ℚ E) (v 2) := fun P hP h0 ↦ h3t ⟨P, hP, by rwa [aeval_def]⟩
  -- `λ₂` over `ℚ(λ₃)`
  set F₃ := IntermediateField.adjoin ℚ ({v 2} : Set E)
  have h2t : Transcendental F₃ (v 1) := by
    have ht := hA.transcendental_adjoin (s := {2}) (i := 1) (by decide)
    have hs : (v '' {2} : Set E) = {v 2} := by simp
    rw [hs] at ht
    exact IntermediateField.transcendental_adjoin_iff.mpr ht
  have hmem3 : ∀ y, RFC.evalHom h₃ y ∈ F₃ := by
    intro y
    induction y using Quotient.inductionOn with
    | h a =>
      rw [RFC.evalHom_quot]
      have hp : ∀ p : ℚ[X], p.eval₂ (algebraMap ℚ E) (v 2) ∈ F₃ := fun p ↦ by
        rw [← aeval_def]
        exact IntermediateField.algebra_adjoin_le_adjoin ℚ ({v 2} : Set E)
          (Polynomial.aeval_mem_adjoin_singleton ℚ (v 2))
      exact div_mem (hp _) (hp _)
  have h₂ : RFC.Transc (RFC.evalHom h₃) (v 1) := by
    let ψ : RFC.RatFuncC ℚ →+* F₃ := (RFC.evalHom h₃).codRestrict F₃ hmem3
    have hψ : (algebraMap F₃ E).comp ψ = RFC.evalHom h₃ := by ext y; rfl
    intro P hP h0
    apply h2t
    refine ⟨P.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).mpr hP, ?_⟩
    rw [aeval_def, Polynomial.eval₂_map, hψ]
    exact h0
  refine ⟨h₃, h₂, ?_⟩
  -- `λ₁` over `ℚ(λ₃)(λ₂)`
  set F₂ := IntermediateField.adjoin ℚ ({v 1, v 2} : Set E)
  have h1t : Transcendental F₂ (v 0) := by
    have ht := hA.transcendental_adjoin (s := {1, 2}) (i := 0) (by decide)
    have hs : (v '' {1, 2} : Set E) = {v 1, v 2} := by simp [Set.image_insert_eq]
    rw [hs] at ht
    exact IntermediateField.transcendental_adjoin_iff.mpr ht
  have hv1 : v 1 ∈ F₂ := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hv2 : v 2 ∈ F₂ :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hmem3' : ∀ y, RFC.evalHom h₃ y ∈ F₂ := by
    intro y
    induction y using Quotient.inductionOn with
    | h a =>
      rw [RFC.evalHom_quot]
      have hp : ∀ p : ℚ[X], p.eval₂ (algebraMap ℚ E) (v 2) ∈ F₂ := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
        | monomial n a =>
          rw [eval₂_monomial]
          exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hv2 n)
      exact div_mem (hp _) (hp _)
  have hmem2 : ∀ y, RFC.evalHom h₂ y ∈ F₂ := by
    intro y
    induction y using Quotient.inductionOn with
    | h a =>
      rw [RFC.evalHom_quot]
      have hp : ∀ p : (RFC.RatFuncC ℚ)[X], p.eval₂ (RFC.evalHom h₃) (v 1) ∈ F₂ := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
        | monomial n a =>
          rw [eval₂_monomial]
          exact mul_mem (hmem3' a) (pow_mem hv1 n)
      exact div_mem (hp _) (hp _)
  let ψ : QL2 →+* F₂ := (RFC.evalHom h₂).codRestrict F₂ hmem2
  have hψ : (algebraMap F₂ E).comp ψ = RFC.evalHom h₂ := by ext y; rfl
  intro P hP h0
  apply h1t
  refine ⟨P.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).mpr hP, ?_⟩
  rw [aeval_def, Polynomial.eval₂_map, hψ]
  exact h0

end Real

namespace RM

open RTB.Germ RTB.Germ.Mer

variable {z₀ : ℂ} {ov : UE → Option ℂ}

/-- Multiplicative independence of three rationals from `baseOK`. -/
lemma baseOK_indep₃ {c₁ c₂ c₃ : ℚ} (hb : baseOK [c₁, c₂, c₃] = true) :
    (∀ i, 0 < ![c₁, c₂, c₃] i) ∧
      ∀ k : Fin 3 → ℤ, ∏ i, ![c₁, c₂, c₃] i ^ k i = 1 → k = 0 := by
  have hpos : ∀ c ∈ [c₁, c₂, c₃], 0 < c := by
    have := hb
    simp only [baseOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact this.1
  refine ⟨fun i ↦ by fin_cases i <;> simp [hpos], fun k hk ↦ ?_⟩
  have hz := prod_one_zero [(c₁, k 0), (c₂, k 1), (c₃, k 2)] (by simpa using hb) (by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    simpa [Fin.prod_univ_three, mul_assoc] using hk)
  ext i
  fin_cases i
  · simpa using hz (c₁, k 0) (by simp)
  · simpa using hz (c₂, k 1) (by simp)
  · simpa using hz (c₃, k 2) (by simp)

/-- **`Lam3Hyp` holds for the functions**: the logarithms of three multiplicatively
independent positive rationals are algebraically independent (`Uni.lam3_transc_real`, from
Schanuel's theorem). -/
theorem lam3Hyp_real (e : UE) (hg : Good z₀ ov e) : Lam3Hyp (ρR z₀ ov e) e := by
  intro c₁ c₂ c₃ hm₁ hm₂ hm₃ hb
  obtain ⟨hpos, hind⟩ := baseOK_indep₃ hb
  letI : Algebra ℝ (RF z₀ ov e) :=
    ((algebraMap ℂ (RF z₀ ov e)).comp Complex.ofRealHom).toAlgebra
  have hr : ∀ c : ℚ, 0 < c → UE.log (.cst c) ∈ e.nodes →
      ρR z₀ ov e (.log (.cst c)) = algebraMap ℝ (RF z₀ ov e) (Real.log c) :=
    fun c hc hm ↦ ρR_logc hg hc hm
  obtain ⟨h₃, h₂, h₁⟩ := lam3_transc_real (E := RF z₀ ov e) hpos hind
  -- (the values `![c₁, c₂, c₃] i` are `c₁`, `c₂`, `c₃` by definition)
  have g : ∀ u₁ u₂ u₃ : RF z₀ ov e, u₁ = algebraMap ℝ (RF z₀ ov e) (Real.log c₁) →
      u₂ = algebraMap ℝ (RF z₀ ov e) (Real.log c₂) →
      u₃ = algebraMap ℝ (RF z₀ ov e) (Real.log c₃) →
      ∃ (k₃ : RFC.Transc (algebraMap ℚ (RF z₀ ov e)) u₃) (k₂ : RFC.Transc (RFC.evalHom k₃) u₂),
        RFC.Transc (RFC.evalHom k₂) u₁ := by
    rintro _ _ _ rfl rfl rfl
    exact ⟨h₃, h₂, h₁⟩
  exact g _ _ _ (hr c₁ (hpos 0) hm₁) (hr c₂ (hpos 1) hm₂) (hr c₃ (hpos 2) hm₃)

/-- **A decider proved `UOKL3` decides the functions** (`Lam3Hyp` by Schanuel's theorem). -/
theorem uokl3_real {D : UE → Option Bool} (hD : UOKL3 D) {e : UE} {ans : Bool}
    (h : D e = some ans) (z₀ : ℂ) (ov : UE → Option ℂ) (hg : Good z₀ ov e) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov e)
  exact hD e ans h ℂ (RF z₀ ov e) (fun _ ↦ rfl) (DF_const _) (xR z₀ ov e) (ρR z₀ ov e)
    (xR_deriv e) (realizes_R e hg) (gen_R e hg) (lam3Hyp_real e hg)

/-- **`lam3Decide` on a reading** decides the function of the reading. -/
theorem lam3Read_real (e : UE) {ans : Bool} (h : lam3Decide e = some ans)
    (z₀ : ℂ) (ov : UE → Option ℂ) (hg : Good z₀ ov e) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov e) :=
  uokl3_real lam3Decide_ok h z₀ ov hg

end RM

end Uni
