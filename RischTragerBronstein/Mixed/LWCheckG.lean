import RischTragerBronstein.Mixed.RealModelTrig

/-!
# `W ≠ 0` for exponentials and sines of non-polynomial arguments (a157)

a150's check `lwChkT` reads the nodes `exp(p)` and `exp(i b)` of a constant `W` through the
classes of their *polynomial* arguments up to constants. The deciders of the class rules over the
base `ℚ(i)(x)(eˣ)` (`tDecideXBCKM`, `cos(eˣ) + cos(eˣ + 1)`), the readings with dependent
exponentials (`e^{2x} cos x² + (eˣ)² cos(x² + 1)`) and the linearization of the arguments
(`TL.trigLinK`, `2 sin(x + eˣ) sin eˣ + 2 cos(x + 2eˣ) + cos(x + 2eˣ + 1)`) leave nodes whose
arguments are not polynomials, or whose classes are related by integer multiples. This file
replaces the table by **checked data** (`GD`):

* real pivots `a₁, …` (nodes `exp aₖ` of the shadow) and trigonometric pivots `m₁, …` (indices of
  arguments `b_{mₖ}`);
* a table of entries `exp(a) ↦ e^{h} ∏ exp(aₖ)^{vₖ}` and `exp(i u) ↦ e^{j h} ∏ (C_{mₖ} + j S_{mₖ})^{wₖ}`,
  each checked by the **zero test of `TL.zt`** (the Laurent normal form over `x` and the nodes) on
  `a − (h + ∑ vₖ aₖ)`, resp. `u − (h + ∑ wₖ b_{mₖ})` (`gdOK`); for the functions these
  identities give the relations between the values (`rel_germ`: `zt` in the field of the germs).

The data are proposed by `gdProp` (incremental Gaussian elimination over the Laurent normal forms,
untrusted) and checked by `lwChkG`. The value of `W` is then a sum of terms
`(a + b j) e^{h} ∏ uₖ^{vₖ}` with one monomial, not zero by Lindemann–Weierstrass (a150's `lwOK`,
`lw_ne`): **`lwG_ne`**.

* **`tokn_realG`**: the deciders `TOKN` (`tDecideXPCKM`, `tDecideXLCKM`, `tDecideXBCKM`, the
  `multiK` rules `tDecideXPMK`, …) decide the functions, `W ≠ 0` discharged by `lwChkG`;
* **`trigLinK_realG`**: the linearization `TL.trigLinK` (without `normDep`), the hypothesis
  `LinHyp` discharged by `lwChkG` (`TrigRel`, `RealizesF` of the model from `RealModelTrig`).

`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`, `RTB.Schanuel.schanuel`.
-/

open Polynomial Differential Filter Topology
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false

namespace Uni.LW

open RM

local notation "ov₀" => (fun _ : UE ↦ (none : Option ℂ))

/-! ### Relations as expressions -/

/-- `∑ vₖ uₖ`. -/
def linE : List UE → List ℤ → UE
  | u :: us, k :: v => .add (.mul (.cst (k : ℚ)) u) (linE us v)
  | _, _ => .cst 0

/-- `a − (h + ∑ vₖ uₖ)`. -/
def relE (a : UE) (h : ℚ) (us : List UE) (v : List ℤ) : UE :=
  .add a (.neg (.add (.cst h) (linE us v)))

/-- `∑ vₖ cₖ`. -/
def dotC : List ℂ → List ℤ → ℂ
  | c :: cs, k :: v => (k : ℂ) * c + dotC cs v
  | _, _ => 0

lemma dotC_nil_left (v : List ℤ) : dotC [] v = 0 := by cases v <;> rfl

lemma dotC_nil_right (cs : List ℂ) : dotC cs [] = 0 := by cases cs <;> rfl

lemma fv_linE (z : ℂ) : ∀ (us : List UE) (v : List ℤ),
    fv ov₀ (linE us v) z = dotC (us.map fun u ↦ fv ov₀ u z) v
  | u :: us, k :: v => by
    simp only [linE, fv, Pi.add_apply, Pi.mul_apply, fv_linE z us v, List.map_cons, dotC]
    push_cast; ring
  | [], v => by cases v <;> simp [linE, dotC, fv]
  | _ :: _, [] => by simp [linE, dotC, fv]

lemma fv_relE (z : ℂ) (a : UE) (h : ℚ) (us : List UE) (v : List ℤ) :
    fv ov₀ (relE a h us v) z = fv ov₀ a z - ((h : ℂ) + dotC (us.map fun u ↦ fv ov₀ u z) v) := by
  simp only [relE, fv, Pi.add_apply, Pi.neg_apply, fv_linE]; ring

lemma dotC_map_mul (c : ℂ) : ∀ (cs : List ℂ) (v : List ℤ),
    dotC (cs.map (c * ·)) v = c * dotC cs v
  | d :: cs, k :: v => by simp only [List.map_cons, dotC, dotC_map_mul c cs v]; ring
  | [], v => by simp [dotC_nil_left]
  | _ :: _, [] => by simp [dotC_nil_right]

lemma nodes_linE : ∀ (us : List UE) (v : List ℤ), ∀ s ∈ (linE us v).nodes, ∃ u ∈ us, s ∈ u.nodes
  | u :: us, k :: v, s, hs => by
    simp only [linE, UE.nodes, List.nil_append, List.mem_append] at hs
    rcases hs with hs | hs
    · exact ⟨u, List.mem_cons_self .., hs⟩
    · obtain ⟨u', hu', h'⟩ := nodes_linE us v s hs
      exact ⟨u', List.mem_cons_of_mem _ hu', h'⟩
  | [], _, s, hs => by cases ‹List ℤ› <;> simp [linE, UE.nodes] at hs
  | _ :: _, [], s, hs => by simp [linE, UE.nodes] at hs

/-! ### Monomials -/

section Mono

variable {E : Type*} [Field E] [Algebra ℂ E]

lemma mono_append_le : ∀ (us₁ us₂ : List E) (v : List ℤ), v.length ≤ us₁.length →
    mono (us₁ ++ us₂) v = mono us₁ v
  | [], us₂, [], _ => by cases us₂ <;> rfl
  | [], _, _ :: _, h => absurd h (by simp)
  | u :: us₁, us₂, [], _ => rfl
  | u :: us₁, us₂, k :: v, h => by
    simp only [List.cons_append, mono]
    rw [mono_append_le us₁ us₂ v (by simpa using h)]

lemma mono_append_rep : ∀ (us₁ us₂ : List E) (w : List ℤ),
    mono (us₁ ++ us₂) (List.replicate us₁.length 0 ++ w) = mono us₂ w
  | [], us₂, w => by simp
  | u :: us₁, us₂, w => by
    simp only [List.cons_append, List.length_cons, List.replicate_succ, mono, zpow_zero, one_mul]
    exact mono_append_rep us₁ us₂ w

end Mono

variable {z₀ : ℂ} {bs : List UE} {e : UTN}

/-- **The germ of a monomial** in elements whose germs are exponentials. -/
lemma mono_germ {E' : UE} (ps : List (RM.RF z₀ ov₀ E')) (gs : List (ℂ → ℂ))
    (h : List.Forall₂ (fun p g ↦ ∃ hm, cR z₀ E' p = mk (fun z ↦ Complex.exp (g z)) hm) ps gs) :
    ∀ v : List ℤ, ∃ hm, cR z₀ E' (mono ps v) =
      mk (fun z ↦ Complex.exp (dotC (gs.map (· z)) v)) hm := by
  induction h with
  | nil =>
    intro v
    have hf : (fun z ↦ Complex.exp (dotC (List.map (· z) ([] : List (ℂ → ℂ))) v)) = fun _ ↦ 1 := by
      funext z; simp [dotC_nil_left]
    refine ⟨hf ▸ MeromorphicAt.const 1 z₀, ?_⟩
    rw [show mono ([] : List (RM.RF z₀ ov₀ E')) v = 1 by cases v <;> rfl, map_one, mk_one, mk_eq_mk]
    exact Eventually.of_forall fun z ↦ by simp [dotC_nil_left]
  | @cons p g ps gs hpg hr ih =>
    intro v
    cases v with
    | nil =>
      have hf : (fun z ↦ Complex.exp (dotC (List.map (· z) (g :: gs)) [])) = fun _ ↦ 1 := by
        funext z; simp [dotC_nil_right]
      refine ⟨hf ▸ MeromorphicAt.const 1 z₀, ?_⟩
      rw [show mono (p :: ps) [] = 1 from rfl, map_one, mk_one, mk_eq_mk]
      exact Eventually.of_forall fun z ↦ by simp [dotC_nil_right]
    | cons k v =>
      obtain ⟨hm, hp⟩ := hpg
      obtain ⟨hm', hrest⟩ := ih v
      have hf : (fun z ↦ Complex.exp (dotC (List.map (· z) (g :: gs)) (k :: v))) =
          (fun z ↦ Complex.exp (g z)) ^ k * (fun z ↦ Complex.exp (dotC (gs.map (· z)) v)) := by
        funext z
        simp only [List.map_cons, dotC, Pi.mul_apply, Pi.pow_apply]
        rw [Complex.exp_add, Complex.exp_int_mul]
      refine ⟨hf ▸ (hm.zpow k).mul hm', ?_⟩
      rw [show mono (p :: ps) (k :: v) = p ^ k * mono ps v from rfl, map_mul, map_zpow₀, hp, hrest,
        mk_zpow_eq, mk_mul, mk_eq_mk]
      exact Eventually.of_forall fun z ↦ by
        simp only [List.map_cons, dotC, Pi.mul_apply, Pi.pow_apply]
        rw [Complex.exp_add, Complex.exp_int_mul]

lemma forall₂_map {α β γ : Type*} (f : α → β) (g : α → γ) (R : β → γ → Prop) :
    ∀ l : List α, (∀ a ∈ l, R (f a) (g a)) → List.Forall₂ R (l.map f) (l.map g)
  | [], _ => .nil
  | a :: l, h => .cons (h a List.mem_cons_self)
      (forall₂_map f g R l fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

/-! ### `Good` of subexpressions and the zero test in the germs -/

lemma good_of_sub {E' : UE} (hg : Good z₀ ov₀ E') :
    ∀ u : UE, (∀ s ∈ u.nodes, s ∈ E'.nodes) → Good z₀ ov₀ u
  | .x, _ => trivial
  | .cst _, _ => trivial
  | .add a b, h => ⟨good_of_sub hg a fun s hs ↦ h s (List.mem_append_left _ hs),
      good_of_sub hg b fun s hs ↦ h s (List.mem_append_right _ hs)⟩
  | .mul a b, h => ⟨good_of_sub hg a fun s hs ↦ h s (List.mem_append_left _ hs),
      good_of_sub hg b fun s hs ↦ h s (List.mem_append_right _ hs)⟩
  | .neg a, h => good_of_sub hg a h
  | .inv a, h => good_of_sub hg a h
  | .root n a, h => good_of_node E' hg _ (h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
  | .exp a, h => good_of_node E' hg _ (h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
  | .log a, h => good_of_node E' hg _ (h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
  | .atan a, h => good_of_node E' hg _ (h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))

/-- **A zero Laurent normal form over `x` and the nodes vanishes as a function** near `z₀`. -/
lemma rel_germ (hg : Good z₀ ov₀ (eT bs e)) (D : UE)
    (hD : ∀ s ∈ D.nodes, s ∈ (e.shadow bs).nodes)
    (hz : TL.zt (.x :: (e.shadow bs).nodes) D = true) : ∀ᶠ z in 𝓝[≠] z₀, fv ov₀ D z = 0 := by
  have hR : UE.Realizes (xM z₀) (ρM z₀ ov₀) (e.shadow bs) :=
    realizesN_mono (realizes_M _ hg) shadow_sub
  have h0 := TL.zt_spec (xM z₀) (ρM z₀ ov₀) _
    (TL.atoms_ne (xM z₀) (ρM z₀ ov₀) (e.shadow bs) hR xM_deriv) D hz
  have hgD : Good z₀ ov₀ D := good_of_sub hg D fun s hs ↦ shadow_sub _ (hD s hs)
  rw [val_M D hgD, mk_zero, mk_eq_mk] at h0
  exact h0

lemma relE_sub {sh : List UE} {a : UE} {h : ℚ} {us : List UE} {v : List ℤ}
    (ha : ∀ s ∈ a.nodes, s ∈ sh) (hus : ∀ u ∈ us, ∀ s ∈ u.nodes, s ∈ sh) :
    ∀ s ∈ (relE a h us v).nodes, s ∈ sh := by
  intro s hs
  simp only [relE, UE.nodes, List.nil_append, List.mem_append] at hs
  rcases hs with hs | hs
  · exact ha s hs
  · obtain ⟨u, hu, h'⟩ := nodes_linE us v s hs
    exact hus u hu s h'

/-! ### The checked data -/

/-- **The data of the check**: real pivots (arguments `a` of nodes `exp a` of the shadow),
trigonometric pivots (indices of arguments), and the table of the nodes of `W`. -/
structure GD where
  pr : List UE
  pt : List ℕ
  tbl : List (UE × Tm)

/-- The nodes of `u` are nodes of the shadow. -/
def subSh (sh : List UE) (u : UE) : Bool := u.nodes.all fun s ↦ decide (s ∈ sh)

lemma subSh_spec {sh : List UE} {u : UE} (h : subSh sh u = true) : ∀ s ∈ u.nodes, s ∈ sh := by
  simpa [subSh] using h

/-- **One entry, checked**: `exp(a) = e^{h} ∏ exp(aₖ)^{vₖ}` with `a − (h + ∑ vₖ aₖ)` of zero
normal form, or `exp(i u) = e^{j h} ∏ (C + j S)_{mₖ}^{wₖ}` with `u − (h + ∑ wₖ b_{mₖ})` of zero
normal form (`exp(i u)` a node of `W`). -/
def entOK (bs sh wn pr : List UE) (pt : List ℕ) (nt : UE × Tm) : Bool :=
  decide (nt.2.a = 1) && decide (nt.2.b = 0) &&
  match tauArg? nt.1 with
  | some u => decide (nt.1 ∈ wn) && decide (nt.2.hr = 0) &&
      decide (nt.2.v = List.replicate pr.length 0 ++ nt.2.v.drop pr.length) && subSh sh u &&
      TL.zt (.x :: sh) (relE u nt.2.hi (pt.map (UTN.arg bs)) (nt.2.v.drop pr.length))
  | none =>
    match nt.1 with
    | .exp a => decide (UE.exp a ∈ sh) && decide (nt.2.hi = 0) &&
        decide (nt.2.v.length ≤ pr.length) && subSh sh a && TL.zt (.x :: sh) (relE a nt.2.hr pr nt.2.v)
    | _ => false

/-- **The data are checked.** -/
def gdOK (bs : List UE) (e : UTN) (w : UE) (d : GD) : Bool :=
  d.pr.all (fun a ↦ decide (UE.exp a ∈ (e.shadow bs).nodes) && subSh (e.shadow bs).nodes a) &&
  d.pt.all (fun m ↦ decide (m < bs.length) && subSh (e.shadow bs).nodes (UTN.arg bs m)) &&
  d.tbl.all (entOK bs (e.shadow bs).nodes w.nodes d.pr d.pt)

/-- The table as a function. -/
def lookG (tbl : List (UE × Tm)) (n : UE) : Option Tm :=
  (tbl.find? fun p ↦ decide (p.1 = n)).map (·.2)

/-- **The check of `W ≠ 0`** with the data `d`. -/
def lwChkG (bs : List UE) (e : UTN) (w : UE) (d : GD) : Bool :=
  gdOK bs e w d && match nf (lookG d.tbl) w with
    | some L => lwOK L
    | none => false

/-- The nodes `exp(i u)` of the table have arguments in the list (for `TOKN`). -/
def tauInBs (bs : List UE) (d : GD) : Bool :=
  d.tbl.all fun nt ↦ match tauArg? nt.1 with
    | some u => decide (u ∈ bs)
    | none => true

lemma lookG_mem {tbl : List (UE × Tm)} {n : UE} {t : Tm} (h : lookG tbl n = some t) :
    (n, t) ∈ tbl := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hp
  have hn := List.find?_some hp
  simp only [decide_eq_true_eq] at hn
  rw [← hn]; exact hm

lemma ent_tau {w : UE} {d : GD} (hd : lwChkG bs e w d = true) {u : UE} {t : Tm}
    (hut : (UT.tau u, t) ∈ d.tbl) :
    UT.tau u ∈ w.nodes ∧ ∀ s ∈ u.nodes, s ∈ (e.shadow bs).nodes := by
  simp only [lwChkG, gdOK, Bool.and_eq_true, List.all_eq_true] at hd
  have h := hd.1.2 _ hut
  simp only [entOK, tauArg?_tau, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2.1.1.1.1, subSh_spec h.2.1.2⟩

/-! ### `W ≠ 0` -/

/-- **`W ≠ 0` for the functions**, when `lwChkG` passes: for every realization `ρ'` of the
reading in an extension `M` (`i = φ(±I)`) whose nodes `exp(i u)` of the table have values `φ Y`
with `Y` of germ `exp(± I u)`, and whose nodes of the shadow are the functions. -/
theorem lwG_ne (hg : Good z₀ ov₀ (eT bs e)) {w : UE} {d : GD} (hd : lwChkG bs e w d = true)
    {M : Type*} [Field M] (φ : RM.RF z₀ ov₀ (eT bs e) →+* M) (i : M) (hi : i ^ 2 = -1)
    (ρ' : UE → M) (hκ : ρ' UT.kap = i)
    (hτ : ∀ jj : ℂ, (jj = Complex.I ∨ jj = -Complex.I) →
      i = φ (algebraMap ℂ (RM.RF z₀ ov₀ (eT bs e)) jj) →
      ∀ u t, (UT.tau u, t) ∈ d.tbl → ∃ Y, ρ' (UT.tau u) = φ Y ∧
        ∃ hm, cR z₀ (eT bs e) Y = mk (fun z ↦ Complex.exp (jj * fv ov₀ u z)) hm)
    (hρ : ∀ s ∈ (e.shadow bs).nodes, ρ' s = φ (ρR z₀ ov₀ (eT bs e) s)) :
    UE.val (φ (xR z₀ ov₀ (eT bs e))) ρ' w ≠ 0 := by
  have hd' := hd
  simp only [lwChkG, Bool.and_eq_true] at hd'
  obtain ⟨hgd, hL⟩ := hd'
  match hn : nf (lookG d.tbl) w, hL with
  | some L, hL =>
    set F := RM.RF z₀ ov₀ (eT bs e)
    have hI : (φ (algebraMap ℂ F Complex.I)) ^ 2 = -1 := by
      rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_neg, map_one, map_one]
    obtain ⟨jj, hjj, hij⟩ : ∃ jj : ℂ, (jj = Complex.I ∨ jj = -Complex.I) ∧
        i = φ (algebraMap ℂ F jj) := by
      have : (i - φ (algebraMap ℂ F Complex.I)) * (i + φ (algebraMap ℂ F Complex.I)) = 0 := by
        linear_combination hi - hI
      rcases mul_eq_zero.mp this with h | h
      · exact ⟨Complex.I, Or.inl rfl, by linear_combination h⟩
      · exact ⟨-Complex.I, Or.inr rfl, by rw [map_neg, map_neg]; linear_combination h⟩
    have hj2 : jj ^ 2 = -1 := by
      rcases hjj with rfl | rfl
      · exact Complex.I_sq
      · rw [neg_sq, Complex.I_sq]
    simp only [gdOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hgd
    obtain ⟨⟨hpr, hpt⟩, htb⟩ := hgd
    set usE : List F := d.pr.map fun a ↦ ρR z₀ ov₀ (eT bs e) (.exp a) with husE
    set usT : List F := d.pt.map fun m ↦ EG z₀ bs e jj m with husT
    have hus : ∀ u ∈ usE ++ usT, u ≠ 0 := by
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
        exact ((realizes_R _ hg).2.1 _ (shadow_sub _ (hpr a ha).1)).2
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu
        exact EG_ne hg hjj (hpt m hm).1
    -- the germs of the pivots
    have hgE : List.Forall₂ (fun p g ↦ ∃ hm, cR z₀ (eT bs e) p =
        mk (fun z ↦ Complex.exp (g z)) hm) usE (d.pr.map fun a ↦ fv ov₀ a) := by
      refine forall₂_map _ _ _ d.pr fun a ha ↦ ?_
      have hsa := shadow_sub (e := e) _ (hpr a ha).1
      have hga := good_of_node _ hg _ hsa
      have hf : fv ov₀ (UE.exp a) = fun z ↦ Complex.exp (fv ov₀ a z) := fv_exp_none rfl
      refine ⟨hf ▸ mer _ hga, ?_⟩
      change ((ρR z₀ ov₀ (eT bs e) (.exp a) : F) : Mer z₀) = _
      rw [ρR_coe hsa, ρM_eq (mer _ hga), mk_eq_mk]
      exact Eventually.of_forall fun z ↦ by rw [hf]
    have hgT : List.Forall₂ (fun p g ↦ ∃ hm, cR z₀ (eT bs e) p =
        mk (fun z ↦ Complex.exp (g z)) hm) usT
        (d.pt.map fun m z ↦ jj * fv ov₀ (UTN.arg bs m) z) :=
      forall₂_map _ _ _ d.pt fun m hm ↦ EG_coe hg hjj (hpt m hm).1
    have hlen : usE.length = d.pr.length := by simp [usE]
    rw [nf_sound jj (usE ++ usT) hj2 hus φ (φ (xR z₀ ov₀ (eT bs e))) ρ' (lookG d.tbl)
      (by rw [hκ, hij]) ?_ w L hn]
    · exact (map_ne_zero φ).mpr (lw_ne jj _ hj2 hus L hL)
    intro n t ht
    have hmem := lookG_mem ht
    have hent := htb _ hmem
    simp only [entOK, Bool.and_eq_true, decide_eq_true_eq] at hent
    obtain ⟨⟨ha1, hb0⟩, hrest⟩ := hent
    cases htA : tauArg? n with
    | some u =>
      rw [htA] at hrest
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨⟨⟨_, hr0⟩, hv⟩, hsu⟩, hzt⟩ := hrest
      have hnu := tauArg?_eq htA
      subst hnu
      obtain ⟨Y, hY, hm, hYg⟩ := hτ jj hjj hij u t hmem
      rw [hY]
      congr 1
      apply (cR z₀ (eT bs e)).injective
      set w' := t.v.drop d.pr.length with hw'
      have hev : t.ev jj (usE ++ usT) =
          algebraMap ℂ F (Complex.exp (jj * t.hi)) * mono usT w' := by
        have hv' : t.v = List.replicate usE.length 0 ++ w' := by rw [hlen]; exact hv
        simp only [Tm.ev, ha1, hb0, hr0, Rat.cast_one, Rat.cast_zero, zero_mul, add_zero,
          zero_add, one_mul]
        rw [hv', mono_append_rep]
      obtain ⟨hm2, hmono⟩ := mono_germ usT _ hgT w'
      rw [hev, map_mul, hYg, hmono,
        show cR z₀ (eT bs e) (algebraMap ℂ F (Complex.exp (jj * t.hi))) =
          algebraMap ℂ (Mer z₀) (Complex.exp (jj * t.hi)) from rfl,
        Mer.algebraMap_eq, mk_mul, mk_eq_mk]
      have hD := relE_sub (h := t.hi) (v := w') (subSh_spec hsu) (us := d.pt.map (UTN.arg bs))
        (fun u' hu' ↦ by
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu'
          exact subSh_spec (hpt m hm).2)
      filter_upwards [rel_germ hg _ hD hzt] with z hz
      rw [fv_relE] at hz
      have hmap : ((d.pt.map fun m z ↦ jj * fv ov₀ (UTN.arg bs m) z).map (· z)) =
          (((d.pt.map (UTN.arg bs)).map fun u ↦ fv ov₀ u z).map (jj * ·)) := by
        simp [List.map_map, Function.comp_def]
      simp only [Pi.mul_apply]
      rw [hmap, dotC_map_mul, ← Complex.exp_add]
      congr 1
      linear_combination jj * hz
    | none =>
      rw [htA] at hrest
      rcases n with _ | _ | _ | _ | _ | _ | _ | a | _ | _
      all_goals first | (simp at hrest; done) | skip
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨⟨⟨hsh, hi0⟩, hvl⟩, hsa⟩, hzt⟩ := hrest
      rw [hρ _ hsh]
      congr 1
      apply (cR z₀ (eT bs e)).injective
      have hev : t.ev jj (usE ++ usT) = algebraMap ℂ F (Complex.exp t.hr) * mono usE t.v := by
        simp only [Tm.ev, ha1, hb0, hi0, Rat.cast_one, Rat.cast_zero, zero_mul, add_zero,
          mul_zero, one_mul]
        rw [mono_append_le _ _ _ (by rw [hlen]; exact hvl)]
      have hsa' := shadow_sub (e := e) _ hsh
      have hga := good_of_node _ hg _ hsa'
      obtain ⟨hm2, hmono⟩ := mono_germ usE _ hgE t.v
      rw [hev, map_mul, hmono,
        show cR z₀ (eT bs e) (algebraMap ℂ F (Complex.exp t.hr)) =
          algebraMap ℂ (Mer z₀) (Complex.exp t.hr) from rfl,
        Mer.algebraMap_eq, mk_mul]
      change ((ρR z₀ ov₀ (eT bs e) (.exp a) : F) : Mer z₀) = _
      rw [ρR_coe hsa', ρM_eq (mer _ hga), mk_eq_mk]
      have hD := relE_sub (h := t.hr) (v := t.v) (subSh_spec hsa) (us := d.pr)
        (fun u' hu' ↦ subSh_spec (hpr u' hu').2)
      filter_upwards [rel_germ hg _ hD hzt] with z hz
      rw [fv_relE] at hz
      simp only [Pi.mul_apply, List.map_map, Function.comp_def]
      rw [fv_exp_none rfl, ← Complex.exp_add]
      beta_reduce
      congr 1
      linear_combination hz

/-! ### The composed theorems -/

section Composed

variable (z₀ bs e)

/-- **The deciders `TOKN` decide the functions, `W ≠ 0` discharged by `lwChkG`** (the
nodes `exp(i u)` of `W` with arguments in the list, `tauInBs`): an answer `some r` means that the
function has no elementary integral (in the field of the germs at `z₀` of `z`, the node functions
of the shadow and `exp(i bⱼ)`, with `sin bⱼ`, `cos bⱼ` read as `sinG`, `cosG`). -/
theorem tokn_realG (Dc : List UE → UTN → Option (Option UE)) (hT : TOKN Dc) {r : Option UE}
    (h : Dc bs e = some r) (hg : Good z₀ ov₀ (eT bs e))
    (hw : ∀ w, r = some w → ∃ d, lwChkG bs e w d = true ∧ tauInBs bs d = true) :
    ¬ HasElementaryIntegral (UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (sinG z₀ bs e) (cosG z₀ bs e) e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov₀ (eT bs e))
  refine hT bs e r h ℂ (RM.RF z₀ ov₀ (eT bs e)) (fun _ ↦ rfl) (xR z₀ ov₀ (eT bs e))
    (ρR z₀ ov₀ (eT bs e)) (sinG z₀ bs e) (cosG z₀ bs e) (xR_deriv _) (shadow_realizes hg)
    (sinG_deriv hg) (cosG_deriv hg) (sinG_cosG hg) (gen_T hg) ?_
  intro w hwr M _ φ i hi ρ' hκ hτ hρ
  obtain ⟨d, hd, hb⟩ := hw w hwr
  refine lwG_ne hg hd φ i hi ρ' hκ ?_ hρ
  intro jj hjj hij u t hut
  have hu : u ∈ bs := by
    simp only [tauInBs, List.all_eq_true] at hb
    have := hb _ hut
    simpa [tauArg?_tau] using this
  obtain ⟨m, hm, hmu⟩ := List.getElem_of_mem hu
  have hau : UTN.arg bs m = u := (arg_eq hm).trans hmu
  subst hau
  refine ⟨EG z₀ bs e jj m, ?_, EG_coe hg hjj hm⟩
  rw [hτ m hm, hij, EG, map_add, map_mul]

/-- **The linearization `TL.trigLinK` decides the functions, `W ≠ 0` discharged by
`lwChkG`** (no dependent node to normalize: `depOK` fails): the hypothesis `LinHyp` holds, the
values `∏ (Cⱼ + i Sⱼ)^{βⱼ}` of the nodes `exp(i u)`, `u = ∑ βⱼ bⱼ`, being the germs
`exp(± I u)`. -/
theorem trigLinK_realG (Td : List UE → UTN → Option (Option UE)) (hT : TOKN Td) {w : UE}
    (h : TL.trigLinK Td bs e = some (some w)) (hdep : depOK (e.shadow bs) = false)
    (hg : Good z₀ ov₀ (eT bs e)) (hw : ∃ d, lwChkG bs e w d = true) :
    ¬ HasElementaryIntegral (UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (sinG z₀ bs e) (cosG z₀ bs e) e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov₀ (eT bs e))
  refine TL.trigLinK_spec (Kc := ℂ) Td hT bs e (some w) h (fun _ ↦ rfl) (xR z₀ ov₀ (eT bs e))
    (ρR z₀ ov₀ (eT bs e)) (sinG z₀ bs e) (cosG z₀ bs e) (xR_deriv _) (shadow_realizesF hg)
    (sinG_deriv hg) (cosG_deriv hg) (sinG_cosG hg) (trigRel_T hg) (gen_T hg) ?_
  intro w' hw'
  obtain rfl := Option.some.inj hw'
  rw [TL.LinHypT, if_neg (by simp [hdep])]
  intro M _ φ i hi ρ' hκ hτ hρ
  obtain ⟨d, hd⟩ := hw
  refine lwG_ne hg hd φ i hi ρ' hκ ?_ hρ
  intro jj hjj hij u t hut
  obtain ⟨hwn, hsu⟩ := ent_tau hd hut
  obtain ⟨β, hval, hρu⟩ := hτ u hwn
  refine ⟨∏ j ∈ Finset.range bs.length, EG z₀ bs e jj j ^ TL.vget β j, ?_, ?_⟩
  · rw [hρu, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_zpow₀, EG, map_add, map_mul, hij]
  · obtain ⟨⟨hs, hS⟩, ⟨hp, hP⟩⟩ := prodE_germ (e := e) hg hjj β bs.length le_rfl
    have hgu : Good z₀ ov₀ u := good_of_sub hg u fun s hs ↦ shadow_sub _ (hsu s hs)
    have hvu : cR z₀ (eT bs e) (UE.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e)) u) =
        mk (fv ov₀ u) (mer u hgu) := by
      change ((UE.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e)) u :
        RM.RF z₀ ov₀ (eT bs e)) : Mer z₀) = _
      rw [val_R_coe (eT bs e) u fun s hs ↦ shadow_sub _ (hsu s hs), val_M u hgu]
    rw [← hval, hvu, mk_eq_mk] at hS
    have hE : (fun z ↦ Complex.exp (jj * ∑ j ∈ Finset.range bs.length,
        (TL.vget β j : ℂ) * fv ov₀ (UTN.arg bs j) z)) =ᶠ[𝓝[≠] z₀]
        (fun z ↦ Complex.exp (jj * fv ov₀ u z)) := by
      filter_upwards [hS] with z hz
      beta_reduce at hz ⊢
      rw [hz]
    refine ⟨hp.congr hE, ?_⟩
    rw [hP, mk_eq_mk]
    exact hE

end Composed

/-! ### The proposal (not trusted: every entry is checked by `gdOK`) -/

/-- The non-constant part and the constant of a Laurent polynomial without denominator. -/
def splitC (P : LD.Pol) : LD.Pol × ℚ :=
  (P.filter fun t ↦ !t.1.all (· == 0), ((P.filter fun t ↦ t.1.all (· == 0)).map (·.2)).sum)

/-- The normal form of an argument over the atoms: non-constant part, constant. -/
def argNF (A : List UE) (u : UE) : Option (LD.Pol × ℚ) :=
  match LD.nf A (LD.nzA A) LD.rl0 u with
  | some (P, M) => if M.all (· == 0) then some (splitC (LD.clean LD.rl0 P)) else none
  | none => none

def coefOf (p : LD.Pol) (m : List ℕ) : ℚ := ((p.filter fun t ↦ t.1 == m).map (·.2)).sum

def vaddQ : List ℚ → List ℚ → List ℚ
  | a :: u, b :: v => (a + b) :: vaddQ u v
  | u, [] => u
  | [], v => v

/-- Reduction by the rows `(vector, coefficients on the pivots)`. -/
def redRows (rows : List (LD.Pol × List ℚ)) (t : LD.Pol × List ℚ) : LD.Pol × List ℚ :=
  rows.foldl (fun acc r ↦
    match r.1.head? with
    | none => acc
    | some (m, lc) =>
      let c := coefOf acc.1 m / lc
      if c = 0 then acc else
        (LD.clean LD.rl0 (acc.1 ++ LD.pneg (LD.pscale c r.1)), vaddQ acc.2 (r.2.map (c * ·)))) t

/-- **Incremental elimination**: the pivots (with their constants) and, for every item, its
integer coordinates on the pivots and its constant offset, when they exist. -/
def elim {α : Type} (items : List (α × LD.Pol × ℚ)) :
    List (α × ℚ) × List (α × Option (List ℤ × ℚ)) :=
  let st := items.foldl (fun (st : List (α × ℚ) × List (LD.Pol × List ℚ) ×
      List (α × Option (List ℤ × ℚ))) it ↦
    let (piv, rows, out) := st
    let (rem, co) := redRows rows (it.2.1, [])
    if rem.isEmpty then
      if co.all (fun q ↦ q.den == 1) then
        let v := co.map (·.num)
        let h := it.2.2 - ((v.zip piv).map fun p ↦ (p.1 : ℚ) * p.2.2).sum
        (piv, rows, out ++ [(it.1, some (v, h))])
      else (piv, rows, out ++ [(it.1, none)])
    else
      let k := piv.length
      let unit : List ℚ := List.replicate k 0 ++ [1]
      (piv ++ [(it.1, it.2.2)], rows ++ [(rem, vaddQ unit (co.map (- ·)))],
        out ++ [(it.1, some (List.replicate k 0 ++ [1], 0))])) ([], [], [])
  (st.1, st.2.2)

/-- The size of a non-constant part (to take `eˣ` as a pivot before `e^{2x}`). -/
def szP (p : LD.Pol) : ℚ := (p.map fun t ↦ |t.2|).sum

/-- **The proposed data** for `W`: real pivots and entries for the nodes `exp(a)` of `W` in the
shadow; trigonometric pivots among the arguments (the smaller first), entries for the nodes
`exp(i u)` of `W`. -/
def gdProp (bs : List UE) (e : UTN) (w : UE) : GD :=
  let sh := (e.shadow bs).nodes
  let A := UE.x :: sh
  let wn := w.nodes.eraseDups
  let srt := fun {β : Type} (L : List (β × LD.Pol × ℚ)) ↦
    L.mergeSort fun p q ↦ decide (szP p.2.1 ≤ szP q.2.1)
  let reals : List (UE × LD.Pol × ℚ) := wn.filterMap fun n ↦
    match tauArg? n, n with
    | none, .exp a => if UE.exp a ∈ sh then (argNF A a).map fun r ↦ (a, r.1, r.2) else none
    | _, _ => none
  let (prP, outR) := elim (srt reals)
  let pr := prP.map (·.1)
  let bsItems : List ((ℕ ⊕ UE) × LD.Pol × ℚ) := (List.range bs.length).filterMap fun m ↦
    (argNF A (UTN.arg bs m)).map fun r ↦ (Sum.inl m, r.1, r.2)
  let taus : List ((ℕ ⊕ UE) × LD.Pol × ℚ) := wn.filterMap fun n ↦
    (tauArg? n).bind fun u ↦ (argNF A u).map fun r ↦ (Sum.inr u, r.1, r.2)
  let (ptP, outT) := elim (srt bsItems ++ taus)
  let pt := ptP.filterMap fun p ↦ match p.1 with
    | .inl m => some m
    | .inr _ => none
  let entR := outR.filterMap fun p ↦ p.2.map fun vh ↦
    (UE.exp p.1, (⟨1, 0, vh.2, 0, vh.1⟩ : Tm))
  let entT := outT.filterMap fun p ↦ match p.1, p.2 with
    | .inr u, some (v, h) =>
      if v.length ≤ pt.length then
        some (UT.tau u, (⟨1, 0, 0, h, List.replicate pr.length 0 ++ v⟩ : Tm))
      else none
    | _, _ => none
  ⟨pr, pt, entR ++ entT⟩

/-- `lwChkG` on the proposed data. -/
def lwChkP (bs : List UE) (e : UTN) (w : UE) : Bool := lwChkG bs e w (gdProp bs e w)

/-- `lwChkG` and `tauInBs` on the proposed data (for `tokn_realG`). -/
def lwChkPN (bs : List UE) (e : UTN) (w : UE) : Bool :=
  lwChkG bs e w (gdProp bs e w) && tauInBs bs (gdProp bs e w)

end Uni.LW
