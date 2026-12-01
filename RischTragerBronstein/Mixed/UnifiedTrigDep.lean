import RischTragerBronstein.Mixed.UnifiedTrigHexpA
import RischTragerBronstein.Mixed.UnifiedExpPolySum
import RischTragerBronstein.Mixed.CompleteDep

/-!
# Sines and cosines beside dependent exponentials: the normalization under the function semantics

`cos(e^{2x} + eˣ) sin 3x`, `e^{2x} cos(eˣ) sin x`, `e⁻ˣ sin(eˣ) − cos(eˣ)`: the nodes `e^{2x}`,
`eˣ` (or `e⁻ˣ`, `eˣ`) are dependent. Under `UE.Realizes` the quotient `e^{2x}/(eˣ)²` is an
arbitrary nonzero constant and the answer can depend on it; under the function semantics
`RealizesF` (`exp(m a) = exp(a)ᵐ`, `CompleteDep`) it is `1`, and the normalization `normDep`
rewrites the dependent exponentials (and roots) into powers of one node.

The normalization is done **before** the reading through `exp(i b)`: on the arguments `bⱼ` and
on the parts without sine and cosine of the expression of `UTN` (`UTN.mapU`), with the plan
`depPlan` of the shadow. So the hypothesis is `RealizesF` for the shadow, a statement about the
exponentials and the roots of the input only; nothing is assumed between the sines, the cosines
and the exponentials.

* `Uni.TOK T`: a decision function for expressions with sines and cosines is correct (the
  statement of `runTrigN_spec`);
* `Uni.trigDep T`: `T` on the normal form, when the plan passes its checks (`depOK`);
* **`Uni.trigDep_spec`**: for `T` correct, an answer of `trigDep T` is the decision in every
  differential field in which the shadow is realized with the function semantics;
* `tDecideEH_tok`, `tDecideNA_tok`, `tDecideEHA_tok`, `tDecideXP_tok`: the four deciders of
  the towers of height 3 are correct in the sense of `TOK`; `tDecideEHD_spec`, …: `trigDep` of
  each.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace UTN

/-- A function of `UE` applied to the parts without sine and cosine. -/
def mapU (f : UE → UE) : UTN → UTN
  | .u e => .u (f e)
  | .add a b => .add (mapU f a) (mapU f b)
  | .mul a b => .mul (mapU f a) (mapU f b)
  | .neg a => .neg (mapU f a)
  | .inv a => .inv (mapU f a)
  | .sinK j k => .sinK j k
  | .cosK j k => .cosK j k

end UTN

lemma sub_sumL (D : DepPlan) : ∀ bs : List UE, UTN.sumL (bs.map D.sub) = D.sub (UTN.sumL bs)
  | [] => rfl
  | b :: bs => by
    change UE.add (D.sub b) (UTN.sumL (bs.map D.sub)) = UE.add (D.sub b) (D.sub (UTN.sumL bs))
    rw [sub_sumL D bs]

lemma core_mapU (D : DepPlan) : ∀ e : UTN, (e.mapU D.sub).core = D.sub e.core
  | .u _ => rfl
  | .add a c => by
    change UE.add (a.mapU D.sub).core (c.mapU D.sub).core = UE.add (D.sub a.core) (D.sub c.core)
    rw [core_mapU D a, core_mapU D c]
  | .mul a c => by
    change UE.mul (a.mapU D.sub).core (c.mapU D.sub).core = UE.mul (D.sub a.core) (D.sub c.core)
    rw [core_mapU D a, core_mapU D c]
  | .neg a => core_mapU D a
  | .inv a => core_mapU D a
  | .sinK _ _ => rfl
  | .cosK _ _ => rfl

lemma shadow_mapU (D : DepPlan) (bs : List UE) (e : UTN) :
    (e.mapU D.sub).shadow (bs.map D.sub) = D.sub (e.shadow bs) := by
  change UE.add (UTN.sumL (bs.map D.sub)) (e.mapU D.sub).core =
    UE.add (D.sub (UTN.sumL bs)) (D.sub e.core)
  rw [sub_sumL, core_mapU]

lemma arg_map (D : DepPlan) : ∀ (bs : List UE) (j : ℕ),
    UTN.arg (bs.map D.sub) j = D.sub (UTN.arg bs j)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: bs, j + 1 => arg_map D bs j

/-- **A decision function for expressions with sines and cosines is correct** (the statement of
`runTrigN_spec`). -/
def TOK (T : List UE → UTN → Option Bool) : Prop :=
  ∀ (bs : List UE) (e : UTN) (ans : Bool), T bs e = some ans →
    ∀ (Kc E : Type) [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
      [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E],
    (∀ c : Kc, c′ = 0) → ∀ (x : E) (ρ : UE → E) (S C : ℕ → E), x′ = 1 →
      Realizes x ρ (e.shadow bs) →
      (∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j) →
      (∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j)) →
      (∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1) →
      (∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
        C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) →
      (ans = true ↔ HasElementaryIntegral (e.val x ρ S C))

/-- **The decision after the normalization of the dependent nodes** (`e^{2x} = (eˣ)²`): the
plan of the shadow, checked by `DepPlan.ok`, applied to the arguments and to the parts without
sine and cosine; no answer when nothing is rewritten. -/
def trigDep (T : List UE → UTN → Option Bool) (bs : List UE) (e : UTN) : Option Bool :=
  if depOK (e.shadow bs) then
    T (bs.map (depPlan (e.shadow bs)).sub) (e.mapU (depPlan (e.shadow bs)).sub)
  else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the field generated over the sines and the cosines
/-- **Sines and cosines beside dependent exponentials, under the function semantics.** For a
correct `T`, an answer of `trigDep T` is the decision for the value of `e`, in every
differential field generated over its constants by `x`, the values `S j`, `C j` of the sines
and the cosines of the arguments and the values of the other nodes, when these satisfy
`RealizesF` (the equations of the nodes, `exp(m a) = exp(a)ᵐ`, the roots of one radicand powers
of one branch). -/
theorem trigDep_spec (T : List UE → UTN → Option Bool) (hT : TOK T)
    (bs : List UE) (e : UTN) (ans : Bool)
    (h : trigDep T bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hRF : RealizesF x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold trigDep at h
  split_ifs at h with hd
  simp only [depOK, Bool.and_eq_true] at hd
  obtain ⟨D, hDdef⟩ : ∃ D : DepPlan, D = depPlan (e.shadow bs) := ⟨_, rfl⟩
  rw [← hDdef] at h hd
  have hok := DepPlan.ok_spec _ hd.1
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = D.rho (e.shadow bs) ρ := ⟨_, rfl⟩
  have hR' : Realizes x ρ' ((e.mapU D.sub).shadow (bs.map D.sub)) := by
    rw [shadow_mapU, hρ']
    exact DepPlan.realizes_sub hok x ρ hRF
  have hvs : ∀ u : UE, (∀ t ∈ u.nodes, t ∈ (e.shadow bs).nodes) →
      UE.val x ρ' (D.sub u) = UE.val x ρ u := fun u hu ↦ by
    rw [hρ']
    exact DepPlan.val_sub hok x ρ hRF u hu
  have hlen : (bs.map D.sub).length = bs.length := List.length_map _
  have harg : ∀ j < bs.length,
      UE.val x ρ' (UTN.arg (bs.map D.sub) j) = UE.val x ρ (UTN.arg bs j) := fun j hj ↦ by
    rw [arg_map]
    exact hvs _ fun s hs ↦
      List.mem_append_left _ (UTN.nodes_sumL bs _ (UTN.arg_mem bs j hj) s hs)
  have hval : ∀ e' : UTN, (∀ s ∈ (e'.core).nodes, s ∈ (e.shadow bs).nodes) →
      (e'.mapU D.sub).val x ρ' S C = e'.val x ρ S C := by
    intro e'
    induction e' with
    | u w => intro hw; exact hvs w hw
    | add a c iha ihc =>
      intro hw
      simp only [UTN.mapU, UTN.val]
      rw [iha (fun s hs ↦ hw s (List.mem_append_left _ hs)),
        ihc (fun s hs ↦ hw s (List.mem_append_right _ hs))]
    | mul a c iha ihc =>
      intro hw
      simp only [UTN.mapU, UTN.val]
      rw [iha (fun s hs ↦ hw s (List.mem_append_left _ hs)),
        ihc (fun s hs ↦ hw s (List.mem_append_right _ hs))]
    | neg a iha =>
      intro hw
      simp only [UTN.mapU, UTN.val]
      rw [iha hw]
    | inv a iha =>
      intro hw
      simp only [UTN.mapU, UTN.val]
      rw [iha hw]
    | sinK j k => intro _; rfl
    | cosK j k => intro _; rfl
  -- generation: the plan over the field generated by the sines and the cosines
  have hG' : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < (bs.map D.sub).length} ∪
      C '' {j | j < (bs.map D.sub).length}) ∪
        ρ' '' {s | s ∈ ((e.mapU D.sub).shadow (bs.map D.sub)).nodes})) := by
    rw [shadow_mapU, hlen]
    intro z
    obtain ⟨SC, hSCdef⟩ : ∃ SC : Set E,
        SC = S '' {j | j < bs.length} ∪ C '' {j | j < bs.length} := ⟨_, rfl⟩
    rw [← hSCdef] at hG ⊢
    have hG1 : Gen (adjoin Kc SC) x ρ (e.shadow bs) := by
      intro w
      have h1 := hG w
      rw [← Set.union_insert, ← adjoin_adjoin_left] at h1
      exact h1
    have h3 : z ∈ (adjoin (adjoin Kc SC)
        (insert x (ρ' '' {t | t ∈ (D.sub (e.shadow bs)).nodes}))).restrictScalars Kc := by
      rw [hρ']
      exact DepPlan.gen_sub hok x ρ hRF hG1 z
    rw [adjoin_adjoin_left, Set.union_insert] at h3
    exact h3
  have key := hT _ _ ans h Kc E hC x ρ' S C hx hR'
    (fun j hj ↦ by rw [harg j (hlen ▸ hj)]; exact hS j (hlen ▸ hj))
    (fun j hj ↦ by rw [harg j (hlen ▸ hj)]; exact hCd j (hlen ▸ hj))
    (fun j hj ↦ hSC j (hlen ▸ hj)) hG'
  rw [hval e fun s hs ↦ List.mem_append_right _ hs] at key
  exact key

end Spec

theorem tDecideEH_tok : TOK tDecideEH :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideEH_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

theorem tDecideNA_tok : TOK tDecideNA :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideNA_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

theorem tDecideEHA_tok : TOK tDecideEHA :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideEHA_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

theorem tDecideXP_tok : TOK tDecideXP :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideXP_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
