import RischTragerBronstein.Mixed.UnifiedPairLog
import RischTragerBronstein.Mixed.UnifiedPairExp
import RischTragerBronstein.Mixed.UnifiedTrigDep

/-!
# Classes of several terms of one character: the deciders over the three bases, and the
answers under a hypothesis after the normalization of the dependent nodes

* `Uni.xpClass`, `Uni.xlClass`, `Uni.xbClass`: `xpPairG`, `xlPairG`, `xbPairG` with the finder
  `classFind` (classes of any size reduced on one or two pivots), correct in the sense of
  `UOKN` (`xpClass_ok`, `xlClass_ok`, `xbClass_ok`);
* **`Uni.tDecideXPCK`**, **`Uni.tDecideXLCK`**, **`Uni.tDecideXBCK`** (`tDecideXPCK_spec`, …):
  `runTrigNK` of these;
* `Uni.TOKN T`: a function on expressions with sines and cosines that answers *not elementary*,
  possibly under the hypothesis that an expression does not vanish in the realizations of the
  reading, is correct (the statement of `runTrigNK_spec`);
* `Uni.trigDepK T`, **`Uni.trigDepK_spec`**: `trigDep` for such a function — the answer under a
  hypothesis after `normDep`, in the function semantics `RealizesF`;
* `Uni.noHypT T` (`noHypT_tok : TOKN T → TOK (noHypT T)`): the answers that need no
  hypothesis, as a decision function for `trigDep`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- **Sums of exponentials of polynomials over `ℚ(i)`, a class of terms of one character.** -/
def xpClass (e : UE) : Option (Option UE) := xpPairG classFind e

/-- **The same over `ℚ(i)(x)(log u)`.** -/
def xlClass (e : UE) : Option (Option UE) := xlPairG classFind true e

/-- **The same over `ℚ(i)(x)(exp a1)`.** -/
def xbClass (e : UE) : Option (Option UE) := xbPairG classFind true e

/-- `runTrigNK` with `xpClass`, under the gate of `tDecideXP`. -/
def tDecideXPCK (bs : List UE) (e : UTN) : Option (Option UE) :=
  if xcount (e.read bs) ≤ 256 then runTrigNK xpClass bs e else none

/-- `runTrigNK` with `xlClass`, under the gate of `tDecideXL`. -/
def tDecideXLCK (bs : List UE) (e : UTN) : Option (Option UE) :=
  if xcount (e.read bs) ≤ 256 then runTrigNK xlClass bs e else none

/-- `runTrigNK` with `xbClass`, under the gate of `tDecideXB`. -/
def tDecideXBCK (bs : List UE) (e : UTN) : Option (Option UE) :=
  if xcount (e.read bs) ≤ 256 then runTrigNK xbClass bs e else none

/-- **A function on expressions with sines and cosines that answers *not elementary*, possibly
under a hypothesis, is correct** (the statement of `runTrigNK_spec`). -/
def TOKN (T : List UE → UTN → Option (Option UE)) : Prop :=
  ∀ (bs : List UE) (e : UTN) (r : Option UE), T bs e = some r →
    ∀ (Kc E : Type) [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
      [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E],
    (∀ c : Kc, c′ = 0) → ∀ (x : E) (ρ : UE → E) (S C : ℕ → E), x′ = 1 →
      Realizes x ρ (e.shadow bs) →
      (∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j) →
      (∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j)) →
      (∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1) →
      (∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
        C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) →
      (∀ w, r = some w → ∀ (M : Type) [Field M] (φ : E →+* M) (i : M), i ^ 2 = -1 →
        ∀ ρ' : UE → M, ρ' UT.kap = i →
          (∀ j < bs.length, ρ' (UT.tau (UTN.arg bs j)) = φ (C j) + i * φ (S j)) →
          (∀ s ∈ (e.shadow bs).nodes, ρ' s = φ (ρ s)) → UE.val (φ x) ρ' w ≠ 0) →
      ¬ HasElementaryIntegral (e.val x ρ S C)

/-- **The answer under a hypothesis after the normalization of the dependent nodes**: `T` on
the normal form, when the plan passes its checks (`depOK`). -/
def trigDepK (T : List UE → UTN → Option (Option UE)) (bs : List UE) (e : UTN) :
    Option (Option UE) :=
  if depOK (e.shadow bs) then
    T (bs.map (depPlan (e.shadow bs)).sub) (e.mapU (depPlan (e.shadow bs)).sub)
  else none

/-- The answers that need no hypothesis, as a decision function. -/
def noHypT (T : List UE → UTN → Option (Option UE)) (bs : List UE) (e : UTN) : Option Bool :=
  match T bs e with
  | some none => some false
  | _ => none

theorem noHypT_tok (T : List UE → UTN → Option (Option UE)) (hT : TOKN T) : TOK (noHypT T) := by
  intro bs e ans h Kc E _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG
  unfold noHypT at h
  split at h
  · rename_i hp
    obtain rfl := Option.some.inj h
    refine ⟨fun h0 ↦ (by cases h0), fun hE ↦ ?_⟩
    exact absurd hE (hT bs e none hp Kc E hC x ρ S C hx hR hS hCd hSC hG
      (fun w hw' ↦ by cases hw'))
  · cases h

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

theorem xpClass_ok : UOKN xpClass :=
  fun e₀ r h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG hw ↦
    xpPairG_spec classFind classFind_ok e₀ r h hC hconst x ρ hx hR hG hw

theorem xlClass_ok : UOKN xlClass :=
  fun e₀ r h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG hw ↦
    xlPairG_spec classFind classFind_ok true e₀ r h hC hconst x ρ hx hR hG hw

theorem xbClass_ok : UOKN xbClass :=
  fun e₀ r h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG hw ↦
    xbPairG_spec classFind classFind_ok true e₀ r h hC hconst x ρ hx hR hG hw

/-- **Sines and cosines of several polynomial arguments beside exponentials of polynomials, a
class of terms of one character reduced on one or two pivots**: an answer of `tDecideXPCK`
means *not elementary*, in every differential field generated over its constants by `x`, the
values `S j`, `C j` of the sines and the cosines of the arguments and the values of the other
nodes, when the expression `W = 1 + ∑ c_u m_u/m_s` it returns does not vanish in the
realizations of the reading (`runTrigNK_spec`). -/
theorem tDecideXPCK_spec (bs : List UE) (e : UTN) (r : Option UE)
    (h : tDecideXPCK bs e = some r) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes})))
    (hw : ∀ w, r = some w → ∀ (M : Type) [Field M] (φ : E →+* M) (i : M), i ^ 2 = -1 →
      ∀ ρ' : UE → M, ρ' UT.kap = i →
        (∀ j < bs.length, ρ' (UT.tau (UTN.arg bs j)) = φ (C j) + i * φ (S j)) →
        (∀ s ∈ (e.shadow bs).nodes, ρ' s = φ (ρ s)) → UE.val (φ x) ρ' w ≠ 0) :
    ¬ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXPCK at h
  split_ifs at h
  exact runTrigNK_spec xpClass xpClass_ok bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

/-- **The same over a logarithm** (`tDecideXLCK`). -/
theorem tDecideXLCK_spec (bs : List UE) (e : UTN) (r : Option UE)
    (h : tDecideXLCK bs e = some r) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes})))
    (hw : ∀ w, r = some w → ∀ (M : Type) [Field M] (φ : E →+* M) (i : M), i ^ 2 = -1 →
      ∀ ρ' : UE → M, ρ' UT.kap = i →
        (∀ j < bs.length, ρ' (UT.tau (UTN.arg bs j)) = φ (C j) + i * φ (S j)) →
        (∀ s ∈ (e.shadow bs).nodes, ρ' s = φ (ρ s)) → UE.val (φ x) ρ' w ≠ 0) :
    ¬ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXLCK at h
  split_ifs at h
  exact runTrigNK_spec xlClass xlClass_ok bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

/-- **The same over an exponential** (`tDecideXBCK`). -/
theorem tDecideXBCK_spec (bs : List UE) (e : UTN) (r : Option UE)
    (h : tDecideXBCK bs e = some r) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes})))
    (hw : ∀ w, r = some w → ∀ (M : Type) [Field M] (φ : E →+* M) (i : M), i ^ 2 = -1 →
      ∀ ρ' : UE → M, ρ' UT.kap = i →
        (∀ j < bs.length, ρ' (UT.tau (UTN.arg bs j)) = φ (C j) + i * φ (S j)) →
        (∀ s ∈ (e.shadow bs).nodes, ρ' s = φ (ρ s)) → UE.val (φ x) ρ' w ≠ 0) :
    ¬ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXBCK at h
  split_ifs at h
  exact runTrigNK_spec xbClass xbClass_ok bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

set_option maxHeartbeats 1600000 in
-- the field generated over the sines and the cosines
/-- **Sines and cosines beside dependent exponentials, an answer under a hypothesis, in the
function semantics.** For a correct `T` (`TOKN`), an answer `some r` of `trigDepK T` means that
the value of `e` has no elementary integral, in every differential field generated over its
constants by `x`, the values `S j`, `C j` of the sines and the cosines of the arguments and the
values of the other nodes, when these satisfy `RealizesF`, provided, when `r = some w`, that
`w` does not vanish in the realizations of the reading of the normal form: `ρ′ κ = i`,
`ρ′ (exp(κ bⱼ)) = φ(Cⱼ) + i φ(Sⱼ)` for the normalized arguments, `ρ′ = φ ∘ ρ₁` on the nodes of
the normal form, `ρ₁` the realization of the normal form given by the plan. -/
theorem trigDepK_spec (T : List UE → UTN → Option (Option UE)) (hT : TOKN T)
    (bs : List UE) (e : UTN) (r : Option UE)
    (h : trigDepK T bs e = some r) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hRF : RealizesF x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes})))
    (hw : ∀ w, r = some w → ∀ (M : Type) [Field M] (φ : E →+* M) (i : M), i ^ 2 = -1 →
      ∀ ρ' : UE → M, ρ' UT.kap = i →
        (∀ j < bs.length, ρ' (UT.tau (UTN.arg (bs.map (depPlan (e.shadow bs)).sub) j)) =
          φ (C j) + i * φ (S j)) →
        (∀ s ∈ ((depPlan (e.shadow bs)).sub (e.shadow bs)).nodes,
          ρ' s = φ ((depPlan (e.shadow bs)).rho (e.shadow bs) ρ s)) →
        UE.val (φ x) ρ' w ≠ 0) :
    ¬ HasElementaryIntegral (e.val x ρ S C) := by
  unfold trigDepK at h
  split_ifs at h with hd
  simp only [depOK, Bool.and_eq_true] at hd
  obtain ⟨D, hDdef⟩ : ∃ D : DepPlan, D = depPlan (e.shadow bs) := ⟨_, rfl⟩
  rw [← hDdef] at h hd hw
  have hok := DepPlan.ok_spec _ hd.1
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = D.rho (e.shadow bs) ρ := ⟨_, rfl⟩
  rw [← hρ'] at hw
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
  have key := hT _ _ r h Kc E hC x ρ' S C hx hR'
    (fun j hj ↦ by rw [harg j (hlen ▸ hj)]; exact hS j (hlen ▸ hj))
    (fun j hj ↦ by rw [harg j (hlen ▸ hj)]; exact hCd j (hlen ▸ hj))
    (fun j hj ↦ hSC j (hlen ▸ hj)) hG'
    (fun w hw' M _ φ i hi ρ'' hκ hτ hsh ↦ hw w hw' M φ i hi ρ'' hκ
      (fun j hj ↦ hτ j (hlen ▸ hj))
      (fun s hs ↦ hsh s (by rw [shadow_mapU]; exact hs)))
  rw [hval e fun s hs ↦ List.mem_append_right _ hs] at key
  exact key

end Spec

theorem tDecideXPCK_tok : TOKN tDecideXPCK :=
  fun bs e r h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG hw ↦
    tDecideXPCK_spec bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

theorem tDecideXLCK_tok : TOKN tDecideXLCK :=
  fun bs e r h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG hw ↦
    tDecideXLCK_spec bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

theorem tDecideXBCK_tok : TOKN tDecideXBCK :=
  fun bs e r h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG hw ↦
    tDecideXBCK_spec bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

end Uni
