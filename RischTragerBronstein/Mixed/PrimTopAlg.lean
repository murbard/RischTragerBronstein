import RischTragerBronstein.Mixed.UnifiedTrigEPLog
import RischTragerBronstein.Mixed.UnifiedTwRead
import RischTragerBronstein.Mixed.UnifiedMobRad
import RischTragerBronstein.Mixed.UnifiedIbp
import RischTragerBronstein.Mixed.OneRadX
import RischTragerBronstein.Mixed.PrimGen

/-!
# Radicals over linear exponentials and `a₁ · log u + a₀` over an algebraic base (a173)

1. **`Uni.expLinRadDecide`** (`expLinRadDecide_ok : UOK (expLinRadDecide search cert)`):
   Composes `twrRead` (`x = s w + r` then `v = exp w`, `w = log v`) with `uDecideMob`
   (`u = (v + β)^{1/n}`, `v = u^n - β`). Turns `s1086 = x (exp(-2x - 1) - 2)^{1/3}` (36 s in
   `krDecideC`) into a rational-log integrand in `ℚ(u)(log(u^3 + 2))`, decided in `< 10` ms
   along with elementary counterparts such as `((x + 1) exp(-2x - 1) - 3) (exp(-2x - 1) - 2)^{1/3}`.

2. **`Uni.primTopAlgN`** (`primTopAlgN_ok : UOK D → UOK (primTopAlgN D)`):
   When `e = r₁ θ + r₀` (`linTh θ e = some (some r₁, r₀)`) where `θ` is a non-exact logarithm
   `log u₀` or arctangent `atan u₀` (`u₀ ∈ ℚ(x)`) and all other nodes of `e` are pure radicals
   `yᵢ = root(kᵢ, pᵢ)` (`kᵢ ≥ 1`, `pᵢ ∈ ℚ(x)`), `Curves.poly_of_lift_prim` (`d = 1`) over the
   algebraic extension `F₁ = C(x, y₁, …)` inside any elementary extension `K' ⊇ E` reduces
   elementary integrability of `r₁ θ + r₀` to `p₁′ + 2 η p₂ = r₁` with `p₂′ = 0`, so
   `(p₁ + 2 p₂ θ)′ = r₁` in `K'`, forcing `HasElementaryIntegral r₁` in `E`.
   Thus `D r₁' = some false` (e.g. `D = uDecideORX` on `36 (v^3 + 1)^{1/3}`) certifies
   `¬HasElementaryIntegral e`. Composed with `twrRead` / `twrReadP` (`twrPrimTopAlgN`,
   `twrPrimTopAlgP`), this certifies `(x + 2) exp(x/6) (exp(x/2) + 1)^{1/3}` (and
   `x (exp x + exp(x/2 + 1))^{1/3}` after factoring out `exp((x/2 + 1)/3)`) in `< 20` ms.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Biquad

/-! ### Part 1: Linear-exponential + Möbius-radical substitution (`s1086`) -/

theorem uDecideMob_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (uDecideMob search cert) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideMob_spec search cert e ans h hC hc x ρ hx hR hG

/-- **`twrRead` composed with `uDecideMob`**: affine shift on a linear exponential/logarithm
argument, substitution `v = exp w` (`w = log v`), then Möbius radical substitution
`u = ((α v + β)/(γ v + δ))^{1/k}`. -/
def expLinRadDecide (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  twrRead (uDecideMob search cert) e

theorem expLinRadDecide_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (expLinRadDecide search cert) :=
  twrRead_ok _ (uDecideMob_ok search cert)

theorem expLinRadDecide_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : expLinRadDecide search cert e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  expLinRadDecide_ok search cert e ans h Kc E hC hconst x ρ hx hR hG

/-! ### Part 2: Degree-1 primitive (`log u₀` / `atan u₀`) over an algebraic radical base -/

/-- A node `.root k p` with `k ≥ 1` and `p` rational in `x` (`p.nodes = []`). -/
def isAlgRootNode : UE → Bool
  | .root k p => decide (1 ≤ k) && p.nodes.isEmpty
  | _ => false

/-- Pad `r` with `0 · n` so its node list includes `ns` without changing `UE.val`. -/
def ptPadZeroNodes (r : UE) : List UE → UE
  | [] => r
  | n :: ns => ptPadZeroNodes (.add r (.mul (.cst 0) n)) ns

lemma ptPadZeroNodes_val {E : Type} [Field E] (x : E) (ρ : UE → E) :
    ∀ (ns : List UE) (r : UE), UE.val x ρ (ptPadZeroNodes r ns) = UE.val x ρ r
  | [], r => rfl
  | n :: ns, r => by
    rw [ptPadZeroNodes, ptPadZeroNodes_val x ρ ns]
    simp [UE.val]

lemma pt_val_map_hom {E K' : Type} [Field E] [CharZero E] [Field K'] [CharZero K']
    (ψ : E →+* K') (x : E) (ρ : UE → E) :
    ∀ e : UE, ψ (UE.val x ρ e) = UE.val (ψ x) (fun n ↦ ψ (ρ n)) e
  | .x => rfl
  | .cst q => map_ratCast ψ q
  | .add a b => by simp [UE.val, pt_val_map_hom ψ x ρ a, pt_val_map_hom ψ x ρ b]
  | .mul a b => by simp [UE.val, pt_val_map_hom ψ x ρ a, pt_val_map_hom ψ x ρ b]
  | .neg a => by simp [UE.val, pt_val_map_hom ψ x ρ a]
  | .inv a => by simp [UE.val, pt_val_map_hom ψ x ρ a]
  | .root _ _ | .exp _ | .log _ | .atan _ => rfl

/-- Node invariants for `e = r₁ θ + r₀` over an algebraic radical base. -/
def ptAlgOK (e θ r₁' r₀ : UE) : Bool :=
  decide (θ ∈ e.nodes) && rootsPos r₁' &&
    r₁'.nodes.all isAlgRootNode &&
    r₁'.nodes.all (fun m ↦ decide (m ∈ e.nodes) && decide (m ≠ θ)) &&
    e.nodes.all (fun m ↦ decide (m = θ) || decide (m ∈ r₁'.nodes)) &&
    r₀.nodes.all (fun m ↦ decide (m ∈ r₁'.nodes))

/-- Try one primitive candidate `(isAt, u₀)` (`θ = log u₀` or `atan u₀`). -/
def primTopAlgTry (D : UE → Option Bool) (isAt : Bool) (u₀ e : UE) : Option Bool :=
  let θ := primNodeU isAt u₀
  if u₀.nodes.isEmpty then
    (primED isAt u₀).bind fun ED ↦
      let Iη := CPoly.integrateRational ED.1 ED.2
      if primChk isAt u₀ ED.1 ED.2 && !CPoly.isZero ED.2 &&
          CPoly.rationalCheck ED.1 ED.2 Iη && !CPoly.isZero Iη.r then
        match linTh θ e with
        | some (some r₁, r₀) =>
          let algNs := e.nodes.eraseDups.filter (· != θ)
          let r₁' := ptPadZeroNodes r₁ algNs
          if ptAlgOK e θ r₁' r₀ then
            match D r₁' with
            | some false => some false
            | _ => none
          else none
        | _ => none
      else none
  else none

/-- **Certify `¬HasElementaryIntegral (r₁ θ + r₀)`** over an algebraic radical base when `D`
certifies `¬HasElementaryIntegral r₁`. -/
def primTopAlgN (D : UE → Option Bool) (e : UE) : Option Bool :=
  let cands := e.nodes.eraseDups.filterMap fun m ↦
    match m with
    | .log u => some (false, u)
    | .atan u => some (true, u)
    | _ => none
  cands.findSome? fun pu ↦ primTopAlgTry D pu.1 pu.2 e

section AlgTranscendence

/-- Adjoining a root `y` of `y^k = a ∈ M` (`k ≥ 1`) preserves transcendence of `t` over `M`. -/
lemma transcendental_sup_of_pow_mem {Cc K' : Type} [Field Cc] [Field K'] [Algebra Cc K']
    (M : IntermediateField Cc K') (t y : K') (htr : Transcendental M t)
    (k : ℕ) (hk : 1 ≤ k) (a : K') (ha : a ∈ M) (hy : y ^ k = a) :
    Transcendental (M ⊔ Cc⟮y⟯ : IntermediateField Cc K') t := by
  have hint : IsIntegral M y := by
    refine ⟨X ^ k - C (⟨a, ha⟩ : M), monic_X_pow_sub_C _ (by omega), ?_⟩
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    exact sub_eq_zero.mpr (by change y ^ k = a; exact hy)
  have _ : Algebra.IsAlgebraic M (M⟮y⟯) := IntermediateField.isAlgebraic_adjoin_simple hint
  have htr_my : Transcendental (M⟮y⟯) t := by
    intro halg
    have _ : Algebra.IsAlgebraic (M⟮y⟯) ((M⟮y⟯)⟮t⟯) :=
      IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    have _ : Algebra.IsAlgebraic M ((M⟮y⟯)⟮t⟯) :=
      Algebra.IsAlgebraic.trans M (M⟮y⟯) ((M⟮y⟯)⟮t⟯)
    let z : (M⟮y⟯)⟮t⟯ := ⟨t, mem_adjoin_simple_self _ t⟩
    obtain ⟨P, hP0, hPz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := M) z
    apply htr
    refine ⟨P, hP0, ?_⟩
    have h1 := congrArg (algebraMap ((M⟮y⟯)⟮t⟯) K') hPz
    rw [map_zero] at h1
    rw [aeval_def] at h1 ⊢
    rw [hom_eval₂] at h1
    exact h1
  intro ⟨P, hP0, hPt⟩
  have hmem : ∀ z : (M ⊔ Cc⟮y⟯ : IntermediateField Cc K'),
      z.1 ∈ (M⟮y⟯ : IntermediateField M K') := by
    rintro ⟨zval, hz⟩
    rwa [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at hz
  let j : (M ⊔ Cc⟮y⟯ : IntermediateField Cc K') →+* (M⟮y⟯ : IntermediateField M K') :=
    { toFun := fun z ↦ ⟨z.1, hmem z⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hj_inj : Function.Injective j := fun u v huv ↦
    Subtype.ext (congrArg (fun x : (M⟮y⟯ : IntermediateField M K') ↦ x.1) huv)
  apply htr_my
  refine ⟨P.map j, (Polynomial.map_ne_zero_iff hj_inj).mpr hP0, ?_⟩
  rw [aeval_def, eval₂_map]
  exact hPt

def adjoinNodeList {Cc K' : Type} [Field Cc] [Field K'] [Algebra Cc K']
    (ρK : UE → K') (M₀ : IntermediateField Cc K') : List UE → IntermediateField Cc K'
  | [] => M₀
  | m :: ms => adjoinNodeList ρK M₀ ms ⊔ Cc⟮ρK m⟯

lemma le_adjoinNodeList_base {Cc K' : Type} [Field Cc] [Field K'] [Algebra Cc K']
    (ρK : UE → K') (M₀ : IntermediateField Cc K') :
    ∀ ms : List UE, M₀ ≤ adjoinNodeList ρK M₀ ms
  | [] => le_rfl
  | _ :: ms => (le_adjoinNodeList_base ρK M₀ ms).trans le_sup_left

lemma mem_adjoinNodeList_of_mem {Cc K' : Type} [Field Cc] [Field K'] [Algebra Cc K']
    (ρK : UE → K') (M₀ : IntermediateField Cc K') :
    ∀ (ms : List UE) (m : UE), m ∈ ms → ρK m ∈ adjoinNodeList ρK M₀ ms
  | [], _, hm => by cases hm
  | m₀ :: ms, m, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (le_sup_right : Cc⟮ρK m⟯ ≤ _) (mem_adjoin_simple_self Cc (ρK m))
    · exact (le_sup_left : adjoinNodeList ρK M₀ ms ≤ _) (mem_adjoinNodeList_of_mem ρK M₀ ms m hm)

lemma transcendental_adjoinNodeList {Cc K' : Type} [Field Cc] [Field K'] [Algebra Cc K']
    (xK t : K') (ρK : UE → K')
    (htr₀ : Transcendental Cc⟮xK⟯ t) :
    ∀ (ms : List UE),
      (∀ m ∈ ms, isAlgRootNode m = true) →
      (∀ k p, UE.root k p ∈ ms → ρK (.root k p) ^ k = UE.val xK ρK p) →
      Transcendental (adjoinNodeList ρK (Cc⟮xK⟯) ms) t
  | [], _, _ => htr₀
  | m :: ms, halg, hpow => by
    have ih := transcendental_adjoinNodeList xK t ρK htr₀ ms
      (fun m' hm' ↦ halg m' (List.mem_cons_of_mem _ hm'))
      (fun k p hkp ↦ hpow k p (List.mem_cons_of_mem _ hkp))
    have hm_alg := halg m (List.mem_cons_self ..)
    cases m with
    | root k p =>
      simp only [isAlgRootNode, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hm_alg
      obtain ⟨hk1, hp_empty⟩ := hm_alg
      have hp_mem0 : UE.val xK ρK p ∈ Cc⟮xK⟯ :=
        val_mem_of_nodes xK ρK (Cc⟮xK⟯) (mem_adjoin_simple_self Cc xK) p
          (fun s hs ↦ by rw [hp_empty] at hs; cases hs)
      have hp_mem : UE.val xK ρK p ∈ adjoinNodeList ρK (Cc⟮xK⟯) ms :=
        le_adjoinNodeList_base ρK (Cc⟮xK⟯) ms hp_mem0
      exact transcendental_sup_of_pow_mem (adjoinNodeList ρK (Cc⟮xK⟯) ms) t (ρK (.root k p))
        ih k hk1 (UE.val xK ρK p) hp_mem (hpow k p (List.mem_cons_self ..))
    | _ => simp [isAlgRootNode] at hm_alg

lemma transcendental_mono {Cc K' : Type} [Field Cc] [Field K'] [Algebra Cc K']
    {F₁ F₂ : IntermediateField Cc K'} (hle : F₁ ≤ F₂) {t : K'} (htr : Transcendental F₂ t) :
    Transcendental F₁ t := by
  intro ⟨P, hP0, hPt⟩
  let j : F₁ →+* F₂ :=
    { toFun := fun z ↦ ⟨z.1, hle z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hj_inj : Function.Injective j := fun u v huv ↦
    Subtype.ext (congrArg (fun x : F₂ ↦ x.1) huv)
  apply htr
  refine ⟨P.map j, (Polynomial.map_ne_zero_iff hj_inj).mpr hP0, ?_⟩
  rw [aeval_def, eval₂_map]
  exact hPt

end AlgTranscendence

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- combines subG_spec on r₁' in E with poly_of_lift_prim (d = 1) over F₁ in K'
theorem primTopAlgTry_spec (D : UE → Option Bool) (hD : UOK D) (isAt : Bool) (u₀ e : UE)
    (ans : Bool) (h : primTopAlgTry D isAt u₀ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold primTopAlgTry at h
  dsimp only at h
  set θ := primNodeU isAt u₀
  split_ifs at h with hu₀_emp
  rw [List.isEmpty_iff] at hu₀_emp
  obtain ⟨ED, -, h⟩ := Option.bind_eq_some_iff.mp h
  set Iη := CPoly.integrateRational ED.1 ED.2
  split_ifs at h with hprim
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hprim
  obtain ⟨⟨⟨hpc, hEd⟩, hrc⟩, hr0⟩ := hprim
  split at h
  · rename_i r₁ r₀ hlin
    set algNs := e.nodes.eraseDups.filter (· != θ)
    set r₁' := ptPadZeroNodes r₁ algNs
    split_ifs at h with hok
    cases hDr : D r₁' with
    | none => rw [hDr] at h; cases h
    | some b =>
      cases b with
      | true => rw [hDr] at h; cases h
      | false =>
        rw [hDr] at h
        obtain rfl := Option.some.inj h
        simp only [Bool.false_eq_true, false_iff]
        simp only [ptAlgOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          Bool.or_eq_true] at hok
        obtain ⟨⟨⟨⟨⟨hθm, hpos⟩, halg_nodes⟩, hsub₁⟩, hback⟩, hsub₀⟩ := hok
        have hR₁ : Realizes x ρ r₁' := realizes_mono (fun m hm ↦ (hsub₁ m hm).1) hR
        have hgen_θ : ∀ z : E,
            z ∈ adjoin Kc (insert (ρ θ) (insert x (ρ '' {s | s ∈ r₁'.nodes}))) := by
          intro z
          refine (adjoin_le_iff.mpr ?_) (hG z)
          rintro v (rfl | ⟨m, hm, rfl⟩)
          · exact subset_adjoin Kc _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          · rcases hback m hm with rfl | hm₂
            · exact subset_adjoin Kc _ (Set.mem_insert _ _)
            · exact subset_adjoin Kc _
                (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨m, hm₂, rfl⟩))
        have hu₀_mem : UE.val x ρ u₀ ∈
            adjoin Kc (insert x (ρ '' {s | s ∈ r₁'.nodes})) :=
          val_mem_of_nodes x ρ _ (subset_adjoin Kc _ (Set.mem_insert _ _)) u₀
            (fun m hm ↦ by rw [hu₀_emp] at hm; cases hm)
        have hθ_kind : ((ρ θ)′ = (UE.val x ρ u₀)′ * ρ θ ∧ ρ θ ≠ 0) ∨
            ((ρ θ)′ = (UE.val x ρ u₀)′ / UE.val x ρ u₀ ∧ UE.val x ρ u₀ ≠ 0) ∨
            ((ρ θ)′ = (UE.val x ρ u₀)′ / (1 + UE.val x ρ u₀ ^ 2) ∧
              1 + UE.val x ρ u₀ ^ 2 ≠ 0) ∨
            (ρ θ)′ = (UE.val x ρ u₀)′ * (1 + ρ θ ^ 2) ∨
            (∃ k : ℕ, 0 < k ∧ ρ θ ^ k = UE.val x ρ u₀) := by
          cases isAt with
          | false => exact Or.inr (Or.inl (hR.2.2.1 u₀ hθm))
          | true => exact Or.inr (Or.inr (Or.inl (hR.2.2.2.1 u₀ hθm)))
        -- Step 1: `¬HasElementaryIntegral (UE.val x ρ r₁')` in `E` via `subG_spec`
        have hno_r₁ : ¬HasElementaryIntegral (UE.val x ρ r₁') := by
          have hiff := subG_spec r₁' false
            (fun K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
              hD r₁' false hDr K' F' hC' hc' x' ρ' hx' hR' hG')
            hpos hC hconst x ρ hx hR₁ (ρ θ) (UE.val x ρ u₀) hu₀_mem hθ_kind hgen_θ
          exact fun h1 ↦ Bool.noConfusion (hiff.mpr h1)
        -- Step 2: assume `HasElementaryIntegral (UE.val x ρ e)` and reduce to `r₁'`
        intro hEl
        obtain ⟨K', _, _, _, _, hExt, g, hg⟩ := hEl
        set ψ := algebraMap E K'
        have _ : CharZero K' := charZero_of_injective_algebraMap ψ.injective
        have hψd : ∀ z : E, (ψ z)′ = ψ z′ := fun z ↦ deriv_algebraMap z
        -- Algebraic base `N₀ ⊆ E`
        set S₀ : Set E := insert x (ρ '' {s | s ∈ r₁'.nodes})
        set N₀ : IntermediateField Kc E := adjoin Kc S₀
        have hxN₀ : x ∈ N₀ := subset_adjoin Kc S₀ (Or.inl rfl)
        have hnN₀ : ∀ n ∈ r₁'.nodes, ρ n ∈ N₀ := fun n hn ↦
          subset_adjoin Kc S₀ (Or.inr ⟨n, hn, rfl⟩)
        have hx'N₀ : x′ ∈ N₀ := by rw [hx]; exact one_mem N₀
        have hN₀c : DerivClosed N₀ := by
          have hcl := (derivClosed_bot (F := Kc) (K := E)).adjoin_set S₀ (by
            intro w hw
            refine (le_sup_right : adjoin Kc S₀ ≤ ⊥ ⊔ adjoin Kc S₀) ?_
            rcases hw with rfl | ⟨n, hn, rfl⟩
            · exact hx'N₀
            · exact node_deriv_mem N₀ x ρ hxN₀ hx'N₀ r₁' hR₁ hpos hnN₀ r₁'
                (fun _ hs ↦ hs) n hn)
          rwa [bot_sup_eq] at hcl
        let _ : Differential N₀ := differentialOfDerivClosed hN₀c
        have _ : DifferentialAlgebra N₀ E := differentialAlgebra_of_derivClosed hN₀c
        have hgen_top : adjoin N₀ ({ρ θ} : Set E) = (⊤ : IntermediateField N₀ E) := by
          rw [eq_top_iff]
          intro z _
          have hz := hgen_θ z
          have hle : (adjoin Kc (insert (ρ θ) S₀)).toSubfield ≤
              (adjoin N₀ ({ρ θ} : Set E)).toSubfield := by
            rw [IntermediateField.adjoin_toSubfield]
            refine Subfield.closure_le.mpr ?_
            rintro w (⟨k, rfl⟩ | rfl | hw)
            · exact (adjoin N₀ ({ρ θ} : Set E)).algebraMap_mem (algebraMap Kc N₀ k)
            · exact subset_adjoin N₀ ({ρ θ} : Set E) (Set.mem_singleton _)
            · exact (adjoin N₀ ({ρ θ} : Set E)).algebraMap_mem ⟨w, subset_adjoin Kc S₀ hw⟩
          exact hle hz
        have hθE_d : (ρ θ)′ = _root_.Biquad.P x ED.1 / _root_.Biquad.P x ED.2 := by
          cases isAt <;> exact prim_deriv _ u₀ ED.1 ED.2 hpc hC x ρ hx e hR hθm
        have hP_N₀ : ∀ q : CPoly ℚ, _root_.Biquad.P x q ∈ N₀ := fun q ↦ by
          change aeval x (toPoly q) ∈ N₀
          induction (toPoly q) using Polynomial.induction_on' with
          | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact add_mem hp₁ hp₂
          | monomial n c =>
            rw [aeval_monomial]
            change (c : E) * x ^ n ∈ N₀
            exact mul_mem (SubfieldClass.ratCast_mem N₀ c) (pow_mem hxN₀ n)
        set η₀ : N₀ := ⟨_root_.Biquad.P x ED.1 / _root_.Biquad.P x ED.2,
          div_mem (hP_N₀ ED.1) (hP_N₀ ED.2)⟩
        have ht_N₀ : (ρ θ)′ = algebraMap N₀ E η₀ := hθE_d
        have hr₁'_mem : UE.val x ρ r₁' ∈ N₀ :=
          val_mem_of_nodes x ρ N₀ hxN₀ r₁' hnN₀
        have hr₀_mem : UE.val x ρ r₀ ∈ N₀ :=
          val_mem_of_nodes x ρ N₀ hxN₀ r₀ (fun m hm ↦ hnN₀ m (hsub₀ m hm))
        set r₁_N : N₀ := ⟨UE.val x ρ r₁', hr₁'_mem⟩
        set r₀_N : N₀ := ⟨UE.val x ρ r₀, hr₀_mem⟩
        set A_poly : N₀[X] := C r₀_N + C r₁_N * X
        have hA_deg : A_poly.natDegree ≤ 1 := by
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · simp
          · exact (natDegree_C_mul_le _ _).trans (by simp)
        have hA_eval : aeval (ρ θ) A_poly = UE.val x ρ e := by
          have hv := linTh_val x ρ θ e (some r₁, r₀) hlin
          have hpad := ptPadZeroNodes_val x ρ algNs r₁
          have hθval : UE.val x ρ θ = ρ θ := by cases isAt <;> rfl
          simp only [A_poly, map_add, map_mul, aeval_C, aeval_X, hv, oval, hθval, ← hpad]
          change UE.val x ρ r₀ + UE.val x ρ r₁' * ρ θ = _
          ring
        -- Algebraic base `F₁ ⊆ K'` over `Cc = constants K'`
        let Cc := constants K'
        let _ : Differential Cc := ⟨0⟩
        have _ : DifferentialAlgebra Cc K' := ⟨fun c ↦ c.2⟩
        set xK := ψ x
        set ρK : UE → K' := fun n ↦ ψ (ρ n)
        have hxK : xK′ = 1 := by rw [hψd, hx, map_one]
        set S₁ : Set K' := insert xK (ρK '' {s | s ∈ r₁'.nodes})
        set F₁ : IntermediateField Cc K' := adjoin Cc S₁
        have hxF₁ : xK ∈ F₁ := subset_adjoin Cc S₁ (Or.inl rfl)
        have hnF₁ : ∀ n ∈ r₁'.nodes, ρK n ∈ F₁ := fun n hn ↦
          subset_adjoin Cc S₁ (Or.inr ⟨n, hn, rfl⟩)
        have hx'F₁ : xK′ ∈ F₁ := by rw [hxK]; exact one_mem F₁
        have hR₁K : Realizes xK ρK r₁' := by
          refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
            fun c hn _ _ _ ↦ ?_⟩
          · change (ψ (ρ (.root k a))) ^ k = _
            rw [← map_pow, hR₁.1 k a hn, pt_val_map_hom ψ x ρ a]
          · have := halg_nodes (.exp a) hn; simp [isAlgRootNode] at this
          · have := halg_nodes (.log a) hn; simp [isAlgRootNode] at this
          · have := halg_nodes (.atan a) hn; simp [isAlgRootNode] at this
          · have := halg_nodes _ hn; simp [isAlgRootNode] at this
        have hF₁c : DerivClosed F₁ := by
          have hcl := (derivClosed_bot (F := Cc) (K := K')).adjoin_set S₁ (by
            intro w hw
            refine (le_sup_right : adjoin Cc S₁ ≤ ⊥ ⊔ adjoin Cc S₁) ?_
            rcases hw with rfl | ⟨n, hn, rfl⟩
            · exact hx'F₁
            · exact node_deriv_mem F₁ xK ρK hxF₁ hx'F₁ r₁' hR₁K hpos hnF₁ r₁'
                (fun _ hs ↦ hs) n hn)
          rwa [bot_sup_eq] at hcl
        have hN₀_to_F₁ : ∀ f : N₀, ψ (algebraMap N₀ E f) ∈ F₁ := by
          intro f
          have hf : (f : E) ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪ S₀) := by
            rw [← IntermediateField.adjoin_toSubfield]; exact f.2
          refine (Subfield.closure_le (t := F₁.toSubfield.comap ψ)).mpr ?_ hf
          rintro w (⟨k, rfl⟩ | rfl | ⟨n, hn, rfl⟩)
          · exact F₁.algebraMap_mem
              ⟨ψ (algebraMap Kc E k), by rw [mem_constants, hψd, deriv_algebraMap, hC, map_zero,
                map_zero]⟩
          · exact hxF₁
          · exact hnF₁ n hn
        have hvKd : (ρK θ)′ = _root_.Biquad.P xK ED.1 / _root_.Biquad.P xK ED.2 := by
          change (ψ (ρ θ))′ = _
          rw [hψd, hθE_d, map_div₀, Differential.XB.map_P_rat, Differential.XB.map_P_rat]
        have htr₀ : Transcendental (Cc⟮xK⟯ : IntermediateField Cc K') (ρK θ) :=
          Differential.XB.transcendental_primBase xK hxK (ρK θ) ED.1 ED.2 Iη hEd hrc hr0 hvKd
        have htr_list : Transcendental (adjoinNodeList ρK (Cc⟮xK⟯) r₁'.nodes) (ρK θ) :=
          transcendental_adjoinNodeList xK (ρK θ) ρK htr₀ r₁'.nodes halg_nodes hR₁K.1
        have hF₁_le : F₁ ≤ adjoinNodeList ρK (Cc⟮xK⟯) r₁'.nodes := by
          rw [adjoin_le_iff]
          rintro w (rfl | ⟨n, hn, rfl⟩)
          · exact le_adjoinNodeList_base ρK (Cc⟮xK⟯) r₁'.nodes (mem_adjoin_simple_self Cc xK)
          · exact mem_adjoinNodeList_of_mem ρK (Cc⟮xK⟯) r₁'.nodes n hn
        have htr_F₁ : Transcendental F₁ (ψ (ρ θ)) := transcendental_mono hF₁_le htr_list
        -- Apply `Curves.poly_of_lift_prim` with `d = 1`
        obtain ⟨p, -, hrec, htop, -⟩ := Curves.poly_of_lift_prim (F₀ := N₀) (K := E) (ρ θ)
          hgen_top η₀ ht_N₀ A_poly 1 hA_deg K' hExt g (by rw [hA_eval]; exact hg)
          F₁ hF₁c hN₀_to_F₁ htr_F₁
        have hp1 := hrec 1 le_rfl
        have hcoeff1 : A_poly.coeff 1 = r₁_N := by simp [A_poly]
        rw [hcoeff1] at hp1
        have hG_antideriv : (p 1 + ((2 : ℕ) : K') * p 2 * ψ (ρ θ))′ = ψ (UE.val x ρ r₁') := by
          have h2c : (((2 : ℕ) : K'))′ = 0 := by
            have : ((2 : ℕ) : K') = ((2 : ℚ) : K') := by norm_num
            rw [this, Differential.deriv_ratCast_L]
          have hθK' : (ψ (ρ θ))′ = ψ (algebraMap N₀ E η₀) := by rw [hψd, ht_N₀]
          have hr₁_eq : (algebraMap E K') (algebraMap N₀ E r₁_N) = ψ (UE.val x ρ r₁') := rfl
          rw [hr₁_eq] at hp1
          rw [map_add, Derivation.leibniz, Derivation.leibniz, h2c, htop, hθK']
          simp only [smul_eq_mul, mul_zero, add_zero]
          linear_combination hp1
        exact hno_r₁ ⟨K', inferInstance, inferInstance, inferInstance, inferInstance, hExt,
          p 1 + ((2 : ℕ) : K') * p 2 * ψ (ρ θ), hG_antideriv⟩
  · cases h

theorem primTopAlgN_spec (D : UE → Option Bool) (hD : UOK D) (e : UE) (ans : Bool)
    (h : primTopAlgN D e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold primTopAlgN at h
  obtain ⟨pu, -, hpu⟩ := List.exists_of_findSome?_eq_some h
  exact primTopAlgTry_spec D hD pu.1 pu.2 e ans hpu hC hconst x ρ hx hR hG

end Spec

theorem primTopAlgN_ok (D : UE → Option Bool) (hD : UOK D) : UOK (primTopAlgN D) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    primTopAlgN_spec D hD e ans h hC hc x ρ hx hR hG

/-- Direct and `twrRead`-shifted non-integrability decider with `uDecideORX` on the algebraic
leading coefficient. -/
def twrPrimTopAlgN (e : UE) : Option Bool :=
  (primTopAlgN uDecideORX e).orElse fun _ ↦ twrRead (primTopAlgN uDecideORX) e

theorem twrPrimTopAlgN_ok : UOK twrPrimTopAlgN :=
  (primTopAlgN_ok uDecideORX uDecideORX_ok).orElse
    (twrRead_ok _ (primTopAlgN_ok uDecideORX uDecideORX_ok))

/-- Dependent-exponential (`TWP`) form of `twrPrimTopAlgN`, deciding e.g.
`(x + 2) exp(x/6) (exp(x/2) + 1)^{1/3}`. -/
def twrPrimTopAlgP (a : UE) (e : TWP) : Option Bool :=
  twrPrimTopAlgN (e.read a)

theorem twrPrimTopAlgP_spec (a : UE) (e : TWP) (ans : Bool)
    (h : twrPrimTopAlgP a e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ (e.read a))
    (hG : Gen Kc x ρ (e.read a)) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ a) :=
  twpRun_spec twrPrimTopAlgN twrPrimTopAlgN_ok a e ans h hC hconst x ρ hx hR hG

end Uni
