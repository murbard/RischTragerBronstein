import RischTragerBronstein.Mixed.ConicAtan
import RischTragerBronstein.Mixed.ConstFactor
import RischTragerBronstein.Mixed.UnifiedCheb

/-!
# Sines and cosines with the square root of a quadratic; sines and cosines of constants

* `trigConDecide`, `trigConDecide_spec`: the sine and the cosine of `b` read through
  `τ = exp(i b)` (`runTrigG_spec`), then the square root of a quadratic polynomial read on a line
  through a rational point of its conic (`uDecideConP`), then `chainK`. `√(x² + 1) sin x`: with
  `w = y + x`, `x = (w² − 1)/(2w)`, the reading is a tower over `ℚ(i)(w)`, where the expression with
  the radical and `exp(i x)` is outside every class.
* `trigCE`, `trigCE_spec`: an expression `a · f` in which `a` is built from rational numbers and
  the sines and cosines of the multiples of a rational constant `b` (`sin(1)²`), `f` without them:
  the value of `a` is a constant (`S′ = C′ = 0`), so `∫ a f` is elementary as soon as `∫ f` is
  (`HasElementaryIntegral.const_mul`); `f` is decided in the same field (generated over its
  constants by `x` and the values of the nodes of `f`, `S` and `C` being constants) by any decider
  correct in the shape of `uDecideS_spec`. It only answers "elementary": `a` may vanish.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-! ### The conic after the reading through `exp(i b)` -/

/-- **Sines and cosines with a conic**: `runTrigG` with `uDecideConP (chainK search cert)`. -/
def trigConDecide (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (b : UE) (e : UT) :
    Option Bool :=
  runTrigG (uDecideConP (chainK search cert)) b e

/-- **`trigConDecide` is correct**, for every search and every certificate function: an answer is
the decision for the value of `e` in every differential field generated over its constants by `x`,
the values `S`, `C` of the sine and of the cosine of `b` (`S′ = b′ C`, `C′ = −b′ S`,
`S² + C² = 1`) and the values of the other nodes. -/
theorem trigConDecide_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (b : UE) (e : UT) (ans : Bool)
    (h : trigConDecide search cert b e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigG_spec (uDecideConP (chainK search cert)) (uDecideConP_ok _ (chainK_ok search cert))
    b e ans h hC x ρ S C hx hR hS hCd hSC hG

/-! ### Constant factors with sines and cosines of a rational constant -/

namespace UT

/-- Built from rational numbers and the sines and cosines of the multiples of the argument. -/
def tcst : UT → Bool
  | .u (.cst _) => true
  | .u _ => false
  | .add a c => tcst a && tcst c
  | .mul a c => tcst a && tcst c
  | .neg a => tcst a
  | .inv a => tcst a
  | .sinK _ => true
  | .cosK _ => true

/-- `e = a · f`, `a` with `tcst`, `f` an expression of `UE`. -/
def splitT : UT → Option (UT × UE)
  | .u f => some (.u (.cst 1), f)
  | .mul p q =>
    if tcst (.mul p q) then some (.mul p q, .cst 1)
    else (splitT p).bind fun r ↦ (splitT q).map fun s ↦ (.mul r.1 s.1, .mul r.2 s.2)
  | .inv p =>
    if tcst p then some (.inv p, .cst 1)
    else (splitT p).map fun r ↦ (.inv r.1, .inv r.2)
  | .neg p =>
    if tcst p then some (.neg p, .cst 1)
    else (splitT p).map fun r ↦ (.neg r.1, r.2)
  | e => if tcst e then some (e, .cst 1) else none

lemma tcst_core_nodes : ∀ a : UT, tcst a = true → (a.core).nodes = []
  | .u (.cst _), _ => rfl
  | .u .x, h => by cases h
  | .u (.add _ _), h => by cases h
  | .u (.mul _ _), h => by cases h
  | .u (.neg _), h => by cases h
  | .u (.inv _), h => by cases h
  | .u (.root _ _), h => by cases h
  | .u (.exp _), h => by cases h
  | .u (.log _), h => by cases h
  | .u (.atan _), h => by cases h
  | .add a c, h => by
    simp only [tcst, Bool.and_eq_true] at h
    simp [core, UE.nodes, tcst_core_nodes a h.1, tcst_core_nodes c h.2]
  | .mul a c, h => by
    simp only [tcst, Bool.and_eq_true] at h
    simp [core, UE.nodes, tcst_core_nodes a h.1, tcst_core_nodes c h.2]
  | .neg a, h => by
    simp only [tcst] at h
    simp [core, tcst_core_nodes a h]
  | .inv a, h => by
    simp only [tcst] at h
    simp [core, tcst_core_nodes a h]
  | .sinK _, _ => rfl
  | .cosK _, _ => rfl

/-- The parts of a split. -/
lemma splitT_spec {E : Type*} [Field E] (x : E) (ρ : UE → E) (S C : E) :
    ∀ (e : UT) (a : UT) (f : UE), splitT e = some (a, f) →
      tcst a = true ∧ e.val x ρ S C = a.val x ρ S C * UE.val x ρ f ∧
      ∀ s, s ∈ (e.core).nodes ↔ s ∈ f.nodes
  | .u f, a, f', h => by
    simp only [splitT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, by simp [val, UE.val], fun s ↦ Iff.rfl⟩
  | .mul p q, a, f, h => by
    unfold splitT at h
    split_ifs at h with ht
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨ht, by simp [UE.val], fun s ↦ ?_⟩
      rw [tcst_core_nodes _ ht]
      simp [UE.nodes]
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s', hs', h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := splitT_spec x ρ S C p r.1 r.2 hr
      obtain ⟨h1', h2', h3'⟩ := splitT_spec x ρ S C q s'.1 s'.2 hs'
      refine ⟨by simp [tcst, h1, h1'], ?_, fun s ↦ ?_⟩
      · simp only [val, UE.val, h2, h2']
        ring
      · simp only [core, UE.nodes, List.mem_append, h3 s, h3' s]
  | .inv p, a, f, h => by
    unfold splitT at h
    split_ifs at h with ht
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simpa [tcst] using ht, by simp [UE.val], fun s ↦ ?_⟩
      rw [show (UT.inv p).core = p.core from rfl, tcst_core_nodes _ ht]
      simp [UE.nodes]
    · obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := splitT_spec x ρ S C p r.1 r.2 hr
      refine ⟨by simpa [tcst] using h1, ?_, fun s ↦ ?_⟩
      · simp only [val, UE.val, h2, mul_inv]
      · exact h3 s
  | .neg p, a, f, h => by
    unfold splitT at h
    split_ifs at h with ht
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simpa [tcst] using ht, by simp [UE.val], fun s ↦ ?_⟩
      rw [show (UT.neg p).core = p.core from rfl, tcst_core_nodes _ ht]
      simp [UE.nodes]
    · obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := splitT_spec x ρ S C p r.1 r.2 hr
      refine ⟨by simpa [tcst] using h1, ?_, fun s ↦ h3 s⟩
      simp only [val, h2]
      ring
  | .add p q, a, f, h => by
    unfold splitT at h
    split_ifs at h with ht
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨ht, by simp [UE.val], fun s ↦ ?_⟩
    rw [tcst_core_nodes _ ht]
    simp [UE.nodes]
  | .sinK k, a, f, h => by
    simp only [splitT, tcst, if_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp [UE.val], fun s ↦ by simp [core, UE.nodes]⟩
  | .cosK k, a, f, h => by
    simp only [splitT, tcst, if_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp [UE.val], fun s ↦ by simp [core, UE.nodes]⟩

/-- The sines and cosines of the multiples are constants when `S` and `C` are. -/
lemma csK_deriv {E : Type*} [Field E] [Differential E] (S C : E) (hS : S′ = 0) (hC : C′ = 0) :
    ∀ k : ℕ, ((csK S C k).1)′ = 0 ∧ ((csK S C k).2)′ = 0
  | 0 => by simp [csK]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := csK_deriv S C hS hC k
    simp only [csK, map_sub, map_add, Derivation.leibniz, h1, h2, hS, hC, smul_zero, add_zero,
      sub_self, and_self]

/-- The value of an expression with `tcst` is a constant when `S` and `C` are. -/
lemma tcst_deriv {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (S C : E) (hS : S′ = 0) (hC : C′ = 0) : ∀ a : UT, tcst a = true → (a.val x ρ S C)′ = 0
  | .u (.cst q), _ => by simp only [val, UE.val]; exact deriv_ratCast_L q
  | .u .x, h => by cases h
  | .u (.add _ _), h => by cases h
  | .u (.mul _ _), h => by cases h
  | .u (.neg _), h => by cases h
  | .u (.inv _), h => by cases h
  | .u (.root _ _), h => by cases h
  | .u (.exp _), h => by cases h
  | .u (.log _), h => by cases h
  | .u (.atan _), h => by cases h
  | .add a c, h => by
    simp only [tcst, Bool.and_eq_true] at h
    simp only [val, map_add, tcst_deriv x ρ S C hS hC a h.1, tcst_deriv x ρ S C hS hC c h.2,
      add_zero]
  | .mul a c, h => by
    simp only [tcst, Bool.and_eq_true] at h
    simp only [val, Derivation.leibniz, tcst_deriv x ρ S C hS hC a h.1,
      tcst_deriv x ρ S C hS hC c h.2, smul_zero, add_zero]
  | .neg a, h => by
    simp only [tcst] at h
    simp only [val, map_neg, tcst_deriv x ρ S C hS hC a h, neg_zero]
  | .inv a, h => by
    simp only [tcst] at h
    simp only [val, Derivation.leibniz_inv, tcst_deriv x ρ S C hS hC a h, smul_zero]
  | .sinK k, _ => (csK_deriv S C hS hC k).2
  | .cosK k, _ => (csK_deriv S C hS hC k).1

end UT

/-- **A constant factor with sines and cosines of a rational constant**: `e = a · f` (`splitT`),
"elementary" when `D` answers "elementary" on `f`. -/
def trigCE (D : UE → Option Bool) (b : UE) (e : UT) : Option Bool :=
  match b with
  | .cst _ =>
    match UT.splitT e with
    | some (_, f) => if D f = some true then some true else none
    | none => none
  | _ => none

/-- **`trigCE` is correct** for every decider `D` correct in the shape of `uDecideS_spec`
(`UOK`): an answer is the decision for the value of `e` in every differential field generated
over its constants by `x`, the values `S`, `C` of the sine and of the cosine of the constant `b`
(`S′ = b′ C`, `C′ = −b′ S`) and the values of the nodes. -/
theorem trigCE_spec (D : UE → Option Bool) (hD : UOK D) (b : UE) (e : UT) (ans : Bool)
    (h : trigCE D b e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold trigCE at h
  split at h
  next q =>
    split at h
    next a f hsp =>
      split_ifs at h with hDf
      obtain rfl := (Option.some.inj h).symm
      obtain ⟨ha, hval, hnodes⟩ := UT.splitT_spec x ρ S C e a f hsp
      have hb' : (UE.val x ρ (.cst q))′ = 0 := by simp only [UE.val]; exact deriv_ratCast_L q
      have hS0 : S′ = 0 := by rw [hS, hb', zero_mul]
      have hC0 : C′ = 0 := by rw [hCd, hb', zero_mul, neg_zero]
      -- the nodes of the shadow are those of `f`
      have hsh : ∀ s ∈ (e.shadow (.cst q)).nodes, s ∈ f.nodes := fun s hs ↦ by
        have : s ∈ (e.core).nodes := by simpa [UT.shadow, UE.nodes] using hs
        exact (hnodes s).mp this
      have hfs : ∀ s ∈ f.nodes, s ∈ (e.shadow (.cst q)).nodes := fun s hs ↦ by
        have : s ∈ (e.core).nodes := (hnodes s).mpr hs
        simpa [UT.shadow, UE.nodes] using this
      have hR' : Realizes x ρ f := realizes_mono hfs hR
      letI : Differential (constants E) := ⟨0⟩
      haveI : DifferentialAlgebra (constants E) E := ⟨fun c ↦ c.2⟩
      haveI : CharZero (constants E) := by
        constructor
        intro a b hab
        have h := congrArg (fun z : constants E ↦ (z : E)) hab
        exact_mod_cast h
      have hC' : ∀ c : constants E, c′ = 0 := fun _ ↦ rfl
      have hconst' : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap (constants E) E) :=
        fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
      have hG' : Gen (constants E) x ρ f := by
        intro z
        obtain ⟨Ts, hTs⟩ : ∃ Ts : Subfield E, Ts = (adjoin (constants E)
            (insert x (ρ '' {s | s ∈ f.nodes}))).toSubfield := ⟨_, rfl⟩
        have hcT : ∀ c : E, c′ = 0 → c ∈ Ts := fun c hc ↦ by
          rw [hTs]
          exact (adjoin (constants E) _).algebraMap_mem (⟨c, hc⟩ : constants E)
        have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
            (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow (.cst q)).nodes})) := hG z
        have hle : Subfield.closure (Set.range (algebraMap Kc E) ∪
            (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow (.cst q)).nodes})) ≤ Ts := by
          rw [Subfield.closure_le]
          rintro w (⟨k, rfl⟩ | (hw | hw | hw) | ⟨s, hs, rfl⟩)
          · exact hcT _ (by rw [deriv_algebraMap, hC, map_zero])
          · rw [hw, hTs]
            exact subset_adjoin (constants E) _ (Set.mem_insert _ _)
          · rw [hw]; exact hcT _ hS0
          · rw [Set.mem_singleton_iff.mp hw]; exact hcT _ hC0
          · rw [hTs]
            exact subset_adjoin (constants E) _ (Set.mem_insert_of_mem _ ⟨s, hsh s hs, rfl⟩)
        have := hle hz
        rw [hTs] at this
        exact this
      have key := hD f true hDf (constants E) E hC' hconst' x ρ hx hR' hG'
      rw [hval]
      exact ⟨fun _ ↦ (key.mp rfl).const_mul _ (UT.tcst_deriv x ρ S C hS0 hC0 a ha),
        fun _ ↦ rfl⟩
    next => cases h
  next => cases h

/-- The decider of the factor `f` in `trigCEc`: `chebDecide`, then `cfChain`. -/
def ceChain (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : UE) : Option Bool :=
  (chebDecide search cert f).orElse fun _ ↦ cfChain search cert f

lemma ceChain_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (ceChain search cert) :=
  UOK.orElse (fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    chebDecide_spec search cert e ans h hC hc x ρ hx hR hG) (cfChain_ok search cert)

/-- **A constant factor with sines and cosines of a rational constant**, the factor `f` decided by
`ceChain`. -/
def trigCEc (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (b : UE) (e : UT) :
    Option Bool :=
  trigCE (ceChain search cert) b e

/-- **`trigCEc` is correct**, for every search and every certificate function (`trigCE_spec`). -/
theorem trigCEc_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (b : UE) (e : UT) (ans : Bool)
    (h : trigCEc search cert b e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  trigCE_spec _ (ceChain_ok search cert) b e ans h hC x ρ S C hx hR hS hCd hG

/-- A square root of a quadratic polynomial among the nodes of the shadow, the only radical of a
non-constant rational function (the tool's gate for `trigConDecide`, no part of the theorem). -/
def trigConGate (b : UE) (e : UT) : Bool :=
  match (e.shadow b).nodes.eraseDups.filter rootNC with
  | [r] => conRoot r
  | _ => false

end Uni
