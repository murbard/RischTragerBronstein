import RischTragerBronstein.Mixed.UnifiedSubA
import RischTragerBronstein.Mixed.UnifiedHalf
import RischTragerBronstein.Mixed.UnifiedRadNorm

/-!
# `g(asin L)/√(1 − L²)` read in `u = asin L`, and `g(atan x)/(1 + x²)` with any factor `1 + x²`

**The arcsine substitution.** `asin L` is parsed as the node `atan(L/√(1 − L²))` (`asinN L`).
For `L = q + p x` (`p ≠ 0`) put `S = L`, `C = √(1 − L²)` (the node `root 2 (1 − L²)`) and
`u = asin L`: with the derivation `D = (C/p) d/dx`,
`D u = 1`, `D S = C`, `D C = −S`, `S² + C² = 1` — `S`, `C` are a sine and a cosine of `u`. The
expression is read as a trigonometric expression in `u` (`sgS`: `asin L ↦ u`, `L ↦ sin u`,
`√(1 − L²) ↦ cos u`, `x ↦ (sin u − q)/p`), times `dx/du = C/p` (a factor `1/√(1 − L²)` of the
integrand is cancelled first, `divBy`). Every decision of trigonometric expressions in the shape
of `hDecideG_spec` then decides the integrand (`aDecideG_spec`).

**Without sine and cosine** (`tNoTrig`): when the expression in `u` has no `sin u`, `cos u`
(`g(asin x)/√(1 − x²)`: `exp(asin x)/√(1 − x²)`, `1/(√(1 − x²) √(asin x))`), it is a unified
expression `g(u)`; the field is that of `g(u)` with `tan(u/2) = S/(1 + C)`, a tangent generator
(`subG_spec`), so `uDecideS` on `g(u)` decides it (`tNoTrig_spec`). Otherwise `hDecideX` (the
reading in `tan(u/2)`). The decision of the tool: `aDecideX`, `aDecideX_spec`.

**`uDecideA1`**: `uDecideA0` (`g(atan x)/(1 + x²)` read in `u = atan x`) after the factor
`1/(1 + x²)` is found anywhere in a product (`1/((1 + x²) √(atan x))`, the parser's
`1 * 1/((1 + x^2) * root(atan x, 2))`), as any polynomial expression equal to `1 + x²`
(`uDecideA1_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-! ### A factor of a product, and a factor `1/r` of an expression -/

/-- `m = r · m'` for a factor `r` with `ok r`. -/
def mulBy (ok : UE → Bool) : UE → Option UE
  | .mul a b =>
    if ok a then some b
    else if ok b then some a
    else match mulBy ok a with
      | some a' => some (.mul a' b)
      | none => (mulBy ok b).map fun b' ↦ .mul a b'
  | .neg a => (mulBy ok a).map .neg
  | _ => none

/-- `e = r⁻¹ · g` for a factor `r` with `ok r` (in each term of a sum). -/
def divBy (ok : UE → Bool) : UE → Option UE
  | .inv a => if ok a then some (.cst 1) else (mulBy ok a).map .inv
  | .mul a b =>
    match divBy ok a with
    | some g => some (.mul g b)
    | none => (divBy ok b).map fun g ↦ .mul a g
  | .neg a => (divBy ok a).map .neg
  | .add a b => (divBy ok a).bind fun ga ↦ (divBy ok b).map fun gb ↦ .add ga gb
  | _ => none

section Factor

variable {E : Type*} [Field E] (x : E) (ρ : UE → E) (ok : UE → Bool) (v : E)

lemma mulBy_val (hok : ∀ r, ok r = true → UE.val x ρ r = v) :
    ∀ (m m' : UE), mulBy ok m = some m' → UE.val x ρ m = v * UE.val x ρ m'
  | .mul a b, m', h => by
    simp only [mulBy] at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      simp only [UE.val, hok a h1]
    · obtain rfl := Option.some.inj h
      simp only [UE.val, hok b h2]
      ring
    · rcases ha : mulBy ok a with _ | a'
      · rw [ha] at h
        obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [UE.val, mulBy_val hok b b' hb]
        ring
      · rw [ha] at h
        obtain rfl := Option.some.inj h
        simp only [UE.val, mulBy_val hok a a' ha]
        ring
  | .neg a, m', h => by
    simp only [mulBy] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, mulBy_val hok a a' ha]
    ring
  | .x, _, h => by simp [mulBy] at h
  | .cst _, _, h => by simp [mulBy] at h
  | .add _ _, _, h => by simp [mulBy] at h
  | .inv _, _, h => by simp [mulBy] at h
  | .root _ _, _, h => by simp [mulBy] at h
  | .exp _, _, h => by simp [mulBy] at h
  | .log _, _, h => by simp [mulBy] at h
  | .atan _, _, h => by simp [mulBy] at h

lemma divBy_val (hok : ∀ r, ok r = true → UE.val x ρ r = v) :
    ∀ (e g : UE), divBy ok e = some g → UE.val x ρ e = v⁻¹ * UE.val x ρ g
  | .inv a, g, h => by
    simp only [divBy] at h
    split_ifs at h with h1
    · obtain rfl := Option.some.inj h
      simp [UE.val, hok a h1]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [UE.val, mulBy_val x ρ ok v hok a a' ha, mul_inv]
  | .mul a b, g, h => by
    simp only [divBy] at h
    rcases ha : divBy ok a with _ | ga
    · rw [ha] at h
      obtain ⟨gb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [UE.val, divBy_val hok b gb hb]
      ring
    · rw [ha] at h
      obtain rfl := Option.some.inj h
      simp only [UE.val, divBy_val hok a ga ha]
      ring
  | .neg a, g, h => by
    simp only [divBy] at h
    obtain ⟨ga, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, divBy_val hok a ga ha]
    ring
  | .add a b, g, h => by
    simp only [divBy] at h
    obtain ⟨ga, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨gb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, divBy_val hok a ga ha, divBy_val hok b gb hb]
    ring
  | .x, _, h => by simp [divBy] at h
  | .cst _, _, h => by simp [divBy] at h
  | .root _ _, _, h => by simp [divBy] at h
  | .exp _, _, h => by simp [divBy] at h
  | .log _, _, h => by simp [divBy] at h
  | .atan _, _, h => by simp [divBy] at h

end Factor

/-! ### `uDecideA1`: the factor `1/(1 + x²)` anywhere -/

/-- A polynomial expression equal to `1 + x²`. -/
def isOnePlusX2 (r : UE) : Bool := decide ((polyOf r).map CPoly.trim = some [1, 0, 1])

lemma isOnePlusX2_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (r : UE)
    (h : isOnePlusX2 r = true) : UE.val x ρ r = 1 + x * x := by
  simp only [isOnePlusX2, decide_eq_true_eq] at h
  obtain ⟨pr, hpr, htr⟩ := Option.map_eq_some_iff.mp h
  rw [polyOf_val x ρ r pr hpr]
  have : Biquad.P x pr = Biquad.P x (CPoly.trim pr) := by simp [Biquad.P]
  rw [this, htr]
  simp [Biquad.P, CPoly.toPoly]

/-- **`g(atan x)/(1 + x²)` with the factor `1/(1 + x²)` anywhere** (as any polynomial expression
equal to `1 + x²`), decided by `uDecideA0` on `(1 + x²)⁻¹ · g`. -/
def uDecideA1 (search : (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  (divBy isOnePlusX2 e).bind fun g ↦
    if e.nodes.all (fun n ↦ decide (n ∈ g.nodes)) && g.nodes.all (fun n ↦ decide (n ∈ e.nodes))
    then uDecideA0 search (.mul (.inv onePlusX2) g) else none

universe u

section Spec

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideA1` is correct**, for every search. -/
theorem uDecideA1_spec (search : (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : uDecideA1 search e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideA1 at h
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨heg, hge⟩ := hchk
  have hn : ∀ n, n ∈ (UE.mul (.inv onePlusX2) g).nodes ↔ n ∈ e.nodes := fun n ↦ by
    simp only [UE.nodes, onePlusX2, List.nil_append, List.append_nil]
    exact ⟨hge n, heg n⟩
  have hR' : Realizes x ρ (.mul (.inv onePlusX2) g) :=
    realizes_mono (fun n h1 ↦ (hn n).mp h1) hR
  have hG' : Gen Kc x ρ (.mul (.inv onePlusX2) g) := fun z ↦ by
    have := hG z
    have hs : (ρ '' {t | t ∈ e.nodes}) = (ρ '' {t | t ∈ (UE.mul (.inv onePlusX2) g).nodes}) := by
      ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq, hn]
    rw [hs] at this
    exact this
  have key := uDecideA0_spec search _ ans h hC hconst x ρ hx hR' hG'
  have hv : UE.val x ρ (.mul (.inv onePlusX2) g) = UE.val x ρ e := by
    rw [divBy_val x ρ isOnePlusX2 (1 + x * x) (fun r hr ↦ isOnePlusX2_val x ρ r hr) e g hg]
    simp [UE.val, onePlusX2]
  rw [hv] at key
  exact key

end Spec

/-! ### A trigonometric expression without sine and cosine -/

namespace TE

/-- The embedding of the unified expressions (`x ↦ x`). -/
def ofU : UE → TE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (ofU a) (ofU b)
  | .mul a b => .mul (ofU a) (ofU b)
  | .neg a => .neg (ofU a)
  | .inv a => .inv (ofU a)
  | .root n a => .root n (ofU a)
  | .exp a => .exp (ofU a)
  | .log a => .log (ofU a)
  | .atan a => .atan (ofU a)

/-- An expression without `sin`, `cos`, as a unified expression. -/
def toU : TE → Option UE
  | .x => some .x
  | .cst q => some (.cst q)
  | .add a b => (toU a).bind fun a' ↦ (toU b).map fun b' ↦ .add a' b'
  | .mul a b => (toU a).bind fun a' ↦ (toU b).map fun b' ↦ .mul a' b'
  | .neg a => (toU a).map .neg
  | .inv a => (toU a).map .inv
  | .sin => none
  | .cos => none
  | .root n a => (toU a).map (.root n)
  | .exp a => (toU a).map .exp
  | .log a => (toU a).map .log
  | .atan a => (toU a).map .atan

lemma ofU_toU : ∀ (m : TE) (m' : UE), toU m = some m' → ofU m' = m
  | .x, m', h => by obtain rfl := Option.some.inj h; rfl
  | .cst q, m', h => by obtain rfl := Option.some.inj h; rfl
  | .add a b, m', h => by
    simp only [toU] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ofU, ofU_toU a a' ha, ofU_toU b b' hb]
  | .mul a b, m', h => by
    simp only [toU] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ofU, ofU_toU a a' ha, ofU_toU b b' hb]
  | .neg a, m', h => by
    simp only [toU] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ofU, ofU_toU a a' ha]
  | .inv a, m', h => by
    simp only [toU] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ofU, ofU_toU a a' ha]
  | .sin, _, h => by simp [toU] at h
  | .cos, _, h => by simp [toU] at h
  | .root n a, m', h => by
    simp only [toU] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ofU, ofU_toU a a' ha]
  | .exp a, m', h => by
    simp only [toU] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ofU, ofU_toU a a' ha]
  | .log a, m', h => by
    simp only [toU] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ofU, ofU_toU a a' ha]
  | .atan a, m', h => by
    simp only [toU] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ofU, ofU_toU a a' ha]

lemma ofU_nodes : ∀ m : UE, (ofU m).nodes = m.nodes.map ofU
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by simp [ofU, TE.nodes, UE.nodes, ofU_nodes a, ofU_nodes b]
  | .mul a b => by simp [ofU, TE.nodes, UE.nodes, ofU_nodes a, ofU_nodes b]
  | .neg a => by simp [ofU, TE.nodes, UE.nodes, ofU_nodes a]
  | .inv a => by simp [ofU, TE.nodes, UE.nodes, ofU_nodes a]
  | .root n a => by simp [ofU, TE.nodes, UE.nodes, ofU_nodes a]
  | .exp a => by simp [ofU, TE.nodes, UE.nodes, ofU_nodes a]
  | .log a => by simp [ofU, TE.nodes, UE.nodes, ofU_nodes a]
  | .atan a => by simp [ofU, TE.nodes, UE.nodes, ofU_nodes a]

lemma ofU_val {E : Type*} [Field E] (x S C : E) (ρ : TE → E) :
    ∀ m : UE, UE.val x (fun n ↦ ρ (ofU n)) m = TE.val x S C ρ (ofU m)
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by simp only [UE.val, ofU, TE.val, ofU_val x S C ρ a, ofU_val x S C ρ b]
  | .mul a b => by simp only [UE.val, ofU, TE.val, ofU_val x S C ρ a, ofU_val x S C ρ b]
  | .neg a => by simp only [UE.val, ofU, TE.val, ofU_val x S C ρ a]
  | .inv a => by simp only [UE.val, ofU, TE.val, ofU_val x S C ρ a]
  | .root _ _ => rfl
  | .exp _ => rfl
  | .log _ => rfl
  | .atan _ => rfl

end TE

/-- **A trigonometric expression without `sin`, `cos`**, decided as a unified expression by
`D`. -/
def tNoTrig (D : UE → Option Bool) (e : TE) : Option Bool :=
  (TE.toU e).bind fun e' ↦ if rootsPos e' then D e' else none

section NoTrig

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the tangent generator `S/(1 + C)`
/-- **`tNoTrig` is correct** for a correct decision function `D`: in every differential field
generated over its constants by `x` (`x′ = 1`), `S`, `C` with `S′ = C`, `C′ = −S`,
`S² + C² = 1`, and the values of the nodes. -/
theorem tNoTrig_spec (D : UE → Option Bool)
    (hDs : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (e : TE) (ans : Bool) (h : tNoTrig D e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = C) (hCd : C′ = -S)
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) := by
  classical
  unfold tNoTrig at h
  obtain ⟨e', he', h'⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h' with hroots
  obtain rfl := TE.ofU_toU e e' he'
  obtain ⟨ρU, hρU⟩ : ∃ ρU : UE → E, ρU = fun n ↦ ρ (TE.ofU n) := ⟨_, rfl⟩
  have hval : ∀ m : UE, UE.val x ρU m = TE.val x S C ρ (TE.ofU m) := fun m ↦ by
    rw [hρU]; exact TE.ofU_val x S C ρ m
  have hmem : ∀ n ∈ e'.nodes, TE.ofU n ∈ (TE.ofU e').nodes := fun n hn ↦ by
    rw [TE.ofU_nodes]; exact List.mem_map_of_mem hn
  -- the realization
  have hRU : Realizes x ρU e' := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun q hn hq P hP ↦ ?_⟩
    · rw [hval a, hρU]
      exact hRr k (TE.ofU a) (hmem _ hn)
    · rw [hval a, hρU]
      exact hRe (TE.ofU a) (hmem _ hn)
    · rw [hval a, hρU]
      exact hRl (TE.ofU a) (hmem _ hn)
    · rw [hval a, hρU]
      exact hRa (TE.ofU a) (hmem _ hn)
    · rw [hρU]
      exact hRt q (hmem _ hn) hq P hP
  -- `1 + C ≠ 0`, `θ = S/(1 + C)`
  have hC1 : 1 + C ≠ 0 := by
    intro h0
    have hc : C = -1 := by linear_combination h0
    have hs0 : S = 0 := by
      have : S ^ 2 = 0 := by rw [hc] at hSC; linear_combination hSC
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    have : C = 0 := by rw [← hS, hs0, map_zero]
    rw [this] at hc
    norm_num at hc
  obtain ⟨θ, hθ⟩ : ∃ θ : E, θ = S / (1 + C) := ⟨_, rfl⟩
  have h1θ : 1 + θ * θ = 2 / (1 + C) := by
    rw [hθ]
    field_simp
    linear_combination hSC
  have h1θ0 : 1 + θ * θ ≠ 0 := by
    rw [h1θ]
    exact div_ne_zero two_ne_zero hC1
  have hSθ : 2 * θ * (1 + θ * θ)⁻¹ = S := by
    rw [h1θ, hθ]
    field_simp
  have hCθ : (1 + -(θ * θ)) * (1 + θ * θ)⁻¹ = C := by
    rw [h1θ, hθ]
    field_simp
    linear_combination -hSC
  have hθ' : θ′ = (1 + C)⁻¹ := by
    rw [hθ, Derivation.leibniz_div, hS, map_add, Derivation.map_one_eq_zero, zero_add, hCd]
    simp only [smul_eq_mul]
    field_simp
    linear_combination hSC
  have h2' : (2 : E)′ = 0 := by
    rw [show (2 : E) = 1 + 1 by norm_num, map_add, Derivation.map_one_eq_zero, add_zero]
  have hhalf : (x / 2)′ = 2⁻¹ := by
    rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, h2', hx]
    simp
  have htan : θ′ = (x / 2)′ * (1 + θ ^ 2) := by
    rw [hθ', hhalf, sq, h1θ]
    field_simp
  have h2M : ∀ M : IntermediateField Kc E, (2 : E) ∈ M := fun M ↦ by
    rw [show (2 : E) = algebraMap Kc E 2 from (map_ofNat (algebraMap Kc E) 2).symm]
    exact IntermediateField.algebraMap_mem _ 2
  have key := subG_spec e' ans (hDs e' ans h') hroots hC hconst x ρU hx hRU θ (x / 2)
    (div_mem (subset_adjoin Kc _ (Or.inl rfl)) (h2M _))
    (Or.inr <| Or.inr <| Or.inr <| Or.inl htan)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      have hθM : θ ∈ adjoin Kc (insert θ (insert x (ρU '' {s | s ∈ e'.nodes}))) :=
        subset_adjoin Kc _ (Or.inl rfl)
      have h1M : 1 + θ * θ ∈ adjoin Kc (insert θ (insert x (ρU '' {s | s ∈ e'.nodes}))) :=
        add_mem (one_mem _) (mul_mem hθM hθM)
      intro w hw
      rcases hw with hw | hw | hw | ⟨t, ht, rfl⟩
      · rw [hw]
        exact subset_adjoin Kc _ (Or.inr (Or.inl rfl))
      · rw [hw, ← hSθ]
        exact mul_mem (mul_mem (h2M _) hθM) (inv_mem h1M)
      · rw [hw, ← hCθ]
        exact mul_mem (add_mem (one_mem _) (neg_mem (mul_mem hθM hθM))) (inv_mem h1M)
      · have ht' : t ∈ (TE.ofU e').nodes := ht
        rw [TE.ofU_nodes] at ht'
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ht'
        have : ρ (TE.ofU n) = ρU n := by rw [hρU]
        rw [this]
        exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨n, hn, rfl⟩)))
  rw [hval] at key
  exact key

end NoTrig

/-! ### The arcsine reading -/

/-- `1 − L²`. -/
def omL (L : UE) : UE := .add (.cst 1) (.neg (.mul L L))

/-- The parser's `asin L`: `atan(L/√(1 − L²))`. -/
def asinN (L : UE) : UE := .atan (.mul L (.inv (.root 2 (omL L))))

/-- **The reading in `u = asin L`**, `L = q + p x`: `asin L ↦ u`, `√(1 − L²) ↦ cos u`,
`L ↦ sin u`, `x ↦ (sin u − q)/p`. -/
def sgS (L : UE) (p q : ℚ) : UE → TE
  | .x => if UE.x = L then .sin else .mul (.cst p⁻¹) (.add .sin (.cst (-q)))
  | .cst c => if UE.cst c = L then .sin else .cst c
  | .add a b => if UE.add a b = L then .sin else .add (sgS L p q a) (sgS L p q b)
  | .mul a b => if UE.mul a b = L then .sin else .mul (sgS L p q a) (sgS L p q b)
  | .neg a => if UE.neg a = L then .sin else .neg (sgS L p q a)
  | .inv a => if UE.inv a = L then .sin else .inv (sgS L p q a)
  | .root n a => if UE.root n a = .root 2 (omL L) then .cos else .root n (sgS L p q a)
  | .exp a => .exp (sgS L p q a)
  | .log a => .log (sgS L p q a)
  | .atan a => if UE.atan a = asinN L then .x else .atan (sgS L p q a)

/-- The reading back: `u ↦ asin L`, `sin u ↦ L`, `cos u ↦ √(1 − L²)`. -/
def tauS (L : UE) : TE → UE
  | .x => asinN L
  | .cst c => .cst c
  | .add a b => .add (tauS L a) (tauS L b)
  | .mul a b => .mul (tauS L a) (tauS L b)
  | .neg a => .neg (tauS L a)
  | .inv a => .inv (tauS L a)
  | .sin => L
  | .cos => .root 2 (omL L)
  | .root n a => .root n (tauS L a)
  | .exp a => .exp (tauS L a)
  | .log a => .log (tauS L a)
  | .atan a => .atan (tauS L a)

section Read

variable (L : UE) (p q : ℚ)

lemma sgS_nodes : ∀ (m : UE) (t : TE), t ∈ (sgS L p q m).nodes →
    ∃ n ∈ m.nodes, sgS L p q n = t
  | .x, t, h => by
    simp only [sgS] at h
    split_ifs at h <;> simp [TE.nodes] at h
  | .cst c, t, h => by
    simp only [sgS] at h
    split_ifs at h <;> simp [TE.nodes] at h
  | .add a b, t, h => by
    simp only [sgS] at h
    split_ifs at h
    · simp [TE.nodes] at h
    · simp only [TE.nodes, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨n, hn, e⟩ := sgS_nodes a t h
        exact ⟨n, by simp [UE.nodes, hn], e⟩
      · obtain ⟨n, hn, e⟩ := sgS_nodes b t h
        exact ⟨n, by simp [UE.nodes, hn], e⟩
  | .mul a b, t, h => by
    simp only [sgS] at h
    split_ifs at h
    · simp [TE.nodes] at h
    · simp only [TE.nodes, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨n, hn, e⟩ := sgS_nodes a t h
        exact ⟨n, by simp [UE.nodes, hn], e⟩
      · obtain ⟨n, hn, e⟩ := sgS_nodes b t h
        exact ⟨n, by simp [UE.nodes, hn], e⟩
  | .neg a, t, h => by
    simp only [sgS] at h
    split_ifs at h
    · simp [TE.nodes] at h
    · obtain ⟨n, hn, e⟩ := sgS_nodes a t h
      exact ⟨n, by simp [UE.nodes, hn], e⟩
  | .inv a, t, h => by
    simp only [sgS] at h
    split_ifs at h
    · simp [TE.nodes] at h
    · obtain ⟨n, hn, e⟩ := sgS_nodes a t h
      exact ⟨n, by simp [UE.nodes, hn], e⟩
  | .root k a, t, h => by
    simp only [sgS] at h
    split_ifs at h with h1
    · simp [TE.nodes] at h
    · simp only [TE.nodes, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · obtain ⟨n, hn, e⟩ := sgS_nodes a t h
        exact ⟨n, by simp [UE.nodes, hn], e⟩
      · exact ⟨.root k a, by simp [UE.nodes], by simp [sgS, h1]⟩
  | .exp a, t, h => by
    simp only [sgS, TE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · obtain ⟨n, hn, e⟩ := sgS_nodes a t h
      exact ⟨n, by simp [UE.nodes, hn], e⟩
    · exact ⟨.exp a, by simp [UE.nodes], by simp [sgS]⟩
  | .log a, t, h => by
    simp only [sgS, TE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · obtain ⟨n, hn, e⟩ := sgS_nodes a t h
      exact ⟨n, by simp [UE.nodes, hn], e⟩
    · exact ⟨.log a, by simp [UE.nodes], by simp [sgS]⟩
  | .atan a, t, h => by
    simp only [sgS] at h
    split_ifs at h with h1
    · simp [TE.nodes] at h
    · simp only [TE.nodes, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · obtain ⟨n, hn, e⟩ := sgS_nodes a t h
        exact ⟨n, by simp [UE.nodes, hn], e⟩
      · exact ⟨.atan a, by simp [UE.nodes], by simp [sgS, h1]⟩

lemma sgS_nodes_fwd (hL0 : L.nodes = []) : ∀ (m n : UE), n ∈ m.nodes →
    n = asinN L ∨ n = .root 2 (omL L) ∨ sgS L p q n ∈ (sgS L p q m).nodes
  | .x, n, h => by simp [UE.nodes] at h
  | .cst c, n, h => by simp [UE.nodes] at h
  | .add a b, n, h => by
    by_cases h1 : UE.add a b = L
    · rw [h1, hL0] at h; cases h
    · simp only [sgS, if_neg h1, TE.nodes, List.mem_append]
      simp only [UE.nodes, List.mem_append] at h
      rcases h with h | h
      · rcases sgS_nodes_fwd hL0 a n h with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
      · rcases sgS_nodes_fwd hL0 b n h with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inr h2))
  | .mul a b, n, h => by
    by_cases h1 : UE.mul a b = L
    · rw [h1, hL0] at h; cases h
    · simp only [sgS, if_neg h1, TE.nodes, List.mem_append]
      simp only [UE.nodes, List.mem_append] at h
      rcases h with h | h
      · rcases sgS_nodes_fwd hL0 a n h with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
      · rcases sgS_nodes_fwd hL0 b n h with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inr h2))
  | .neg a, n, h => by
    by_cases h1 : UE.neg a = L
    · rw [h1, hL0] at h; cases h
    · simp only [sgS, if_neg h1, TE.nodes]
      exact sgS_nodes_fwd hL0 a n h
  | .inv a, n, h => by
    by_cases h1 : UE.inv a = L
    · rw [h1, hL0] at h; cases h
    · simp only [sgS, if_neg h1, TE.nodes]
      exact sgS_nodes_fwd hL0 a n h
  | .root k a, n, h => by
    by_cases h1 : UE.root k a = .root 2 (omL L)
    · rw [h1] at h
      simp [UE.nodes, omL, hL0] at h
      exact Or.inr (Or.inl h)
    · simp only [sgS, if_neg h1, TE.nodes, List.mem_append, List.mem_singleton]
      simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · rcases sgS_nodes_fwd hL0 a n h with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (by simp [sgS, h1])))
  | .exp a, n, h => by
    simp only [sgS, TE.nodes, List.mem_append, List.mem_singleton]
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases sgS_nodes_fwd hL0 a n h with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (by simp [sgS])))
  | .log a, n, h => by
    simp only [sgS, TE.nodes, List.mem_append, List.mem_singleton]
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases sgS_nodes_fwd hL0 a n h with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (by simp [sgS])))
  | .atan a, n, h => by
    by_cases h1 : UE.atan a = asinN L
    · rw [h1] at h
      simp [UE.nodes, asinN, omL, hL0] at h
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · simp only [sgS, if_neg h1, TE.nodes, List.mem_append, List.mem_singleton]
      simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · rcases sgS_nodes_fwd hL0 a n h with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (by simp [sgS, h1])))

lemma sgS_root {n : UE} {k : ℕ} {a' : TE} (h : sgS L p q n = .root k a') :
    ∃ a, n = .root k a ∧ sgS L p q a = a' := by
  cases n with
  | root k0 a0 =>
    simp only [sgS] at h
    split_ifs at h
    injection h with h1 h2
    exact ⟨a0, by rw [h1], h2⟩
  | x => simp only [sgS] at h; split_ifs at h
  | cst c => simp only [sgS] at h; split_ifs at h
  | add a b => simp only [sgS] at h; split_ifs at h
  | mul a b => simp only [sgS] at h; split_ifs at h
  | neg a => simp only [sgS] at h; split_ifs at h
  | inv a => simp only [sgS] at h; split_ifs at h
  | exp a => simp [sgS] at h
  | log a => simp [sgS] at h
  | atan a => simp only [sgS] at h; split_ifs at h

lemma sgS_exp {n : UE} {a' : TE} (h : sgS L p q n = .exp a') :
    ∃ a, n = .exp a ∧ sgS L p q a = a' := by
  cases n with
  | exp a0 =>
    simp only [sgS] at h
    injection h with h2
    exact ⟨a0, rfl, h2⟩
  | x => simp only [sgS] at h; split_ifs at h
  | cst c => simp only [sgS] at h; split_ifs at h
  | add a b => simp only [sgS] at h; split_ifs at h
  | mul a b => simp only [sgS] at h; split_ifs at h
  | neg a => simp only [sgS] at h; split_ifs at h
  | inv a => simp only [sgS] at h; split_ifs at h
  | root k a => simp only [sgS] at h; split_ifs at h
  | log a => simp [sgS] at h
  | atan a => simp only [sgS] at h; split_ifs at h

lemma sgS_log {n : UE} {a' : TE} (h : sgS L p q n = .log a') :
    ∃ a, n = .log a ∧ sgS L p q a = a' := by
  cases n with
  | log a0 =>
    simp only [sgS] at h
    injection h with h2
    exact ⟨a0, rfl, h2⟩
  | x => simp only [sgS] at h; split_ifs at h
  | cst c => simp only [sgS] at h; split_ifs at h
  | add a b => simp only [sgS] at h; split_ifs at h
  | mul a b => simp only [sgS] at h; split_ifs at h
  | neg a => simp only [sgS] at h; split_ifs at h
  | inv a => simp only [sgS] at h; split_ifs at h
  | root k a => simp only [sgS] at h; split_ifs at h
  | exp a => simp [sgS] at h
  | atan a => simp only [sgS] at h; split_ifs at h

lemma sgS_atan {n : UE} {a' : TE} (h : sgS L p q n = .atan a') :
    ∃ a, n = .atan a ∧ sgS L p q a = a' := by
  cases n with
  | atan a0 =>
    simp only [sgS] at h
    split_ifs at h
    injection h with h2
    exact ⟨a0, rfl, h2⟩
  | x => simp only [sgS] at h; split_ifs at h
  | cst c => simp only [sgS] at h; split_ifs at h
  | add a b => simp only [sgS] at h; split_ifs at h
  | mul a b => simp only [sgS] at h; split_ifs at h
  | neg a => simp only [sgS] at h; split_ifs at h
  | inv a => simp only [sgS] at h; split_ifs at h
  | root k a => simp only [sgS] at h; split_ifs at h
  | exp a => simp [sgS] at h
  | log a => simp [sgS] at h

lemma sgS_cst {n : UE} {c : ℚ} (h : sgS L p q n = .cst c) : n = .cst c := by
  cases n with
  | cst c0 =>
    simp only [sgS] at h
    split_ifs at h
    injection h with h2
    rw [h2]
  | x => simp only [sgS] at h; split_ifs at h
  | add a b => simp only [sgS] at h; split_ifs at h
  | mul a b => simp only [sgS] at h; split_ifs at h
  | neg a => simp only [sgS] at h; split_ifs at h
  | inv a => simp only [sgS] at h; split_ifs at h
  | root k a => simp only [sgS] at h; split_ifs at h
  | exp a => simp [sgS] at h
  | log a => simp [sgS] at h
  | atan a => simp only [sgS] at h; split_ifs at h

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma sgS_val (u S C : E) (hL : UE.val x ρ L = S) (hxS : x = (p : E)⁻¹ * (S + -(q : E)))
    (hu : ρ (asinN L) = u) (hCv : ρ (.root 2 (omL L)) = C) :
    ∀ m : UE, (∀ n ∈ m.nodes, tauS L (sgS L p q n) = n) →
      TE.val u S C (fun t ↦ ρ (tauS L t)) (sgS L p q m) = UE.val x ρ m
  | .x, _ => by
    simp only [sgS]
    split_ifs with h1
    · simp only [TE.val]; rw [← hL, ← h1]
    · simp only [TE.val, UE.val]; rw [hxS]; push_cast; ring
  | .cst c, _ => by
    simp only [sgS]
    split_ifs with h1
    · simp only [TE.val]; rw [← hL, ← h1]
    · rfl
  | .add a b, hn => by
    simp only [sgS]
    split_ifs with h1
    · simp only [TE.val]; rw [← hL, ← h1]
    · simp only [TE.val, UE.val,
        sgS_val u S C hL hxS hu hCv a fun n h1 ↦ hn n (by simp [UE.nodes, h1]),
        sgS_val u S C hL hxS hu hCv b fun n h1 ↦ hn n (by simp [UE.nodes, h1])]
  | .mul a b, hn => by
    simp only [sgS]
    split_ifs with h1
    · simp only [TE.val]; rw [← hL, ← h1]
    · simp only [TE.val, UE.val,
        sgS_val u S C hL hxS hu hCv a fun n h1 ↦ hn n (by simp [UE.nodes, h1]),
        sgS_val u S C hL hxS hu hCv b fun n h1 ↦ hn n (by simp [UE.nodes, h1])]
  | .neg a, hn => by
    simp only [sgS]
    split_ifs with h1
    · simp only [TE.val]; rw [← hL, ← h1]
    · simp only [TE.val, UE.val, sgS_val u S C hL hxS hu hCv a fun n h1 ↦ hn n (by simp [UE.nodes, h1])]
  | .inv a, hn => by
    simp only [sgS]
    split_ifs with h1
    · simp only [TE.val]; rw [← hL, ← h1]
    · simp only [TE.val, UE.val, sgS_val u S C hL hxS hu hCv a fun n h1 ↦ hn n (by simp [UE.nodes, h1])]
  | .root k a, hn => by
    have h0 := hn (.root k a) (by simp [UE.nodes])
    simp only [sgS] at h0 ⊢
    split_ifs with h1
    · simp only [TE.val, UE.val]; rw [h1, hCv]
    · rw [if_neg h1] at h0
      show ρ (tauS L (.root k (sgS L p q a))) = ρ (.root k a)
      rw [h0]
  | .exp a, hn => by
    have h0 := hn (.exp a) (by simp [UE.nodes])
    simp only [sgS] at h0 ⊢
    show ρ (tauS L (.exp (sgS L p q a))) = ρ (.exp a)
    rw [h0]
  | .log a, hn => by
    have h0 := hn (.log a) (by simp [UE.nodes])
    simp only [sgS] at h0 ⊢
    show ρ (tauS L (.log (sgS L p q a))) = ρ (.log a)
    rw [h0]
  | .atan a, hn => by
    have h0 := hn (.atan a) (by simp [UE.nodes])
    simp only [sgS] at h0 ⊢
    split_ifs with h1
    · simp only [TE.val, UE.val]; rw [h1, hu]
    · rw [if_neg h1] at h0
      show ρ (tauS L (.atan (sgS L p q a))) = ρ (.atan a)
      rw [h0]

end Read

lemma polyOf_nodes_nil : ∀ (a : UE) (p : CPoly ℚ), polyOf a = some p → a.nodes = []
  | .x, _, _ => rfl
  | .cst _, _, _ => rfl
  | .add a b, p, h => by
    simp only [polyOf] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, _⟩ := Option.bind_eq_some_iff.mp h
    simp [UE.nodes, polyOf_nodes_nil a p₁ h₁, polyOf_nodes_nil b p₂ h₂]
  | .mul a b, p, h => by
    simp only [polyOf] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, _⟩ := Option.bind_eq_some_iff.mp h
    simp [UE.nodes, polyOf_nodes_nil a p₁ h₁, polyOf_nodes_nil b p₂ h₂]
  | .neg a, p, h => by
    simp only [polyOf] at h
    obtain ⟨p₁, h₁, _⟩ := Option.bind_eq_some_iff.mp h
    simp [UE.nodes, polyOf_nodes_nil a p₁ h₁]
  | .inv _, _, h => by simp [polyOf] at h
  | .root _ _, _, h => by simp [polyOf] at h
  | .exp _, _, h => by simp [polyOf] at h
  | .log _, _, h => by simp [polyOf] at h
  | .atan _, _, h => by simp [polyOf] at h

/-- The arcsine nodes `asin L` of `e` with `L = q + p x`, `p ≠ 0`: `(L, q, p)`. -/
def findAsin (e : UE) : List (UE × ℚ × ℚ) :=
  e.nodes.eraseDups.filterMap fun n ↦
    match n with
    | .atan (.mul L (.inv (.root 2 R))) =>
      if R = omL L then
        match (polyOf L).map CPoly.trim with
        | some [q, p] => if p ≠ 0 then some (L, q, p) else none
        | _ => none
      else none
    | _ => none

/-- The expression `g` (the integrand divided by `1/√(1 − L²)` when that factor is found) and the
expression in `u` to decide, `(dx/du) ×` the integrand read in `u`. -/
def aRead (L : UE) (p q : ℚ) (e : UE) : UE × TE :=
  match divBy (fun r ↦ decide (r = .root 2 (omL L))) e with
  | some g => (g, .mul (.cst p⁻¹) (sgS L p q g))
  | none => (e, .mul (.mul (.cst p⁻¹) .cos) (sgS L p q e))

/-- The checks of the reading. -/
def aOK (L : UE) (p q : ℚ) (e g : UE) : Bool :=
  decide ((polyOf L).map CPoly.trim = some [q, p]) && decide (p ≠ 0) &&
    decide (asinN L ∈ e.nodes) && decide (UE.root 2 (omL L) ∈ e.nodes) &&
    g.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    e.nodes.all (fun n ↦ decide (n ∈ g.nodes) || decide (n = asinN L) ||
      decide (n = UE.root 2 (omL L))) &&
    g.nodes.all (fun n ↦ decide (tauS L (sgS L p q n) = n))

/-- **The decision of `e` in `u = asin L`** by a decision function `DT` of trigonometric
expressions. -/
def aDecideG (DT : TE → Option Bool) (e : UE) : Option Bool :=
  (findAsin e).findSome? fun (Lqp : UE × ℚ × ℚ) ↦
    let r := aRead Lqp.1 Lqp.2.2 Lqp.2.1 e
    if aOK Lqp.1 Lqp.2.2 Lqp.2.1 e r.1 then DT r.2 else none

section AsinSpec

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the reading, the rescaled derivation, the sine and the cosine of `u`
/-- **The reading in `u = asin L`, with a factor `w` (no nodes) in front.** -/
theorem aCore_spec (DT : TE → Option Bool)
    (hDT : ∀ (t : TE) (ans : Bool), DT t = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x S C : F') (ρ : TE → F'), x′ = 1 → S′ = C → C′ = -S → S ^ 2 + C ^ 2 = 1 →
      TE.Realizes x S C ρ t → TE.Gen K' x S C ρ t →
      (ans = true ↔ HasElementaryIntegral (TE.val x S C ρ t)))
    (L : UE) (p q : ℚ) (e g : UE) (w : TE) (ans : Bool)
    (hpl : (polyOf L).map CPoly.trim = some [q, p]) (hp : p ≠ 0)
    (hasin : asinN L ∈ e.nodes) (hroot : UE.root 2 (omL L) ∈ e.nodes)
    (hge : ∀ n ∈ g.nodes, n ∈ e.nodes)
    (heg : ∀ n ∈ e.nodes, (n ∈ g.nodes ∨ n = asinN L) ∨ n = UE.root 2 (omL L))
    (htau : ∀ n ∈ g.nodes, tauS L (sgS L p q n) = n)
    (hw : w.nodes = [])
    (h : DT (.mul w (sgS L p q g)) = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (hwv : ρ (.root 2 (omL L)) ≠ 0 → ∀ (u S : E) (ρT : TE → E),
      TE.val u S (ρ (.root 2 (omL L))) ρT w * UE.val x ρ g =
        ρ (.root 2 (omL L)) / (p : E) * UE.val x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  obtain ⟨pl, hpl1, hpl2⟩ := Option.map_eq_some_iff.mp hpl
  have hL0 : L.nodes = [] := polyOf_nodes_nil L pl hpl1
  have hQ : ∀ (r : ℚ) (M : IntermediateField Kc E), (r : E) ∈ M := fun r M ↦ by
    rw [← map_ratCast (algebraMap Kc E) r]
    exact IntermediateField.algebraMap_mem _ _
  have hQ' : ∀ r : ℚ, (r : E)′ = 0 := fun r ↦ by
    rw [← map_ratCast (algebraMap Kc E) r, deriv_algebraMap, hC, map_zero]
  have hpE : (p : E) ≠ 0 := Rat.cast_ne_zero.mpr hp
  obtain ⟨S, hSdef⟩ : ∃ S : E, S = UE.val x ρ L := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : E, C = ρ (.root 2 (omL L)) := ⟨_, rfl⟩
  obtain ⟨u0, hudef⟩ : ∃ u0 : E, u0 = ρ (asinN L) := ⟨_, rfl⟩
  rw [← hCdef] at hwv
  have hSx : S = q + p * x := by
    rw [hSdef, polyOf_val x ρ L pl hpl1]
    have : Biquad.P x pl = Biquad.P x (CPoly.trim pl) := by simp [Biquad.P]
    rw [this, hpl2]
    simp [Biquad.P, CPoly.toPoly]
  have hxS : x = (p : E)⁻¹ * (S + -(q : E)) := by
    rw [hSx]
    field_simp
    ring
  have hS' : S′ = p := by
    rw [hSx, map_add, hQ' q, zero_add, Derivation.leibniz, hQ' p, hx]
    simp
  have hCsq : C ^ 2 = 1 + -(S * S) := by
    have := hR.1 2 (omL L) hroot
    rw [← hCdef] at this
    rw [this, hSdef]
    simp [omL, UE.val]
  have hCne : C ≠ 0 := by
    intro h0
    have h1 : S * S = 1 := by rw [h0] at hCsq; linear_combination hCsq
    have h2 : (S * S)′ = 0 := by rw [h1, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, hS'] at h2
    simp only [smul_eq_mul] at h2
    have h3 : S = 0 := by
      have : (2 * (p : E)) * S = 0 := by linear_combination h2
      rcases mul_eq_zero.mp this with h4 | h4
      · exact absurd h4 (mul_ne_zero two_ne_zero hpE)
      · exact h4
    rw [h3] at h1
    norm_num at h1
  have hC' : C′ = -(S * p) / C := by
    have h2 := congrArg (fun z ↦ z′) hCsq
    simp only [pow_two, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, map_neg,
      hS', smul_eq_mul] at h2
    field_simp
    linear_combination h2 / 2
  have hatan : u0′ = (S * C⁻¹)′ / (1 + (S * C⁻¹) ^ 2) := by
    have := (hR.2.2.2.1 (.mul L (.inv (.root 2 (omL L)))) hasin).1
    rw [hudef]
    rw [hSdef, hCdef]
    exact this
  have h1w : 1 + (S * C⁻¹) ^ 2 = (C ^ 2)⁻¹ := by
    field_simp
    linear_combination hCsq
  have hw' : (S * C⁻¹)′ = p / C ^ 3 := by
    rw [Derivation.leibniz, Derivation.leibniz_inv, hS', hC']
    simp only [smul_eq_mul]
    field_simp
    linear_combination hCsq
  have hu' : u0′ = p / C := by
    rw [hatan, hw', h1w]
    field_simp
  have hSC : S ^ 2 + C ^ 2 = 1 := by linear_combination hCsq
  -- the rescaled derivation `D = (C/p) d/dx`
  obtain ⟨c, hc⟩ : ∃ c : E, c = C / p := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; exact div_ne_zero hCne hpE
  have hd : ∀ z : E, (rescale dE c).deriv z = c * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c) (fun k ↦ by
      change c * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
      rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
        hC k, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE c).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ by
      rw [hd] at hz
      exact hconst z ((mul_eq_zero.mp hz).resolve_left hc0)
  have hDu : (rescale dE c).deriv u0 = 1 := by
    rw [hd, hu', hc]
    field_simp
  have hDS : (rescale dE c).deriv S = C := by
    rw [hd, hS', hc]
    field_simp
  have hDC : (rescale dE c).deriv C = -S := by
    rw [hd, hC', hc]
    field_simp
  -- the values of the nodes of the reading
  obtain ⟨ρT, hρT⟩ : ∃ ρT : TE → E, ρT = fun t ↦ ρ (tauS L t) := ⟨_, rfl⟩
  have hRg : Realizes x ρ g := realizes_mono hge hR
  have hvsub : ∀ a : UE, (∀ s ∈ a.nodes, s ∈ g.nodes) →
      TE.val u0 S C ρT (sgS L p q a) = UE.val x ρ a := fun a ha ↦ by
    rw [hρT]
    exact sgS_val L p q x ρ u0 S C hSdef.symm hxS hudef.symm hCdef.symm a
      fun n hn ↦ htau n (ha n hn)
  have hnode : ∀ n ∈ g.nodes, ρT (sgS L p q n) = ρ n := fun n hn ↦ by
    rw [hρT]
    show ρ (tauS L (sgS L p q n)) = ρ n
    rw [htau n hn]
  have harg : ∀ (f : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (f a).nodes) → f a ∈ g.nodes →
      ∀ s ∈ a.nodes, s ∈ g.nodes := fun f a hf hn s hs ↦ nodes_sub g _ hn s (hf s hs)
  have htn : ∀ t ∈ (TE.mul w (sgS L p q g)).nodes, ∃ n ∈ g.nodes, sgS L p q n = t := by
    intro t ht
    simp only [TE.nodes, hw, List.nil_append] at ht
    exact sgS_nodes L p q g t ht
  -- the realization for `D`
  have hRT : @TE.Realizes E _ _ (rescale dE c) u0 S C ρT (.mul w (sgS L p q g)) := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hRg
    refine ⟨fun k a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun q' hn hq P hP ↦ ?_⟩
    · obtain ⟨n, hng, hsn⟩ := htn _ hn
      obtain ⟨a, rfl, rfl⟩ := sgS_root L p q hsn
      rw [← hsn, hnode _ hng, hvsub a (harg (UE.root k) a
        (fun s hs ↦ List.mem_append_left _ hs) hng)]
      exact hRr k a hng
    · obtain ⟨n, hng, hsn⟩ := htn _ hn
      obtain ⟨a, rfl, rfl⟩ := sgS_exp L p q hsn
      have hv := hvsub a (harg UE.exp a (fun s hs ↦ List.mem_append_left _ hs) hng)
      rw [← hsn, hnode _ hng, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRe a hng
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hng, hsn⟩ := htn _ hn
      obtain ⟨a, rfl, rfl⟩ := sgS_log L p q hsn
      have hv := hvsub a (harg UE.log a (fun s hs ↦ List.mem_append_left _ hs) hng)
      rw [hv, hd, hd]
      rw [← hsn, hnode _ hng]
      obtain ⟨h1, h2⟩ := hRl a hng
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hng, hsn⟩ := htn _ hn
      obtain ⟨a, rfl, rfl⟩ := sgS_atan L p q hsn
      have hv := hvsub a (harg UE.atan a (fun s hs ↦ List.mem_append_left _ hs) hng)
      rw [hv, hd, hd]
      rw [← hsn, hnode _ hng]
      obtain ⟨h1, h2⟩ := hRa a hng
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hng, hsn⟩ := htn _ hn
      obtain ⟨a, rfl, ha⟩ := sgS_log L p q hsn
      obtain rfl := sgS_cst L p q ha
      rw [← hsn, hnode _ hng]
      exact hRt q' hng hq P hP
  -- the field
  have hGT : TE.Gen Kc u0 S C ρT (.mul w (sgS L p q g)) := fun z ↦ by
    refine (adjoin_le_iff.mpr ?_) (hG z)
    have hSM : S ∈ adjoin Kc (insert u0 (insert S (insert C
        (ρT '' {t | t ∈ (TE.mul w (sgS L p q g)).nodes})))) :=
      subset_adjoin Kc _ (Or.inr (Or.inl rfl))
    intro v hv
    rcases hv with hv | ⟨n, hn, rfl⟩
    · rw [hv, hxS]
      exact mul_mem (inv_mem (hQ p _)) (add_mem hSM (neg_mem (hQ q _)))
    · rcases heg n hn with (hn' | hn') | hn'
      · rcases sgS_nodes_fwd L p q hL0 g n hn' with h1 | h1 | h1
        · rw [h1, ← hudef]
          exact subset_adjoin Kc _ (Or.inl rfl)
        · rw [h1, ← hCdef]
          exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inl rfl)))
        · rw [← hnode n hn']
          refine subset_adjoin Kc _ (Or.inr (Or.inr (Or.inr ⟨_, ?_, rfl⟩)))
          show sgS L p q n ∈ (TE.mul w (sgS L p q g)).nodes
          simp only [TE.nodes, hw, List.nil_append]
          exact h1
      · rw [hn', ← hudef]
        exact subset_adjoin Kc _ (Or.inl rfl)
      · rw [hn', ← hCdef]
        exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inl rfl)))
  have key := @hDT _ ans h Kc E _ _ _ _ (rescale dE c) hDA _ _ hC hconst' u0 S C ρT hDu hDS hDC
    hSC hRT hGT
  have hval : TE.val u0 S C ρT (.mul w (sgS L p q g)) = c * UE.val x ρ e := by
    show TE.val u0 S C ρT w * TE.val u0 S C ρT (sgS L p q g) = _
    rw [hvsub g (fun _ hs ↦ hs), hwv hCne u0 S ρT, hc]
  rw [hval] at key
  exact key.trans (hasElementaryIntegral_rescale_iff dE c _ hc0)

/-- **One reading in `u = asin L` is correct** (`aCore_spec` with the factor `1/√(1 − L²)`
cancelled, or with the factor `dx/du = √(1 − L²)/p`). -/
theorem aRead_spec (DT : TE → Option Bool)
    (hDT : ∀ (t : TE) (ans : Bool), DT t = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x S C : F') (ρ : TE → F'), x′ = 1 → S′ = C → C′ = -S → S ^ 2 + C ^ 2 = 1 →
      TE.Realizes x S C ρ t → TE.Gen K' x S C ρ t →
      (ans = true ↔ HasElementaryIntegral (TE.val x S C ρ t)))
    (L : UE) (p q : ℚ) (e : UE) (ans : Bool) (hok : aOK L p q e (aRead L p q e).1 = true)
    (h : DT (aRead L p q e).2 = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  simp only [aOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    at hok
  obtain ⟨⟨⟨⟨⟨⟨hpl, hp⟩, hasin⟩, hroot⟩, hge⟩, heg⟩, htau⟩ := hok
  unfold aRead at hge heg htau h
  rcases hdb : divBy (fun r ↦ decide (r = .root 2 (omL L))) e with _ | g
  · rw [hdb] at hge heg htau h
    exact aCore_spec DT hDT L p q e e _ ans hpl hp hasin hroot hge heg htau rfl h hC hconst x ρ hx
      hR hG fun hC0 u S ρT ↦ by
        simp only [TE.val]
        push_cast
        ring
  · rw [hdb] at hge heg htau h
    exact aCore_spec DT hDT L p q e g _ ans hpl hp hasin hroot hge heg htau rfl h hC hconst x ρ hx
      hR hG fun hC0 u S ρT ↦ by
        rw [divBy_val x ρ _ (ρ (.root 2 (omL L))) (fun r hr ↦ by
          simp only [decide_eq_true_eq] at hr
          rw [hr]; rfl) e g hdb]
        simp only [TE.val]
        push_cast
        field_simp

/-- **`aDecideG` is correct** for a correct decision function `DT` of trigonometric
expressions (in the shape of `hDecideG_spec`). -/
theorem aDecideG_spec (DT : TE → Option Bool)
    (hDT : ∀ (t : TE) (ans : Bool), DT t = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x S C : F') (ρ : TE → F'), x′ = 1 → S′ = C → C′ = -S → S ^ 2 + C ^ 2 = 1 →
      TE.Realizes x S C ρ t → TE.Gen K' x S C ρ t →
      (ans = true ↔ HasElementaryIntegral (TE.val x S C ρ t)))
    (e : UE) (ans : Bool) (h : aDecideG DT e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold aDecideG at h
  obtain ⟨Lqp, -, h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  split_ifs at h with hok
  exact aRead_spec DT hDT Lqp.1 Lqp.2.2 Lqp.2.1 e ans hok h hC hconst x ρ hx hR hG

end AsinSpec

/-! ### The decision of the tool -/

/-- The decision of trigonometric expressions used after the reading in `u = asin L`: without
`sin u`, `cos u` as a unified expression (`tNoTrig` with `uDecideX`), else `hDecideX`. -/
def aTrig (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (t : TE) : Option Bool :=
  (tNoTrig (uDecideX search cert) t).orElse fun _ ↦ hDecideX search cert t

/-- **The decision in `u = asin L`** for the tool. -/
def aDecideX (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  aDecideG (aTrig search cert) e

section Tool

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`aTrig` is correct** (`tNoTrig_spec`, `hDecideX_spec`). -/
theorem aTrig_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (t : TE)
    (ans : Bool) (h : aTrig search cert t = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = C) (hCd : C′ = -S)
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ t) (hG : TE.Gen Kc x S C ρ t) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ t) := by
  unfold aTrig at h
  rcases h1 : tNoTrig (uDecideX search cert) t with _ | b
  · rw [h1] at h
    exact hDecideX_spec search cert t ans h hC hconst x S C ρ hx hS hCd hSC hR hG
  · rw [h1] at h
    obtain rfl := Option.some.inj h
    exact tNoTrig_spec (uDecideX search cert)
      (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
        uDecideX_spec search cert e₀ ans h hC' hc' x' ρ' hx' hR' hG') t b h1 hC hconst x S C ρ hx
      hS hCd hSC hR hG

/-- **`aDecideX` is correct**, for every search and every certificate function: in every
differential field generated over its constants by `x` (`x′ = 1`) and the values of the nodes
of `e`. -/
theorem aDecideX_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : aDecideX search cert e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  aDecideG_spec (aTrig search cert)
    (fun t ans h _ _ _ _ _ _ _ _ _ _ hC' hc' x' S' C' ρ' hx' hS' hC'' hSC' hR' hG' ↦
      aTrig_spec search cert t ans h hC' hc' x' S' C' ρ' hx' hS' hC'' hSC' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Tool

/-! ### Another square root of the same radicand: both signs -/

/-- `e` with the node `r` replaced by `s · y`. -/
def sgnRepl (r y : UE) (s : ℚ) (e : UE) : UE := UE.repl r (.mul (.cst s) y) e

/-- `r = √a`, `y = √b` with `a`, `b` polynomial expressions of the same polynomial. -/
def sameSq (r y : UE) : Bool :=
  match r, y with
  | .root 2 a, .root 2 b =>
    match polyOf a, polyOf b with
    | some pa, some pb => decide (CPoly.trim pa = CPoly.trim pb)
    | _, _ => false
  | _, _ => false

/-- **The decision with `r = ± y`** (two square roots of one polynomial written differently):
the decisions of `D` for the two signs, when they agree. -/
def rootSgnG (D : UE → Option Bool) (r y e : UE) : Option Bool :=
  if sameSq r y && decide (r ∈ e.nodes) && decide (y ∈ e.nodes) &&
      replOK r (.mul (.cst 1) y) (sgnRepl r y 1 e) e &&
      replOK r (.mul (.cst (-1)) y) (sgnRepl r y (-1) e) e then
    (D (sgnRepl r y 1 e)).bind fun b₁ ↦ (D (sgnRepl r y (-1) e)).bind fun b₂ ↦
      if b₁ = b₂ then some b₁ else none
  else none

section Sgn

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma sameSq_val {r y : UE} (h : sameSq r y = true) (x : E) (ρ : UE → E) :
    ∃ a b, r = .root 2 a ∧ y = .root 2 b ∧ UE.val x ρ a = UE.val x ρ b := by
  unfold sameSq at h
  split at h
  · rename_i a b
    split at h
    · rename_i pa pb hpa hpb
      simp only [decide_eq_true_eq] at h
      refine ⟨a, b, rfl, rfl, ?_⟩
      rw [polyOf_val x ρ a pa hpa, polyOf_val x ρ b pb hpb]
      have h1 : Biquad.P x pa = Biquad.P x (CPoly.trim pa) := by simp [Biquad.P]
      have h2 : Biquad.P x pb = Biquad.P x (CPoly.trim pb) := by simp [Biquad.P]
      rw [h1, h2, h]
    · cases h
  · cases h

/-- **`rootSgnG` is correct** for a correct decision function `D`, in every realization
(whatever the sign of `r/y` in it). -/
theorem rootSgnG_spec (D : UE → Option Bool)
    (hDs : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (r y e : UE) (ans : Bool) (h : rootSgnG D r y e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold rootSgnG at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hsq, hr⟩, hy⟩, hok₁⟩, hok₂⟩ := hok
  obtain ⟨b₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hb
  subst hb
  obtain rfl := Option.some.inj h
  obtain ⟨a, b, rfl, rfl, hab⟩ := sameSq_val hsq x ρ
  have hsq2 : ρ (.root 2 a) ^ 2 = ρ (.root 2 b) ^ 2 := by
    rw [hR.1 2 a hr, hR.1 2 b hy, hab]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hpos | hneg
  · obtain ⟨hR', hG', hval⟩ := repl_core _ _ _ e hok₁ x ρ hR hG (by
      simp [UE.val, hpos])
    have key := hDs _ _ h₁ Kc E hC hconst x _ hx hR' hG'
    rw [hval] at key
    exact key
  · obtain ⟨hR', hG', hval⟩ := repl_core _ _ _ e hok₂ x ρ hR hG (by
      simp [UE.val, hneg])
    have key := hDs _ _ h₂ Kc E hC hconst x _ hx hR' hG'
    rw [hval] at key
    exact key

/-- The decision of the tool in `u = asin L` with another square root of `1 − L²` in the
integrand (`3 exp(asin(3x))/√(1 − 9x²)`): `aDecideX` for the two signs. -/
def aDecideSg (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (findAsin e).findSome? fun (Lqp : UE × ℚ × ℚ) ↦
    e.nodes.eraseDups.findSome? fun r ↦
      if r ≠ .root 2 (omL Lqp.1) && sameSq r (.root 2 (omL Lqp.1)) then
        rootSgnG (aDecideX search cert) r (.root 2 (omL Lqp.1)) e
      else none

/-- **`aDecideSg` is correct**, for every search and every certificate function. -/
theorem aDecideSg_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : aDecideSg search cert e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold aDecideSg at h
  obtain ⟨Lqp, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨r, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with hc
  exact rootSgnG_spec (aDecideX search cert)
    (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      aDecideX_spec search cert e₀ ans h hC' hc' x' ρ' hx' hR' hG') _ _ e ans h hC hconst x ρ hx
    hR hG

end Sgn

/-! ### `u = atan L`, `L = q + p x` -/

/-- `atan L ↦ u` (the variable); a bare `x` is kept and excluded by the check. -/
def sigAL (L : UE) : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (sigAL L a) (sigAL L b)
  | .mul a b => .mul (sigAL L a) (sigAL L b)
  | .neg a => .neg (sigAL L a)
  | .inv a => .inv (sigAL L a)
  | .root n a => .root n (sigAL L a)
  | .exp a => .exp (sigAL L a)
  | .log a => .log (sigAL L a)
  | .atan a => if a = L then .x else .atan (sigAL L a)

/-- The reading back: `u ↦ atan L`. -/
def tauAL (L : UE) : UE → UE
  | .x => .atan L
  | .cst q => .cst q
  | .add a b => .add (tauAL L a) (tauAL L b)
  | .mul a b => .mul (tauAL L a) (tauAL L b)
  | .neg a => .neg (tauAL L a)
  | .inv a => .inv (tauAL L a)
  | .root n a => .root n (tauAL L a)
  | .exp a => .exp (tauAL L a)
  | .log a => .log (tauAL L a)
  | .atan a => .atan (tauAL L a)

lemma tauAL_nodes (L : UE) : ∀ (m n : UE), n ∈ m.nodes → tauAL L n ∈ (tauAL L m).nodes
  | .x, n, h => by simp [UE.nodes] at h
  | .cst q, n, h => by simp [UE.nodes] at h
  | .add a b, n, h => by
    simp only [UE.nodes, List.mem_append] at h
    simp only [tauAL, UE.nodes, List.mem_append]
    exact h.imp (tauAL_nodes L a n) (tauAL_nodes L b n)
  | .mul a b, n, h => by
    simp only [UE.nodes, List.mem_append] at h
    simp only [tauAL, UE.nodes, List.mem_append]
    exact h.imp (tauAL_nodes L a n) (tauAL_nodes L b n)
  | .neg a, n, h => by simpa only [tauAL, UE.nodes] using tauAL_nodes L a n h
  | .inv a, n, h => by simpa only [tauAL, UE.nodes] using tauAL_nodes L a n h
  | .root k a, n, h => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
    simp only [tauAL, UE.nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (tauAL_nodes L a n h)
    · exact Or.inr rfl
  | .exp a, n, h => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
    simp only [tauAL, UE.nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (tauAL_nodes L a n h)
    · exact Or.inr rfl
  | .log a, n, h => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
    simp only [tauAL, UE.nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (tauAL_nodes L a n h)
    · exact Or.inr rfl
  | .atan a, n, h => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
    simp only [tauAL, UE.nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (tauAL_nodes L a n h)
    · exact Or.inr rfl

section SemL

variable {E : Type*} [Field E] (L : UE) (x : E) (ρ : UE → E)

lemma val_tauAL : ∀ m : UE,
    UE.val (ρ (.atan L)) (fun n ↦ UE.val x ρ (tauAL L n)) m = UE.val x ρ (tauAL L m)
  | .x => rfl
  | .cst q => rfl
  | .add a b => by simp only [UE.val, tauAL, val_tauAL a, val_tauAL b]
  | .mul a b => by simp only [UE.val, tauAL, val_tauAL a, val_tauAL b]
  | .neg a => by simp only [UE.val, tauAL, val_tauAL a]
  | .inv a => by simp only [UE.val, tauAL, val_tauAL a]
  | .root n a => rfl
  | .exp a => rfl
  | .log a => rfl
  | .atan a => rfl

lemma nodes_tauAL (hL0 : L.nodes = []) : ∀ (m n : UE), n ∈ (tauAL L m).nodes →
    n = .atan L ∨ ∃ n' ∈ m.nodes, UE.val x ρ (tauAL L n') = ρ n
  | .x, n, h => by
    simp only [tauAL, UE.nodes, hL0, List.nil_append, List.mem_singleton] at h
    exact Or.inl h
  | .cst q, n, h => by simp [tauAL, UE.nodes] at h
  | .add a b, n, h => by
    simp only [tauAL, UE.nodes, List.mem_append] at h
    rcases h with h | h
    · exact (nodes_tauAL hL0 a n h).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', by simp only [UE.nodes, List.mem_append]; exact Or.inl h1, h2⟩
    · exact (nodes_tauAL hL0 b n h).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', by simp only [UE.nodes, List.mem_append]; exact Or.inr h1, h2⟩
  | .mul a b, n, h => by
    simp only [tauAL, UE.nodes, List.mem_append] at h
    rcases h with h | h
    · exact (nodes_tauAL hL0 a n h).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', by simp only [UE.nodes, List.mem_append]; exact Or.inl h1, h2⟩
    · exact (nodes_tauAL hL0 b n h).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', by simp only [UE.nodes, List.mem_append]; exact Or.inr h1, h2⟩
  | .neg a, n, h => by
    simp only [tauAL, UE.nodes] at h
    simpa only [UE.nodes] using nodes_tauAL hL0 a n h
  | .inv a, n, h => by
    simp only [tauAL, UE.nodes] at h
    simpa only [UE.nodes] using nodes_tauAL hL0 a n h
  | .root k a, n, h => by
    simp only [tauAL, UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact (nodes_tauAL hL0 a n h).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', by simp only [UE.nodes, List.mem_append]; exact Or.inl h1, h2⟩
    · exact Or.inr ⟨.root k a, by simp [UE.nodes], by simp [tauAL, UE.val]⟩
  | .exp a, n, h => by
    simp only [tauAL, UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact (nodes_tauAL hL0 a n h).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', by simp only [UE.nodes, List.mem_append]; exact Or.inl h1, h2⟩
    · exact Or.inr ⟨.exp a, by simp [UE.nodes], by simp [tauAL, UE.val]⟩
  | .log a, n, h => by
    simp only [tauAL, UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact (nodes_tauAL hL0 a n h).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', by simp only [UE.nodes, List.mem_append]; exact Or.inl h1, h2⟩
    · exact Or.inr ⟨.log a, by simp [UE.nodes], by simp [tauAL, UE.val]⟩
  | .atan a, n, h => by
    simp only [tauAL, UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact (nodes_tauAL hL0 a n h).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', by simp only [UE.nodes, List.mem_append]; exact Or.inl h1, h2⟩
    · exact Or.inr ⟨.atan a, by simp [UE.nodes], by simp [tauAL, UE.val]⟩

end SemL

/-- A polynomial expression equal to `1 + L²`. -/
def isOnePlusL2 (L r : UE) : Bool :=
  match polyOf r, polyOf (.add (.cst 1) (.mul L L)) with
  | some a, some b => decide (CPoly.trim a = CPoly.trim b)
  | _, _ => false

lemma isOnePlusL2_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (L r : UE)
    (h : isOnePlusL2 L r = true) : UE.val x ρ r = 1 + UE.val x ρ L * UE.val x ρ L := by
  unfold isOnePlusL2 at h
  split at h
  · rename_i a b ha hb
    simp only [decide_eq_true_eq] at h
    have h1 : Biquad.P x a = Biquad.P x (CPoly.trim a) := by simp [Biquad.P]
    have h2 : Biquad.P x b = Biquad.P x (CPoly.trim b) := by simp [Biquad.P]
    rw [polyOf_val x ρ r a ha, h1, h, ← h2, ← polyOf_val x ρ _ b hb]
    simp [UE.val]
  · cases h

/-- The arctangent nodes `atan L` of `e` with `L = q + p x`, `p ≠ 0`: `(L, q, p)`. -/
def findAtanL (e : UE) : List (UE × ℚ × ℚ) :=
  e.nodes.eraseDups.filterMap fun n ↦
    match n with
    | .atan L =>
      match (polyOf L).map CPoly.trim with
      | some [q, p] => if p ≠ 0 then some (L, q, p) else none
      | _ => none
    | _ => none

/-- The checks of the reading in `u = atan L` of `e = g/(1 + L²)`. -/
def alOK (L : UE) (p q : ℚ) (e g : UE) : Bool :=
  decide ((polyOf L).map CPoly.trim = some [q, p]) && decide (p ≠ 0) &&
    decide (tauAL L (sigAL L g) = g) && decide (UE.atan L ∈ g.nodes) &&
    e.nodes.all (fun n ↦ decide (n ∈ g.nodes)) && g.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    rootsPos (.mul (.cst p⁻¹) (sigAL L g))

/-- **`p g(atan L)/(1 + L²)` decided as `g(u)`**, `L = q + p x`, by `D` in the field of `g`,
`L = tan u` a tangent generator over it (`uDecideAL_spec`). -/
def uDecideALG (D : UE → Option Bool) (e : UE) : Option Bool :=
  (findAtanL e).findSome? fun (Lqp : UE × ℚ × ℚ) ↦
    (divBy (isOnePlusL2 Lqp.1) e).bind fun g ↦
      if alOK Lqp.1 Lqp.2.2 Lqp.2.1 e g then D (.mul (.cst Lqp.2.2⁻¹) (sigAL Lqp.1 g)) else none

section AtanL

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the reading, the rescaled derivation, the subfield with a tangent generator
/-- **`uDecideALG` is correct** for a correct decision function `D`. -/
theorem uDecideALG_spec (D : UE → Option Bool)
    (hDs : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (e : UE) (ans : Bool) (h : uDecideALG D e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold uDecideALG at h
  obtain ⟨⟨L, q, p⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [alOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hpl, hp⟩, hts⟩, hat⟩, heg⟩, hge⟩, hroots⟩ := hchk
  obtain ⟨pl, hpl1, hpl2⟩ := Option.map_eq_some_iff.mp hpl
  have hL0 : L.nodes = [] := polyOf_nodes_nil L pl hpl1
  have hQ : ∀ (r : ℚ) (M : IntermediateField Kc E), (r : E) ∈ M := fun r M ↦ by
    rw [← map_ratCast (algebraMap Kc E) r]
    exact IntermediateField.algebraMap_mem _ _
  have hQ' : ∀ r : ℚ, (r : E)′ = 0 := fun r ↦ by
    rw [← map_ratCast (algebraMap Kc E) r, deriv_algebraMap, hC, map_zero]
  have hpE : (p : E) ≠ 0 := Rat.cast_ne_zero.mpr hp
  obtain ⟨S, hSdef⟩ : ∃ S : E, S = UE.val x ρ L := ⟨_, rfl⟩
  have hSx : S = q + p * x := by
    rw [hSdef, polyOf_val x ρ L pl hpl1]
    have : Biquad.P x pl = Biquad.P x (CPoly.trim pl) := by simp [Biquad.P]
    rw [this, hpl2]
    simp [Biquad.P, CPoly.toPoly]
  have hxS : x = (p : E)⁻¹ * (S + -(q : E)) := by
    rw [hSx]
    field_simp
    ring
  have hS' : S′ = p := by
    rw [hSx, map_add, hQ' q, zero_add, Derivation.leibniz, hQ' p, hx]
    simp
  have hRg : Realizes x ρ g := realizes_mono hge hR
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hRg
  obtain ⟨hu', h1S⟩ := hRa L hat
  rw [← hSdef, hS'] at hu'
  rw [← hSdef] at h1S
  obtain ⟨c, hc⟩ : ∃ c : E, c = (1 + S ^ 2) / p := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; exact div_ne_zero h1S hpE
  have hd : ∀ z : E, (rescale dE c).deriv z = c * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c) (fun k ↦ by
      change c * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
      rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
        hC k, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE c).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ by
      rw [hd] at hz
      exact hconst z ((mul_eq_zero.mp hz).resolve_left hc0)
  obtain ⟨u0, hu0⟩ : ∃ u0 : E, u0 = ρ (.atan L) := ⟨_, rfl⟩
  rw [← hu0] at hu'
  have hDu : (rescale dE c).deriv u0 = 1 := by
    rw [hd, hu', hc]
    field_simp
  have hB := val_tauAL L x ρ
  have hmem : ∀ n, n ∈ (sigAL L g).nodes → tauAL L n ∈ g.nodes := fun n hn ↦ by
    have := tauAL_nodes L _ n hn
    rwa [hts] at this
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : UE, e₀ = .mul (.cst p⁻¹) (sigAL L g) := ⟨_, rfl⟩
  rw [← he₀] at h hroots
  have hmem₀ : ∀ n, n ∈ e₀.nodes → tauAL L n ∈ g.nodes := fun n hn ↦ by
    rw [he₀] at hn
    simp only [UE.nodes, List.nil_append] at hn
    exact hmem n hn
  have hR' : @UE.Realizes E _ _ (rescale dE c) u0 (fun n ↦ UE.val x ρ (tauAL L n)) e₀ := by
    rw [hu0]
    refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun q hn hq P hP ↦ ?_⟩
    · have := hRr k (tauAL L a) (hmem₀ _ hn)
      show ρ (.root k (tauAL L a)) ^ k = _
      rw [hB a]
      exact this
    · have := hRe (tauAL L a) (hmem₀ _ hn)
      show (rescale dE c).deriv (ρ (.exp (tauAL L a))) =
          (rescale dE c).deriv (UE.val (ρ (.atan L)) (fun n ↦ UE.val x ρ (tauAL L n)) a) *
            ρ (.exp (tauAL L a)) ∧ ρ (.exp (tauAL L a)) ≠ 0
      rw [hB a, hd, hd]
      exact ⟨by rw [this.1]; ring, this.2⟩
    · have := hRl (tauAL L a) (hmem₀ _ hn)
      show (rescale dE c).deriv (ρ (.log (tauAL L a))) =
          (rescale dE c).deriv (UE.val (ρ (.atan L)) (fun n ↦ UE.val x ρ (tauAL L n)) a) /
            UE.val (ρ (.atan L)) (fun n ↦ UE.val x ρ (tauAL L n)) a ∧
          UE.val (ρ (.atan L)) (fun n ↦ UE.val x ρ (tauAL L n)) a ≠ 0
      rw [hB a, hd, hd]
      exact ⟨by rw [this.1]; ring, this.2⟩
    · have := hRa (tauAL L a) (hmem₀ _ hn)
      show (rescale dE c).deriv (ρ (.atan (tauAL L a))) =
          (rescale dE c).deriv (UE.val (ρ (.atan L)) (fun n ↦ UE.val x ρ (tauAL L n)) a) /
            (1 + UE.val (ρ (.atan L)) (fun n ↦ UE.val x ρ (tauAL L n)) a ^ 2) ∧
          1 + UE.val (ρ (.atan L)) (fun n ↦ UE.val x ρ (tauAL L n)) a ^ 2 ≠ 0
      rw [hB a, hd, hd]
      exact ⟨by rw [this.1]; ring, this.2⟩
    · have h1 := hmem₀ _ hn
      exact hRt q (by simpa [tauAL] using h1) hq P hP
  have hDS : (rescale dE c).deriv S = (rescale dE c).deriv u0 * (1 + S ^ 2) := by
    rw [hDu, hd, hS', hc]
    field_simp
  have key := @subG_spec Kc E _ _ _ _ (rescale dE c) hDA _ _ e₀ ans
    (hDs e₀ ans h) hroots hC hconst' u0 _ hDu hR' S u0 (subset_adjoin Kc _ (Or.inl rfl))
    (Or.inr <| Or.inr <| Or.inr <| Or.inl hDS)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      have hSM : S ∈ adjoin Kc (insert S (insert u0
          ((fun n ↦ UE.val x ρ (tauAL L n)) '' {s | s ∈ e₀.nodes}))) :=
        subset_adjoin Kc _ (Or.inl rfl)
      intro w hw
      rcases hw with hw | ⟨n, hn, rfl⟩
      · rw [hw]
        have hxM := mul_mem (inv_mem (hQ p _)) (add_mem hSM (neg_mem (hQ q _)))
        rw [← hxS] at hxM
        exact hxM
      · have hn' : n ∈ (tauAL L (sigAL L g)).nodes := by rw [hts]; exact heg n hn
        rcases nodes_tauAL L x ρ hL0 _ n hn' with rfl | ⟨n', hn'', e'⟩
        · rw [← hu0]
          exact subset_adjoin Kc _ (Or.inr (Or.inl rfl))
        · refine subset_adjoin Kc _ (Or.inr (Or.inr ⟨n', ?_, e'⟩))
          show n' ∈ e₀.nodes
          rw [he₀]
          simpa [UE.nodes] using hn'')
  have hval : UE.val u0 (fun n ↦ UE.val x ρ (tauAL L n)) e₀ = c * UE.val x ρ e := by
    rw [he₀, divBy_val x ρ (isOnePlusL2 L) (1 + S * S)
      (fun r hr ↦ by rw [isOnePlusL2_val x ρ L r hr, hSdef]) e g hg]
    show ((p⁻¹ : ℚ) : E) * UE.val u0 (fun n ↦ UE.val x ρ (tauAL L n)) (sigAL L g) = _
    rw [hu0, hB, hts, hc]
    have h1S' : 1 + S * S ≠ 0 := by rw [← sq]; exact h1S
    push_cast
    field_simp
  rw [hval] at key
  exact key.trans (hasElementaryIntegral_rescale_iff dE c _ hc0)

end AtanL

/-- `uDecideALG` with `uDecideX`, for the tool. -/
def uDecideAL (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  uDecideALG (uDecideX search cert) e

/-- **`uDecideAL` is correct**, for every search and every certificate function. -/
theorem uDecideAL_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : uDecideAL search cert e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideALG_spec (uDecideX search cert)
    (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideX_spec search cert e₀ ans h hC' hc' x' ρ' hx' hR' hG') e ans h hC hconst x ρ hx hR hG

/-! ### `x g(x²)`: the variable `w = x²` -/

lemma oe_some {α : Type*} {a : Option α} {f : Unit → Option α} {v : α}
    (h : a.orElse f = some v) : a = some v ∨ f () = some v := by
  cases a with
  | none => exact Or.inr h
  | some a => exact Or.inl h

/-- **The reading in `w = x²`**: `(sqU m).1 = some m'` when `m = m'(x²)`, `(sqU m).2 = some m'`
when `m = x · m'(x²)`; the arguments of the nodes are read as even expressions. -/
def sqU : UE → Option UE × Option UE
  | .x => (none, some (.cst 1))
  | .cst q => (some (.cst q), none)
  | .add a b =>
    let A := sqU a
    let B := sqU b
    (A.1.bind fun a' ↦ B.1.map fun b' ↦ .add a' b', A.2.bind fun a' ↦ B.2.map fun b' ↦ .add a' b')
  | .mul a b =>
    let A := sqU a
    let B := sqU b
    ((A.1.bind fun a' ↦ B.1.map fun b' ↦ .mul a' b').orElse fun _ ↦
        A.2.bind fun a' ↦ B.2.map fun b' ↦ .mul (.mul a' b') .x,
      (A.1.bind fun a' ↦ B.2.map fun b' ↦ .mul a' b').orElse fun _ ↦
        A.2.bind fun a' ↦ B.1.map fun b' ↦ .mul a' b')
  | .neg a =>
    let A := sqU a
    (A.1.map .neg, A.2.map .neg)
  | .inv a =>
    let A := sqU a
    (A.1.map .inv, A.2.map fun a' ↦ .inv (.mul a' .x))
  | .root n a => ((sqU a).1.map (.root n), none)
  | .exp a => ((sqU a).1.map .exp, none)
  | .log a => ((sqU a).1.map .log, none)
  | .atan a => ((sqU a).1.map .atan, none)

section SqRead

variable {E : Type*} [Field E] (x : E) (ρ ρ' : UE → E)

lemma sqU_val (hx0 : x ≠ 0) : ∀ m : UE,
    (∀ n ∈ m.nodes, ∀ n', (sqU n).1 = some n' → ρ' n' = ρ n) →
      (∀ m', (sqU m).1 = some m' → UE.val (x * x) ρ' m' = UE.val x ρ m) ∧
      (∀ m', (sqU m).2 = some m' → x * UE.val (x * x) ρ' m' = UE.val x ρ m)
  | .x, _ => by
    refine ⟨fun m' h ↦ by simp [sqU] at h, fun m' h ↦ ?_⟩
    simp only [sqU, Option.some.injEq] at h
    subst h
    simp [UE.val]
  | .cst q, _ => by
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ by simp [sqU] at h⟩
    simp only [sqU, Option.some.injEq] at h
    subst h
    rfl
  | .add a b, hn => by
    have ha := sqU_val hx0 a fun n h1 ↦ hn n (by simp [UE.nodes, h1])
    have hb := sqU_val hx0 b fun n h1 ↦ hn n (by simp [UE.nodes, h1])
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ ?_⟩
    · simp only [sqU] at h
      obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [UE.val, ha.1 a' h1, hb.1 b' h2]
    · simp only [sqU] at h
      obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [UE.val, ← ha.2 a' h1, ← hb.2 b' h2]
      ring
  | .mul a b, hn => by
    have ha := sqU_val hx0 a fun n h1 ↦ hn n (by simp [UE.nodes, h1])
    have hb := sqU_val hx0 b fun n h1 ↦ hn n (by simp [UE.nodes, h1])
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ ?_⟩
    · simp only [sqU] at h
      rcases oe_some h with h | h
      · obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [UE.val, ha.1 a' h1, hb.1 b' h2]
      · obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [UE.val, ← ha.2 a' h1, ← hb.2 b' h2]
        ring
    · simp only [sqU] at h
      rcases oe_some h with h | h
      · obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [UE.val, ← ha.1 a' h1, ← hb.2 b' h2]
        ring
      · obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [UE.val, ← ha.2 a' h1, ← hb.1 b' h2]
        ring
  | .neg a, hn => by
    have ha := sqU_val hx0 a fun n h1 ↦ hn n (by simp [UE.nodes, h1])
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ ?_⟩
    · simp only [sqU] at h
      obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [UE.val, ha.1 a' h1]
    · simp only [sqU] at h
      obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [UE.val, ← ha.2 a' h1]
      ring
  | .inv a, hn => by
    have ha := sqU_val hx0 a fun n h1 ↦ hn n (by simp [UE.nodes, h1])
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ ?_⟩
    · simp only [sqU] at h
      obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [UE.val, ha.1 a' h1]
    · simp only [sqU] at h
      obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [UE.val, ← ha.2 a' h1]
      rw [mul_inv]
      field_simp
  | .root k a, hn => by
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ by simp [sqU] at h⟩
    simp only [sqU] at h
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (by simp [UE.nodes]) _ (by simp [sqU, h1])
  | .exp a, hn => by
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ by simp [sqU] at h⟩
    simp only [sqU] at h
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (by simp [UE.nodes]) _ (by simp [sqU, h1])
  | .log a, hn => by
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ by simp [sqU] at h⟩
    simp only [sqU] at h
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (by simp [UE.nodes]) _ (by simp [sqU, h1])
  | .atan a, hn => by
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ by simp [sqU] at h⟩
    simp only [sqU] at h
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (by simp [UE.nodes]) _ (by simp [sqU, h1])

end SqRead

/-- The nodes of a reading come from nodes. -/
lemma sqU_back : ∀ m : UE,
    (∀ m', (sqU m).1 = some m' → ∀ n' ∈ m'.nodes, ∃ n ∈ m.nodes, (sqU n).1 = some n') ∧
    (∀ m', (sqU m).2 = some m' → ∀ n' ∈ m'.nodes, ∃ n ∈ m.nodes, (sqU n).1 = some n')
  | .x => by
    refine ⟨fun m' h ↦ by simp [sqU] at h, fun m' h n' hn' ↦ ?_⟩
    simp only [sqU, Option.some.injEq] at h
    subst h
    simp [UE.nodes] at hn'
  | .cst q => by
    refine ⟨fun m' h n' hn' ↦ ?_, fun m' h ↦ by simp [sqU] at h⟩
    simp only [sqU, Option.some.injEq] at h
    subst h
    simp [UE.nodes] at hn'
  | .add a b => by
    have ha := sqU_back a
    have hb := sqU_back b
    have lift : ∀ n', ((∃ n ∈ a.nodes, (sqU n).1 = some n') ∨ ∃ n ∈ b.nodes, (sqU n).1 = some n') →
        ∃ n ∈ (UE.add a b).nodes, (sqU n).1 = some n' := fun n' h ↦ by
      rcases h with ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩
      · exact ⟨n, by simp [UE.nodes, h1], h2⟩
      · exact ⟨n, by simp [UE.nodes, h1], h2⟩
    refine ⟨fun m' h n' hn' ↦ ?_, fun m' h n' hn' ↦ ?_⟩
    · simp only [sqU] at h
      obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [UE.nodes, List.mem_append] at hn'
      exact lift n' (hn'.imp (ha.1 a' h1 n') (hb.1 b' h2 n'))
    · simp only [sqU] at h
      obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [UE.nodes, List.mem_append] at hn'
      exact lift n' (hn'.imp (ha.2 a' h1 n') (hb.2 b' h2 n'))
  | .mul a b => by
    have ha := sqU_back a
    have hb := sqU_back b
    have lift : ∀ n', ((∃ n ∈ a.nodes, (sqU n).1 = some n') ∨ ∃ n ∈ b.nodes, (sqU n).1 = some n') →
        ∃ n ∈ (UE.mul a b).nodes, (sqU n).1 = some n' := fun n' h ↦ by
      rcases h with ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩
      · exact ⟨n, by simp [UE.nodes, h1], h2⟩
      · exact ⟨n, by simp [UE.nodes, h1], h2⟩
    refine ⟨fun m' h n' hn' ↦ ?_, fun m' h n' hn' ↦ ?_⟩
    · simp only [sqU] at h
      rcases oe_some h with h | h
      · obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [UE.nodes, List.mem_append] at hn'
        exact lift n' (hn'.imp (ha.1 a' h1 n') (hb.1 b' h2 n'))
      · obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [UE.nodes, List.mem_append, List.append_nil] at hn'
        exact lift n' (hn'.imp (ha.2 a' h1 n') (hb.2 b' h2 n'))
    · simp only [sqU] at h
      rcases oe_some h with h | h
      · obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [UE.nodes, List.mem_append] at hn'
        exact lift n' (hn'.imp (ha.1 a' h1 n') (hb.2 b' h2 n'))
      · obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [UE.nodes, List.mem_append] at hn'
        exact lift n' (hn'.imp (ha.2 a' h1 n') (hb.1 b' h2 n'))
  | .neg a => by
    have ha := sqU_back a
    refine ⟨fun m' h n' hn' ↦ ?_, fun m' h n' hn' ↦ ?_⟩
    · simp only [sqU] at h
      obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ha.1 a' h1 n' hn'
    · simp only [sqU] at h
      obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ha.2 a' h1 n' hn'
  | .inv a => by
    have ha := sqU_back a
    refine ⟨fun m' h n' hn' ↦ ?_, fun m' h n' hn' ↦ ?_⟩
    · simp only [sqU] at h
      obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ha.1 a' h1 n' hn'
    · simp only [sqU] at h
      obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [UE.nodes, List.append_nil] at hn'
      exact ha.2 a' h1 n' hn'
  | .root k a => by
    have ha := sqU_back a
    refine ⟨fun m' h n' hn' ↦ ?_, fun m' h ↦ by simp [sqU] at h⟩
    simp only [sqU] at h
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at hn'
    rcases hn' with hn' | rfl
    · obtain ⟨n, h2, h3⟩ := ha.1 a' h1 n' hn'
      exact ⟨n, by simp [UE.nodes, h2], h3⟩
    · exact ⟨.root k a, by simp [UE.nodes], by simp [sqU, h1]⟩
  | .exp a => by
    have ha := sqU_back a
    refine ⟨fun m' h n' hn' ↦ ?_, fun m' h ↦ by simp [sqU] at h⟩
    simp only [sqU] at h
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at hn'
    rcases hn' with hn' | rfl
    · obtain ⟨n, h2, h3⟩ := ha.1 a' h1 n' hn'
      exact ⟨n, by simp [UE.nodes, h2], h3⟩
    · exact ⟨.exp a, by simp [UE.nodes], by simp [sqU, h1]⟩
  | .log a => by
    have ha := sqU_back a
    refine ⟨fun m' h n' hn' ↦ ?_, fun m' h ↦ by simp [sqU] at h⟩
    simp only [sqU] at h
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at hn'
    rcases hn' with hn' | rfl
    · obtain ⟨n, h2, h3⟩ := ha.1 a' h1 n' hn'
      exact ⟨n, by simp [UE.nodes, h2], h3⟩
    · exact ⟨.log a, by simp [UE.nodes], by simp [sqU, h1]⟩
  | .atan a => by
    have ha := sqU_back a
    refine ⟨fun m' h n' hn' ↦ ?_, fun m' h ↦ by simp [sqU] at h⟩
    simp only [sqU] at h
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at hn'
    rcases hn' with hn' | rfl
    · obtain ⟨n, h2, h3⟩ := ha.1 a' h1 n' hn'
      exact ⟨n, by simp [UE.nodes, h2], h3⟩
    · exact ⟨.atan a, by simp [UE.nodes], by simp [sqU, h1]⟩

/-- Every node is read, into a node of the reading. -/
lemma sqU_fwd : ∀ m n : UE, n ∈ m.nodes →
    (∀ m', (sqU m).1 = some m' → ∃ n', (sqU n).1 = some n' ∧ n' ∈ m'.nodes) ∧
    (∀ m', (sqU m).2 = some m' → ∃ n', (sqU n).1 = some n' ∧ n' ∈ m'.nodes)
  | .x, n, hn => by simp [UE.nodes] at hn
  | .cst q, n, hn => by simp [UE.nodes] at hn
  | .add a b, n, hn => by
    simp only [UE.nodes, List.mem_append] at hn
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ ?_⟩
    · simp only [sqU] at h
      obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases hn with hn | hn
      · obtain ⟨n', h3, h4⟩ := (sqU_fwd a n hn).1 a' h1
        exact ⟨n', h3, by simp [UE.nodes, h4]⟩
      · obtain ⟨n', h3, h4⟩ := (sqU_fwd b n hn).1 b' h2
        exact ⟨n', h3, by simp [UE.nodes, h4]⟩
    · simp only [sqU] at h
      obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases hn with hn | hn
      · obtain ⟨n', h3, h4⟩ := (sqU_fwd a n hn).2 a' h1
        exact ⟨n', h3, by simp [UE.nodes, h4]⟩
      · obtain ⟨n', h3, h4⟩ := (sqU_fwd b n hn).2 b' h2
        exact ⟨n', h3, by simp [UE.nodes, h4]⟩
  | .mul a b, n, hn => by
    simp only [UE.nodes, List.mem_append] at hn
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ ?_⟩
    · simp only [sqU] at h
      rcases oe_some h with h | h
      · obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
        rcases hn with hn | hn
        · obtain ⟨n', h3, h4⟩ := (sqU_fwd a n hn).1 a' h1
          exact ⟨n', h3, by simp [UE.nodes, h4]⟩
        · obtain ⟨n', h3, h4⟩ := (sqU_fwd b n hn).1 b' h2
          exact ⟨n', h3, by simp [UE.nodes, h4]⟩
      · obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
        rcases hn with hn | hn
        · obtain ⟨n', h3, h4⟩ := (sqU_fwd a n hn).2 a' h1
          exact ⟨n', h3, by simp [UE.nodes, h4]⟩
        · obtain ⟨n', h3, h4⟩ := (sqU_fwd b n hn).2 b' h2
          exact ⟨n', h3, by simp [UE.nodes, h4]⟩
    · simp only [sqU] at h
      rcases oe_some h with h | h
      · obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
        rcases hn with hn | hn
        · obtain ⟨n', h3, h4⟩ := (sqU_fwd a n hn).1 a' h1
          exact ⟨n', h3, by simp [UE.nodes, h4]⟩
        · obtain ⟨n', h3, h4⟩ := (sqU_fwd b n hn).2 b' h2
          exact ⟨n', h3, by simp [UE.nodes, h4]⟩
      · obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b', h2, rfl⟩ := Option.map_eq_some_iff.mp h
        rcases hn with hn | hn
        · obtain ⟨n', h3, h4⟩ := (sqU_fwd a n hn).2 a' h1
          exact ⟨n', h3, by simp [UE.nodes, h4]⟩
        · obtain ⟨n', h3, h4⟩ := (sqU_fwd b n hn).1 b' h2
          exact ⟨n', h3, by simp [UE.nodes, h4]⟩
  | .neg a, n, hn => by
    simp only [UE.nodes] at hn
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ ?_⟩
    · simp only [sqU] at h
      obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨n', h3, h4⟩ := (sqU_fwd a n hn).1 a' h1
      exact ⟨n', h3, by simpa [UE.nodes] using h4⟩
    · simp only [sqU] at h
      obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨n', h3, h4⟩ := (sqU_fwd a n hn).2 a' h1
      exact ⟨n', h3, by simpa [UE.nodes] using h4⟩
  | .inv a, n, hn => by
    simp only [UE.nodes] at hn
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ ?_⟩
    · simp only [sqU] at h
      obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨n', h3, h4⟩ := (sqU_fwd a n hn).1 a' h1
      exact ⟨n', h3, by simpa [UE.nodes] using h4⟩
    · simp only [sqU] at h
      obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨n', h3, h4⟩ := (sqU_fwd a n hn).2 a' h1
      exact ⟨n', h3, by simpa [UE.nodes] using h4⟩
  | .root k a, n, hn => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at hn
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ by simp [sqU] at h⟩
    simp only [sqU] at h
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases hn with hn | rfl
    · obtain ⟨n', h3, h4⟩ := (sqU_fwd a n hn).1 a' h1
      exact ⟨n', h3, by simp [UE.nodes, h4]⟩
    · exact ⟨.root k a', by simp [sqU, h1], by simp [UE.nodes]⟩
  | .exp a, n, hn => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at hn
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ by simp [sqU] at h⟩
    simp only [sqU] at h
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases hn with hn | rfl
    · obtain ⟨n', h3, h4⟩ := (sqU_fwd a n hn).1 a' h1
      exact ⟨n', h3, by simp [UE.nodes, h4]⟩
    · exact ⟨.exp a', by simp [sqU, h1], by simp [UE.nodes]⟩
  | .log a, n, hn => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at hn
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ by simp [sqU] at h⟩
    simp only [sqU] at h
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases hn with hn | rfl
    · obtain ⟨n', h3, h4⟩ := (sqU_fwd a n hn).1 a' h1
      exact ⟨n', h3, by simp [UE.nodes, h4]⟩
    · exact ⟨.log a', by simp [sqU, h1], by simp [UE.nodes]⟩
  | .atan a, n, hn => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at hn
    refine ⟨fun m' h ↦ ?_, fun m' h ↦ by simp [sqU] at h⟩
    simp only [sqU] at h
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases hn with hn | rfl
    · obtain ⟨n', h3, h4⟩ := (sqU_fwd a n hn).1 a' h1
      exact ⟨n', h3, by simp [UE.nodes, h4]⟩
    · exact ⟨.atan a', by simp [sqU, h1], by simp [UE.nodes]⟩

/-- The shape of a node from its reading. -/
lemma sqU_node {n m' : UE} (h : (sqU n).1 = some m') :
    (∀ k a', m' = .root k a' → ∃ a, n = .root k a ∧ (sqU a).1 = some a') ∧
    (∀ a', m' = .exp a' → ∃ a, n = .exp a ∧ (sqU a).1 = some a') ∧
    (∀ a', m' = .log a' → ∃ a, n = .log a ∧ (sqU a).1 = some a') ∧
    (∀ a', m' = .atan a' → ∃ a, n = .atan a ∧ (sqU a).1 = some a') ∧
    (∀ c, m' = .cst c → n = .cst c) := by
  cases n with
  | x => simp [sqU] at h
  | cst q =>
    simp only [sqU, Option.some.injEq] at h
    subst h
    refine ⟨fun k a' h ↦ (by cases h), fun a' h ↦ (by cases h), fun a' h ↦ (by cases h),
      fun a' h ↦ (by cases h), fun c h ↦ by rw [h]⟩
  | add a b =>
    simp only [sqU] at h
    obtain ⟨a', _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', _, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨fun k a' h ↦ (by cases h), fun a' h ↦ (by cases h), fun a' h ↦ (by cases h),
      fun a' h ↦ (by cases h), fun c h ↦ by cases h⟩
  | mul a b =>
    simp only [sqU] at h
    rcases oe_some h with h | h
    · obtain ⟨a', _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', _, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨fun k a' h ↦ (by cases h), fun a' h ↦ (by cases h), fun a' h ↦ (by cases h),
        fun a' h ↦ (by cases h), fun c h ↦ by cases h⟩
    · obtain ⟨a', _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', _, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨fun k a' h ↦ (by cases h), fun a' h ↦ (by cases h), fun a' h ↦ (by cases h),
        fun a' h ↦ (by cases h), fun c h ↦ by cases h⟩
  | neg a =>
    simp only [sqU] at h
    obtain ⟨a', _, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨fun k a' h ↦ (by cases h), fun a' h ↦ (by cases h), fun a' h ↦ (by cases h),
      fun a' h ↦ (by cases h), fun c h ↦ by cases h⟩
  | inv a =>
    simp only [sqU] at h
    obtain ⟨a', _, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨fun k a' h ↦ (by cases h), fun a' h ↦ (by cases h), fun a' h ↦ (by cases h),
      fun a' h ↦ (by cases h), fun c h ↦ by cases h⟩
  | root k a =>
    simp only [sqU] at h
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨fun k' a'' h ↦ ?_, fun a' h ↦ (by cases h), fun a' h ↦ (by cases h),
      fun a' h ↦ (by cases h), fun c h ↦ by cases h⟩
    injection h with h2 h3
    subst h2; subst h3
    exact ⟨a, rfl, h1⟩
  | exp a =>
    simp only [sqU] at h
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨fun k a' h ↦ (by cases h), fun a'' h ↦ ?_, fun a' h ↦ (by cases h),
      fun a' h ↦ (by cases h), fun c h ↦ by cases h⟩
    injection h with h3
    subst h3
    exact ⟨a, rfl, h1⟩
  | log a =>
    simp only [sqU] at h
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨fun k a' h ↦ (by cases h), fun a' h ↦ (by cases h), fun a'' h ↦ ?_,
      fun a' h ↦ (by cases h), fun c h ↦ by cases h⟩
    injection h with h3
    subst h3
    exact ⟨a, rfl, h1⟩
  | atan a =>
    simp only [sqU] at h
    obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨fun k a' h ↦ (by cases h), fun a' h ↦ (by cases h), fun a' h ↦ (by cases h),
      fun a'' h ↦ ?_, fun c h ↦ by cases h⟩
    injection h with h3
    subst h3
    exact ⟨a, rfl, h1⟩

/-- The values of the nodes of the reading: a node of the reading ↦ the value of the node of `e`
it comes from. -/
noncomputable def sqRho {E : Type*} (e : UE) (ρ : UE → E) [Zero E] (n' : UE) : E :=
  match e.nodes.find? (fun n ↦ decide ((sqU n).1 = some n')) with
  | some n => ρ n
  | none => 0

/-- The checks: distinct nodes are read differently; the roots have a positive order. -/
def sqOKU (e e₀ : UE) : Bool :=
  e.nodes.all (fun n ↦ e.nodes.all fun m ↦ decide ((sqU n).1 = (sqU m).1) → decide (n = m)) &&
    rootsPos e₀

/-- **`e = x · g(x²)` decided as `g(w)/2`** by `D`, `x = √w` a root over the field of `g`. -/
def uDecideSqG (D : UE → Option Bool) (e : UE) : Option Bool :=
  (sqU e).2.bind fun g ↦
    if sqOKU e (.mul (.cst (1 / 2)) g) then D (.mul (.cst (1 / 2)) g) else none

section SqSpec

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the reading, the rescaled derivation, the subfield with a root generator
/-- **`uDecideSqG` is correct** for a correct decision function `D`. -/
theorem uDecideSqG_spec (D : UE → Option Bool)
    (hDs : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (e : UE) (ans : Bool) (h : uDecideSqG D e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold uDecideSqG at h
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  simp only [sqOKU, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hinj, hroots⟩ := hok
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    exact zero_ne_one hx
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = sqRho e ρ := ⟨_, rfl⟩
  have hρ'n : ∀ n ∈ e.nodes, ∀ n', (sqU n).1 = some n' → ρ' n' = ρ n := by
    intro n hn n' hsn
    rw [hρ', sqRho]
    have hfind : (e.nodes.find? fun m ↦ decide ((sqU m).1 = some n')).isSome := by
      rw [List.find?_isSome]
      exact ⟨n, hn, by simp [hsn]⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hfind
    rw [hm]
    have hmm := List.mem_of_find?_eq_some hm
    have hsm : (sqU m).1 = some n' := by simpa using List.find?_some hm
    have := hinj m hmm n hn (by rw [hsm, hsn])
    rw [this]
  have hvsub : ∀ a : UE, (∀ s ∈ a.nodes, s ∈ e.nodes) →
      (∀ a', (sqU a).1 = some a' → UE.val (x * x) ρ' a' = UE.val x ρ a) ∧
      (∀ a', (sqU a).2 = some a' → x * UE.val (x * x) ρ' a' = UE.val x ρ a) :=
    fun a ha ↦ sqU_val x ρ ρ' hx0 a fun n hn n' hsn ↦ hρ'n n (ha n hn) n' hsn
  have harg : ∀ (f : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (f a).nodes) → f a ∈ e.nodes →
      ∀ s ∈ a.nodes, s ∈ e.nodes := fun f a hf hn s hs ↦ nodes_sub e _ hn s (hf s hs)
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : UE, e₀ = .mul (.cst (1 / 2)) g := ⟨_, rfl⟩
  rw [← he₀] at h hroots
  have hn₀ : ∀ n' ∈ e₀.nodes, ∃ n ∈ e.nodes, (sqU n).1 = some n' := fun n' hn' ↦ by
    rw [he₀] at hn'
    simp only [UE.nodes, List.nil_append] at hn'
    exact (sqU_back e).2 g hg n' hn'
  -- the rescaled derivation `D = (2x)⁻¹ d/dx`
  obtain ⟨c, hc⟩ : ∃ c : E, c = (2 * x)⁻¹ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; exact inv_ne_zero (mul_ne_zero two_ne_zero hx0)
  have hd : ∀ z : E, (rescale dE c).deriv z = c * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c) (fun k ↦ by
      change c * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
      rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
        hC k, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE c).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ by
      rw [hd] at hz
      exact hconst z ((mul_eq_zero.mp hz).resolve_left hc0)
  have hDw : (rescale dE c).deriv (x * x) = 1 := by
    rw [hd, Derivation.leibniz, hx, hc]
    simp only [smul_eq_mul]
    field_simp
    ring
  -- the realization for `D`
  have hR' : @UE.Realizes E _ _ (rescale dE c) (x * x) ρ' e₀ := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun k a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun q hn hq P hP ↦ ?_⟩
    · obtain ⟨n, hne, hsn⟩ := hn₀ _ hn
      obtain ⟨a, rfl, ha⟩ := (sqU_node hsn).1 k a' rfl
      rw [hρ'n _ hne _ hsn, (hvsub a (harg (UE.root k) a
        (fun s hs ↦ List.mem_append_left _ hs) hne)).1 a' ha]
      exact hRr k a hne
    · obtain ⟨n, hne, hsn⟩ := hn₀ _ hn
      obtain ⟨a, rfl, ha⟩ := (sqU_node hsn).2.1 a' rfl
      have hv := (hvsub a (harg UE.exp a (fun s hs ↦ List.mem_append_left _ hs) hne)).1 a' ha
      rw [hρ'n _ hne _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRe a hne
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hne, hsn⟩ := hn₀ _ hn
      obtain ⟨a, rfl, ha⟩ := (sqU_node hsn).2.2.1 a' rfl
      have hv := (hvsub a (harg UE.log a (fun s hs ↦ List.mem_append_left _ hs) hne)).1 a' ha
      rw [hρ'n _ hne _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRl a hne
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hne, hsn⟩ := hn₀ _ hn
      obtain ⟨a, rfl, ha⟩ := (sqU_node hsn).2.2.2.1 a' rfl
      have hv := (hvsub a (harg UE.atan a (fun s hs ↦ List.mem_append_left _ hs) hne)).1 a' ha
      rw [hρ'n _ hne _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRa a hne
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hne, hsn⟩ := hn₀ _ hn
      obtain ⟨a, rfl, ha⟩ := (sqU_node hsn).2.2.1 _ rfl
      obtain rfl := (sqU_node ha).2.2.2.2 q rfl
      rw [hρ'n _ hne _ hsn]
      exact hRt q hne hq P hP
  -- the subfield, with `x` a square root of `w`
  have key := @subG_spec Kc E _ _ _ _ (rescale dE c) hDA _ _ e₀ ans
    (hDs e₀ ans h) hroots hC hconst' (x * x) ρ' hDw hR' x (x * x)
    (subset_adjoin Kc _ (Or.inl rfl))
    (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨2, by norm_num, by ring⟩)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      intro w hw
      rcases hw with hw | ⟨n, hn, rfl⟩
      · rw [hw]
        exact subset_adjoin Kc _ (Or.inl rfl)
      · obtain ⟨n', hsn, hn'⟩ := (sqU_fwd e n hn).2 g hg
        rw [← hρ'n n hn n' hsn]
        refine subset_adjoin Kc _ (Or.inr (Or.inr ⟨n', ?_, rfl⟩))
        show n' ∈ e₀.nodes
        rw [he₀]
        simpa [UE.nodes] using hn')
  have hval : UE.val (x * x) ρ' e₀ = c * UE.val x ρ e := by
    rw [he₀, ← (hvsub e (fun _ hs ↦ hs)).2 g hg, hc]
    simp only [UE.val]
    push_cast
    field_simp
  rw [hval] at key
  exact key.trans (hasElementaryIntegral_rescale_iff dE c _ hc0)

end SqSpec

/-! ### The deciders of the tool after `w = x²` -/

/-- The decisions in `u = asin L`, `u = atan L`, then `uDecideX`. -/
def aAll (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (((aDecideX search cert e).orElse fun _ ↦ aDecideSg search cert e).orElse fun _ ↦
    uDecideAL search cert e).orElse fun _ ↦ uDecideX search cert e

/-- **`x g(x²)`**: `g(w)/2` decided by `aAll` (`2 asin(x²) + 4x²/√(1 − x⁴)` is not of this
shape; `x/(√(1 − x⁴) √(asin(x²)))` is). -/
def uDecideSqA (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  uDecideSqG (aAll search cert) e

section Tool2

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`aAll` is correct.** -/
theorem aAll_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : aAll search cert e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold aAll at h
  rcases oe_some h with h | h
  · rcases oe_some h with h | h
    · rcases oe_some h with h | h
      · exact aDecideX_spec search cert e ans h hC hconst x ρ hx hR hG
      · exact aDecideSg_spec search cert e ans h hC hconst x ρ hx hR hG
    · exact uDecideAL_spec search cert e ans h hC hconst x ρ hx hR hG
  · exact uDecideX_spec search cert e ans h hC hconst x ρ hx hR hG

/-- **`uDecideSqA` is correct**, for every search and every certificate function. -/
theorem uDecideSqA_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : uDecideSqA search cert e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideSqG_spec (aAll search cert)
    (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      aAll_spec search cert e₀ ans h hC' hc' x' ρ' hx' hR' hG') e ans h hC hconst x ρ hx hR hG

end Tool2

end Uni
