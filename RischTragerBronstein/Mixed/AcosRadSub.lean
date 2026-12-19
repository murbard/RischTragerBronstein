import RischTragerBronstein.Mixed.TanSubRad
import RischTragerBronstein.Mixed.AsinTrigSub
import RischTragerBronstein.Mixed.UnifiedSqrtPole

/-!
# `L = cos u` / `sin u` (`acos L` / `asin L`) beside a linear square root `√(d₀ + cₓ x)` (`r504`)

Proves the trigonometric-exponential substitution reading for integrands combining `acos L` or
`asin L` (`L = q + p x`, `p ≠ 0`, represented via `AT.arcN ac L`) with a square root of a linear
polynomial `Rx = d₀ + cₓ x` (`cₓ ≠ 0`) and optional nonzero constant root factors `root(k, r)`
(`r ∈ ℚ \ {0}`, e.g. `√7`), deciding `r504`: `√7 √x / (3 acos(5x) + 2)`.

1. **Constant-root stripping (`stripConstRoots`)**: any top-level multiplicative constant root
   `nd = root(k, r)` (`k ≥ 1`, `r ∈ ℚ \ {0}`) satisfies `(ρ nd)ᵏ = r ≠ 0`, hence `ρ nd ≠ 0` and
   `(ρ nd)′ = 0` (`deriv_eq_zero_of_pow_rat`). Factoring out `cprodVal ρ l` leaves an expression
   whose nodes are only `AT.arcN ac L`, `√(1 − L²)`, and `√Rx`.

2. **Two finite constant quadratic extensions (`ext_const_sq` twice)**: adjoin `i` (`i² = −1`,
   `i′ = 0`) and `γ` (`γ² = 2 p / cₓ ≠ 0`, `γ′ = 0`) to build an elementary extension `F₂` of `E`.
   With `u₀ = val (AT.arcU ac L)` (`u₀′ = p / C`, `C = √(1 − L²)`), set
   `z = i (u₀ + β / α)` (`α ≠ 0`, matching any affine combination `β + α u₀` such as
   `3 acos(5x) + 2 = 2 − 3 u₀`) and `T = L − i C`. Under `rescale dF₂ (−i C / p)`:
   - `deriv z = 1` and `deriv T = T` (`T = exp z`),
   - `L = (T² + 1) / (2 T)`, `C = i (T² − 1) / (2 T)`, `x = (T² − 2 q T + 1) / (2 p T)`,
   - `dx / dz = −i C / p = (T² − 1) / (2 p T)` (purely `ℚ`-rational in `T`),
   - `θ = γ T √Rx` satisfies `θ² = T (T² + b_mid T + 1)` (`b_mid = 2 (p d₀ − q cₓ) / cₓ`; for
     `r504`, `θ² = T³ + T`).

3. **Two-Bool parity reader (`sgT`)**: tracking `(i_odd, γ_odd)` produces a purely `ℚ`-coefficient
   `UE` in `z`, `T = exp z`, and `θ = √(T (T² + b_mid T + 1))` up to a nonzero constant in `F₂`,
   decided by `uDecideKRBr`, `uDecideSQ`, `uDecideBr .x`, `uDecideSP`, or `uDecideS`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace ACR

open UE Curves.LT CPoly

/-! ### Constant root derivatives and multiplicative constant-root stripping -/

lemma deriv_pow_nat {M : Type*} [Field M] [Differential M] (v : M) :
    ∀ k : ℕ, (v ^ k)′ = (k : M) * v ^ (k - 1) * v′
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [pow_succ, Derivation.leibniz, deriv_pow_nat v (k + 1)]
    have hksub : k + 2 - 1 = k + 1 := by omega
    have hk1 : k + 1 - 1 = k := by omega
    rw [hksub, hk1, pow_succ v k]
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring

lemma deriv_eq_zero_of_pow_rat {M : Type*} [Field M] [CharZero M] [Differential M]
    (v : M) (k : ℕ) (r : ℚ) (hk : 1 ≤ k) (hr : r ≠ 0) (hv : v ^ k = (r : M)) :
    v ≠ 0 ∧ v′ = 0 := by
  have hrM : (r : M) ≠ 0 := by exact_mod_cast hr
  have hv0 : v ≠ 0 := fun h0 ↦ hrM (by rw [← hv, h0, zero_pow (by omega)])
  refine ⟨hv0, ?_⟩
  have hd : (v ^ k)′ = 0 := by rw [hv]; exact Differential.deriv_ratCast_L r
  rw [deriv_pow_nat v k] at hd
  have hkM : (k : M) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvk1 : v ^ (k - 1) ≠ 0 := pow_ne_zero _ hv0
  exact (mul_eq_zero.mp hd).resolve_left (mul_ne_zero hkM hvk1)

/-- Whether a node is a nonzero rational constant root `root(k, r)` (`k ≥ 1`, `r ≠ 0`). -/
def isConstRoot : UE → Bool
  | .root k (.cst r) => decide (1 ≤ k ∧ r ≠ 0)
  | _ => false

lemma isConstRoot_deriv {E : Type*} [Field E] [CharZero E] [Differential E]
    (x : E) (ρ : UE → E) (e : UE) (hR : Realizes x ρ e) (nd : UE)
    (hmem : nd ∈ e.nodes) (hc : isConstRoot nd = true) :
    ρ nd ≠ 0 ∧ (ρ nd)′ = 0 := by
  cases nd with
  | root k a =>
    cases a with
    | cst r =>
      simp only [isConstRoot, decide_eq_true_eq] at hc
      have hpow : ρ (.root k (.cst r)) ^ k = (r : E) := by
        simpa [UE.val] using hR.1 k (.cst r) hmem
      exact deriv_eq_zero_of_pow_rat (ρ (.root k (.cst r))) k r hc.1 hc.2 hpow
    | _ => simp [isConstRoot] at hc
  | _ => simp [isConstRoot] at hc

/-- Strip top-level multiplicative constant-root factors from a `UE`. -/
def stripConstRoots : UE → List (UE × Bool) × UE
  | .mul a b =>
    let ra := stripConstRoots a
    let rb := stripConstRoots b
    (ra.1 ++ rb.1, .mul ra.2 rb.2)
  | .neg a =>
    let ra := stripConstRoots a
    (ra.1, .neg ra.2)
  | .inv a =>
    let ra := stripConstRoots a
    (ra.1.map (fun p ↦ (p.1, !p.2)), .inv ra.2)
  | .root k (.cst r) =>
    if 1 ≤ k ∧ r ≠ 0 then ([(.root k (.cst r), false)], .cst 1)
    else ([], .root k (.cst r))
  | e => ([], e)

/-- Product value of stripped constant-root factors. -/
def cprodVal {M : Type*} [Field M] (ρ : UE → M) : List (UE × Bool) → M
  | [] => 1
  | (nd, invp) :: rest => (if invp then (ρ nd)⁻¹ else ρ nd) * cprodVal ρ rest

lemma cprodVal_append {M : Type*} [Field M] (ρ : UE → M) :
    ∀ l1 l2 : List (UE × Bool), cprodVal ρ (l1 ++ l2) = cprodVal ρ l1 * cprodVal ρ l2
  | [], _ => by simp [cprodVal]
  | (_, _) :: rest, l2 => by
    simp only [List.cons_append, cprodVal, cprodVal_append ρ rest l2]; ring

lemma cprodVal_map_not {M : Type*} [Field M] (ρ : UE → M) :
    ∀ l : List (UE × Bool),
      cprodVal ρ (l.map fun p ↦ (p.1, !p.2)) = (cprodVal ρ l)⁻¹
  | [] => by simp [cprodVal]
  | (nd, invp) :: rest => by
    simp only [List.map_cons, cprodVal, cprodVal_map_not ρ rest, mul_inv]
    cases invp <;> simp

lemma stripConstRoots_val {M : Type*} [Field M] [CharZero M] (x : M) (ρ : UE → M) :
    ∀ e : UE, UE.val x ρ e = cprodVal ρ (stripConstRoots e).1 * UE.val x ρ (stripConstRoots e).2
  | .x => by simp [stripConstRoots, cprodVal, UE.val]
  | .cst _ => by simp [stripConstRoots, cprodVal, UE.val]
  | .add _ _ => by simp [stripConstRoots, cprodVal, UE.val]
  | .exp _ => by simp [stripConstRoots, cprodVal, UE.val]
  | .log _ => by simp [stripConstRoots, cprodVal, UE.val]
  | .atan _ => by simp [stripConstRoots, cprodVal, UE.val]
  | .mul a b => by
    simp only [stripConstRoots, UE.val, cprodVal_append]
    rw [stripConstRoots_val x ρ a, stripConstRoots_val x ρ b]; ring
  | .neg a => by
    simp only [stripConstRoots, UE.val]
    rw [stripConstRoots_val x ρ a]; ring
  | .inv a => by
    simp only [stripConstRoots, UE.val, cprodVal_map_not]
    rw [stripConstRoots_val x ρ a, mul_inv]
  | .root k a => by
    cases a with
    | cst r =>
      simp only [stripConstRoots]
      split_ifs with hkr
      · simp [cprodVal, UE.val]
      · simp [cprodVal, UE.val]
    | _ => simp [stripConstRoots, cprodVal, UE.val]

lemma stripConstRoots_fst :
    ∀ (e : UE) (p : UE × Bool), p ∈ (stripConstRoots e).1 →
      p.1 ∈ e.nodes ∧ isConstRoot p.1 = true
  | .x, _, hp => by simp [stripConstRoots] at hp
  | .cst _, _, hp => by simp [stripConstRoots] at hp
  | .add _ _, _, hp => by simp [stripConstRoots] at hp
  | .exp _, _, hp => by simp [stripConstRoots] at hp
  | .log _, _, hp => by simp [stripConstRoots] at hp
  | .atan _, _, hp => by simp [stripConstRoots] at hp
  | .mul a b, p, hp => by
    simp only [stripConstRoots] at hp
    rcases List.mem_append.mp hp with ha | hb
    · obtain ⟨h1, h2⟩ := stripConstRoots_fst a p ha
      exact ⟨List.mem_append_left _ h1, h2⟩
    · obtain ⟨h1, h2⟩ := stripConstRoots_fst b p hb
      exact ⟨List.mem_append_right _ h1, h2⟩
  | .neg a, p, hp => by
    simp only [stripConstRoots] at hp
    exact stripConstRoots_fst a p hp
  | .inv a, p, hp => by
    simp only [stripConstRoots, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact stripConstRoots_fst a q hq
  | .root k a, p, hp => by
    cases a with
    | cst r =>
      simp only [stripConstRoots] at hp
      split_ifs at hp with hkr
      · simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨by simp [UE.nodes], by simp [isConstRoot, hkr]⟩
      · simp at hp
    | _ => simp [stripConstRoots] at hp

lemma stripConstRoots_snd_nodes :
    ∀ (e : UE) (s : UE), s ∈ (stripConstRoots e).2.nodes → s ∈ e.nodes
  | .x, _, hs => hs
  | .cst _, _, hs => hs
  | .add _ _, _, hs => hs
  | .exp _, _, hs => hs
  | .log _, _, hs => hs
  | .atan _, _, hs => hs
  | .mul a b, s, hs => by
    simp only [stripConstRoots, UE.nodes] at hs
    rcases List.mem_append.mp hs with ha | hb
    · exact List.mem_append_left _ (stripConstRoots_snd_nodes a s ha)
    · exact List.mem_append_right _ (stripConstRoots_snd_nodes b s hb)
  | .neg a, s, hs => by
    simp only [stripConstRoots, UE.nodes] at hs
    exact stripConstRoots_snd_nodes a s hs
  | .inv a, s, hs => by
    simp only [stripConstRoots, UE.nodes] at hs
    exact stripConstRoots_snd_nodes a s hs
  | .root k a, s, hs => by
    cases a with
    | cst r =>
      simp only [stripConstRoots] at hs
      split_ifs at hs with hkr
      · simp [UE.nodes] at hs
      · exact hs
    | _ => exact hs

lemma cprodVal_const {E : Type*} [Field E] [CharZero E] [Differential E]
    (x : E) (ρ : UE → E) (e : UE) (hR : Realizes x ρ e) :
    ∀ l : List (UE × Bool), (∀ p ∈ l, p.1 ∈ e.nodes ∧ isConstRoot p.1 = true) →
      cprodVal ρ l ≠ 0 ∧ (cprodVal ρ l)′ = 0
  | [], _ => ⟨one_ne_zero, Derivation.map_one_eq_zero _⟩
  | (nd, invp) :: rest, hl => by
    obtain ⟨hmem, hc⟩ := hl (nd, invp) List.mem_cons_self
    obtain ⟨hnd0, hnd'⟩ := isConstRoot_deriv x ρ e hR nd hmem hc
    obtain ⟨hr0, hr'⟩ := cprodVal_const x ρ e hR rest (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp))
    have hf0 : (if invp then (ρ nd)⁻¹ else ρ nd) ≠ 0 := by
      cases invp <;> simp [hnd0]
    have hf' : (if invp then (ρ nd)⁻¹ else ρ nd)′ = 0 := by
      cases invp
      · simpa using hnd'
      · simp only [↓reduceIte, Derivation.leibniz_inv, hnd', smul_zero]
    refine ⟨mul_ne_zero hf0 hr0, ?_⟩
    simp only [cprodVal, Derivation.leibniz, hf', hr', smul_zero, add_zero]

/-! ### Substitution plan and 2-Bool parity reader -/

/-- Plan data for `AT.arcN ac L` (`L = q + p x`, `p ≠ 0`) beside `√Rx` (`Rx = dx0 + cx x`,
`cx ≠ 0`) with affine arc shift `β + α u₀` (`α ≠ 0`). -/
structure Dat where
  ac : Bool
  L : UE
  Rx : UE
  q : ℚ
  p : ℚ
  dx0 : ℚ
  cx : ℚ
  β : ℚ
  α : ℚ
  deriving DecidableEq, Repr

def Dat.arc (d : Dat) : UE := AT.arcN d.ac d.L
def Dat.trigC (d : Dat) : UE := .root 2 (omL d.L)
def Dat.rx (d : Dat) : UE := .root 2 d.Rx
def Dat.bmid (d : Dat) : ℚ := 2 * (d.p * d.dx0 - d.q * d.cx) / d.cx
def Dat.kap (d : Dat) : ℚ := 2 * d.p / d.cx

def arcScale (ac : Bool) : ℚ := if ac then -1 / 2 else 1

/-- `T = exp z`. -/
def tExp : UE := .exp .x

/-- `T (T² + b_mid T + 1)`. -/
def radTU (d : Dat) : UE :=
  .mul tExp (.add (.mul tExp tExp) (.add (.mul (.cst d.bmid) tExp) (.cst 1)))

/-- `θ = √(T (T² + b_mid T + 1))`. -/
def thNode (d : Dat) : UE := .root 2 (radTU d)

lemma radTU_nodes (d : Dat) : ∀ s ∈ (radTU d).nodes, s = tExp := by
  intro s hs
  simpa [radTU, tExp, UE.nodes] using hs

/-- `x = (T² − 2 q T + 1) / (2 p T)`. -/
def xTU (d : Dat) : UE :=
  .mul (.cst (2 * d.p)⁻¹)
    (.mul (.add (.mul tExp tExp) (.add (.mul (.cst (-2 * d.q)) tExp) (.cst 1))) (.inv tExp))

lemma xTU_nodes (d : Dat) : ∀ s ∈ (xTU d).nodes, s = tExp := by
  intro s hs
  simpa [xTU, tExp, UE.nodes] using hs

/-- Polynomial `P(t)` evaluated on a `UE` expression `t`. -/
def polyTU (t : UE) : CPoly ℚ → UE
  | [] => .cst 0
  | c :: cs => .add (.cst c) (.mul t (polyTU t cs))

lemma polyTU_nodes (t : UE) : ∀ (pm : CPoly ℚ), ∀ s ∈ (polyTU t pm).nodes, s ∈ t.nodes
  | [], _, hs => by simp [polyTU, UE.nodes] at hs
  | c :: cs, s, hs => by
    simp only [polyTU, UE.nodes, List.nil_append] at hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact h1
    · exact polyTU_nodes t cs s h2

lemma polyTU_val {M : Type*} [Field M] [CharZero M] (z : M) (ρ' : UE → M) (t : UE) :
    ∀ pm : CPoly ℚ, UE.val z ρ' (polyTU t pm) = aeval (UE.val z ρ' t) (toPoly pm)
  | [] => by simp [polyTU, UE.val, toPoly]
  | c :: cs => by
    simp [polyTU, UE.val, polyTU_val z ρ' t cs, toPoly]

/-- `C = i · ((T² − 1) / (2 T))` (`i`-factor stripped). -/
def cTU : UE :=
  .mul (.cst (1 / 2)) (.mul (.add (.mul tExp tExp) (.cst (-1))) (.inv tExp))

lemma cTU_nodes : ∀ s ∈ cTU.nodes, s = tExp := by
  intro s hs; simpa [cTU, tExp, UE.nodes] using hs

/-- `√Rx = γ⁻¹ · (θ / T)` (`γ⁻¹`-factor stripped). -/
def rxTU (d : Dat) : UE := .mul (thNode d) (.inv tExp)

lemma rxTU_nodes (d : Dat) : ∀ s ∈ (rxTU d).nodes, s = tExp ∨ s = thNode d := by
  intro s hs
  simp only [rxTU, UE.nodes] at hs
  rcases List.mem_append.mp hs with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · exact Or.inl (radTU_nodes d s h1a)
    · exact Or.inr (List.mem_singleton.mp h1b)
  · exact Or.inl (by simpa [tExp, UE.nodes] using h2)

/-- `dx / dz = (T² − 1) / (2 p T)` (purely `ℚ`-rational in `T`). -/
def dxdzTU (d : Dat) : UE :=
  .mul (.cst (2 * d.p)⁻¹) (.mul (.add (.mul tExp tExp) (.cst (-1))) (.inv tExp))

lemma dxdzTU_nodes (d : Dat) : ∀ s ∈ (dxdzTU d).nodes, s = tExp := by
  intro s hs; simpa [dxdzTU, tExp, UE.nodes] using hs

/-- Read an affine combination `b₀ + a₀ · ρ (d.arc)` of an `.atan` arc node `arc`. -/
def arcLinOf (arc : UE) : UE → Option (ℚ × ℚ)
  | .cst c => some (c, 0)
  | .neg a => (arcLinOf arc a).map fun p ↦ (-p.1, -p.2)
  | .add a b =>
    (arcLinOf arc a).bind fun p1 ↦
      (arcLinOf arc b).map fun p2 ↦ (p1.1 + p2.1, p1.2 + p2.2)
  | .mul a b =>
    (arcLinOf arc a).bind fun p1 ↦
      (arcLinOf arc b).bind fun p2 ↦
        if p1.2 == 0 then some (p1.1 * p2.1, p1.1 * p2.2)
        else if p2.2 == 0 then some (p1.1 * p2.1, p1.2 * p2.1)
        else none
  | .inv a =>
    (arcLinOf arc a).bind fun p1 ↦
      if p1.2 == 0 && p1.1 != 0 then some (p1.1⁻¹, 0) else none
  | .atan a =>
    if UE.atan a == arc then some (0, 1) else none
  | _ => none

lemma arcLinOf_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (arc : UE) :
    ∀ (m : UE) (b0 a0 : ℚ), arcLinOf arc m = some (b0, a0) →
      UE.val x ρ m = (b0 : E) + (a0 : E) * ρ arc
  | .x, _, _, h => by simp [arcLinOf] at h
  | .root _ _, _, _, h => by simp [arcLinOf] at h
  | .exp _, _, _, h => by simp [arcLinOf] at h
  | .log _, _, _, h => by simp [arcLinOf] at h
  | .cst c, b0, a0, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp [UE.val]
  | .neg a, b0, a0, h => by
    simp only [arcLinOf] at h
    obtain ⟨⟨b1, a1⟩, ha, heq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [UE.val, arcLinOf_val x ρ arc a b1 a1 ha]
    push_cast; ring
  | .add a b, b0, a0, h => by
    simp only [arcLinOf] at h
    obtain ⟨⟨b1, a1⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨b2, a2⟩, hb, heq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [UE.val, arcLinOf_val x ρ arc a b1 a1 ha, arcLinOf_val x ρ arc b b2 a2 hb]
    push_cast; ring
  | .mul a b, b0, a0, h => by
    simp only [arcLinOf] at h
    obtain ⟨⟨b1, a1⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨b2, a2⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
    rw [UE.val, arcLinOf_val x ρ arc a b1 a1 ha, arcLinOf_val x ρ arc b b2 a2 hb]
    split_ifs at h with h1 h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have ha10 : a1 = 0 := beq_iff_eq.mp h1
      rw [ha10]; push_cast; ring
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have ha20 : a2 = 0 := beq_iff_eq.mp h2
      rw [ha20]; push_cast; ring
  | .inv a, b0, a0, h => by
    simp only [arcLinOf] at h
    obtain ⟨⟨b1, a1⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
    rw [UE.val, arcLinOf_val x ρ arc a b1 a1 ha, h1.1]
    push_cast; ring
  | .atan a, b0, a0, h => by
    simp only [arcLinOf] at h
    split_ifs at h with heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have harc : UE.atan a = arc := beq_iff_eq.mp heq
    rw [← harc]; simp [UE.val]

/-- Non-constant affine arc subexpression reader `(true, false, -(a₀ · arcScale ac) · z)`. -/
def readArcTerm (d : Dat) (m : UE) : Option (Bool × Bool × UE) :=
  (arcLinOf d.arc m).bind fun p ↦
    if p.2 != 0 && p.1 * d.α == (p.2 * arcScale d.ac) * d.β then
      some (true, false, .mul (.cst (-(p.2 * arcScale d.ac))) .x)
    else none

/-- Two-Bool parity reader `(pi, pg, u)`:
`φ (val_x m) = (if pi then i₂ else 1) · (if pg then γ⁻¹ else 1) · val_z u`. -/
def sgT (d : Dat) (m : UE) : Option (Bool × Bool × UE) :=
  match UE.polyOf m with
  | some pm => some (false, false, polyTU (xTU d) pm)
  | none =>
    match readArcTerm d m with
    | some r => some r
    | none =>
      match m with
      | .x | .cst _ | .exp _ | .log _ | .atan _ => none
      | .neg a => (sgT d a).map fun pa ↦ (pa.1, pa.2.1, .neg pa.2.2)
      | .add a b =>
        (sgT d a).bind fun pa ↦ (sgT d b).bind fun pb ↦
          if pa.1 == pb.1 && pa.2.1 == pb.2.1 then
            some (pa.1, pa.2.1, .add pa.2.2 pb.2.2)
          else none
      | .mul a b =>
        (sgT d a).bind fun pa ↦ (sgT d b).map fun pb ↦
          let sgnI : ℚ := if pa.1 && pb.1 then -1 else 1
          let sgnG : ℚ := if pa.2.1 && pb.2.1 then d.cx / (2 * d.p) else 1
          (if pa.1 then !pb.1 else pb.1, if pa.2.1 then !pb.2.1 else pb.2.1,
            .mul (.cst (sgnI * sgnG)) (.mul pa.2.2 pb.2.2))
      | .inv a =>
        (sgT d a).map fun pa ↦
          let sgnI : ℚ := if pa.1 then -1 else 1
          let sgnG : ℚ := if pa.2.1 then 2 * d.p / d.cx else 1
          (pa.1, pa.2.1, .mul (.cst (sgnI * sgnG)) (.inv pa.2.2))
      | .root k a =>
        if UE.root k a == d.trigC then some (true, false, cTU)
        else if UE.root k a == d.rx then some (false, true, rxTU d)
        else none

lemma readArcTerm_nodes (d : Dat) (m : UE) (pi pg : Bool) (u : UE)
    (h : readArcTerm d m = some (pi, pg, u)) : u.nodes = [] := by
  unfold readArcTerm at h
  obtain ⟨p0, _, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h
  obtain ⟨_, h2⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨_, rfl⟩ := Prod.mk.inj h2
  rfl

lemma sgT_nodes (d : Dat) : ∀ (m : UE) (pi pg : Bool) (u : UE),
    sgT d m = some (pi, pg, u) → ∀ s ∈ u.nodes, s = tExp ∨ s = thNode d
  | m, pi, pg, u, h, s, hs => by
    unfold sgT at h
    rcases hpm : UE.polyOf m with _ | pm
    · rw [hpm] at h
      dsimp only at h
      rcases harc : readArcTerm d m with _ | ⟨pi0, pg0, u0⟩
      · rw [harc] at h
        dsimp only at h
        cases m with
        | x | cst _ | exp _ | log _ | atan _ => simp at h
        | neg a =>
          obtain ⟨⟨pia, pga, ua⟩, ha, heq⟩ := Option.map_eq_some_iff.mp h
          dsimp only at heq
          obtain ⟨_, h2⟩ := Prod.mk.inj heq
          obtain ⟨_, rfl⟩ := Prod.mk.inj h2
          exact sgT_nodes d a pia pga ua ha s hs
        | add a b =>
          obtain ⟨⟨pia, pga, ua⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨⟨pib, pgb, ub⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
          split_ifs at h
          obtain ⟨_, h2⟩ := Prod.mk.inj (Option.some.inj h)
          obtain ⟨_, rfl⟩ := Prod.mk.inj h2
          rcases List.mem_append.mp hs with hsa | hsb
          · exact sgT_nodes d a pia pga ua ha s hsa
          · exact sgT_nodes d b pib pgb ub hb s hsb
        | mul a b =>
          obtain ⟨⟨pia, pga, ua⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨⟨pib, pgb, ub⟩, hb, heq⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨_, h2⟩ := Prod.mk.inj heq
          obtain ⟨_, rfl⟩ := Prod.mk.inj h2
          simp only [UE.nodes, List.nil_append] at hs
          rcases List.mem_append.mp hs with hsa | hsb
          · exact sgT_nodes d a pia pga ua ha s hsa
          · exact sgT_nodes d b pib pgb ub hb s hsb
        | inv a =>
          obtain ⟨⟨pia, pga, ua⟩, ha, heq⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨_, h2⟩ := Prod.mk.inj heq
          obtain ⟨_, rfl⟩ := Prod.mk.inj h2
          simp only [UE.nodes, List.nil_append] at hs
          exact sgT_nodes d a pia pga ua ha s hs
        | root k a =>
          dsimp only at h
          split_ifs at h with h1 h2
          · obtain ⟨_, h2'⟩ := Prod.mk.inj (Option.some.inj h)
            obtain ⟨_, rfl⟩ := Prod.mk.inj h2'
            exact Or.inl (cTU_nodes s hs)
          · obtain ⟨_, h2'⟩ := Prod.mk.inj (Option.some.inj h)
            obtain ⟨_, rfl⟩ := Prod.mk.inj h2'
            exact rxTU_nodes d s hs
      · rw [harc] at h
        dsimp only at h
        obtain ⟨_, h2⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨_, rfl⟩ := Prod.mk.inj h2
        rw [readArcTerm_nodes d m pi0 pg0 u0 harc] at hs
        simp at hs
    · rw [hpm] at h
      dsimp only at h
      obtain ⟨_, h2⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨_, rfl⟩ := Prod.mk.inj h2
      exact Or.inl (xTU_nodes d s (polyTU_nodes (xTU d) pm s hs))
termination_by m => sizeOf m

lemma sgT_val {E F₂ : Type*} [Field E] [CharZero E] [Field F₂] [CharZero F₂]
    (φ : E →+* F₂) (d : Dat) (x : E) (ρ : UE → E)
    (z i₂ γ u0v : F₂) (ρ' : UE → F₂)
    (hp0 : d.p ≠ 0) (hcx0 : d.cx ≠ 0) (hα0 : d.α ≠ 0)
    (hi2 : i₂ ^ 2 = -1) (hγ2 : γ ^ 2 = ((2 * d.p / d.cx : ℚ) : F₂))
    (hγ0 : γ ≠ 0)
    (hxTU : UE.val z ρ' (xTU d) = φ x)
    (hcTU : i₂ * UE.val z ρ' cTU = φ (ρ d.trigC))
    (hrxTU : γ⁻¹ * UE.val z ρ' (rxTU d) = φ (ρ d.rx))
    (harcv : φ (ρ d.arc) = (arcScale d.ac : F₂) * u0v)
    (hzdef : z = i₂ * (u0v + (d.β : F₂) / (d.α : F₂))) :
    ∀ (m : UE) (pi pg : Bool) (u : UE), sgT d m = some (pi, pg, u) →
      φ (UE.val x ρ m) = (if pi then i₂ else 1) * (if pg then γ⁻¹ else 1) * UE.val z ρ' u
  | m, pi, pg, u, h => by
    have hpF : (d.p : F₂) ≠ 0 := by exact_mod_cast hp0
    have hcxF : (d.cx : F₂) ≠ 0 := by exact_mod_cast hcx0
    have hαF : (d.α : F₂) ≠ 0 := by exact_mod_cast hα0
    have hγinv2 : γ⁻¹ ^ 2 = (d.cx : F₂) / (2 * (d.p : F₂)) := by
      rw [inv_pow, hγ2]; push_cast; field_simp [hpF, hcxF]
    unfold sgT at h
    rcases hpm : UE.polyOf m with _ | pm
    · rw [hpm] at h
      dsimp only at h
      rcases harc : readArcTerm d m with _ | ⟨pi0, pg0, u0⟩
      · rw [harc] at h
        dsimp only at h
        cases m with
        | x | cst _ | exp _ | log _ | atan _ => simp at h
        | neg a =>
          obtain ⟨⟨pia, pga, ua⟩, ha, heq⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          rw [UE.val, map_neg,
            sgT_val φ d x ρ z i₂ γ u0v ρ' hp0 hcx0 hα0 hi2 hγ2 hγ0 hxTU hcTU hrxTU harcv hzdef
              a pia pga ua ha]
          simp [UE.val]
        | add a b =>
          obtain ⟨⟨pia, pga, ua⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨⟨pib, pgb, ub⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
          split_ifs at h with hpar
          obtain ⟨rfl, h2⟩ := Prod.mk.inj (Option.some.inj h)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          simp only [Bool.and_eq_true, beq_iff_eq] at hpar
          obtain ⟨rfl, rfl⟩ := hpar
          rw [UE.val, map_add,
            sgT_val φ d x ρ z i₂ γ u0v ρ' hp0 hcx0 hα0 hi2 hγ2 hγ0 hxTU hcTU hrxTU harcv hzdef
              a pia pga ua ha,
            sgT_val φ d x ρ z i₂ γ u0v ρ' hp0 hcx0 hα0 hi2 hγ2 hγ0 hxTU hcTU hrxTU harcv hzdef
              b pia pga ub hb]
          simp only [UE.val]; ring
        | mul a b =>
          obtain ⟨⟨pia, pga, ua⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨⟨pib, pgb, ub⟩, hb, heq⟩ := Option.map_eq_some_iff.mp h
          dsimp only at heq
          obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          have iha := sgT_val φ d x ρ z i₂ γ u0v ρ' hp0 hcx0 hα0 hi2 hγ2 hγ0 hxTU hcTU hrxTU
            harcv hzdef a pia pga ua ha
          have ihb := sgT_val φ d x ρ z i₂ γ u0v ρ' hp0 hcx0 hα0 hi2 hγ2 hγ0 hxTU hcTU hrxTU
            harcv hzdef b pib pgb ub hb
          rw [UE.val, map_mul, iha, ihb]
          cases pia <;> cases pib <;> cases pga <;> cases pgb <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
              Bool.and_self, Bool.and_false, Bool.false_and, UE.val] <;>
            push_cast
          · ring
          · ring
          · ring
          · calc 1 * γ⁻¹ * UE.val z ρ' ua * (1 * γ⁻¹ * UE.val z ρ' ub)
                = γ⁻¹ ^ 2 * (UE.val z ρ' ua * UE.val z ρ' ub) := by ring
              _ = 1 * 1 * (1 * (↑d.cx / (2 * ↑d.p)) * (UE.val z ρ' ua * UE.val z ρ' ub)) := by
                rw [hγinv2]; ring
          · ring
          · ring
          · ring
          · calc 1 * γ⁻¹ * UE.val z ρ' ua * (i₂ * γ⁻¹ * UE.val z ρ' ub)
                = i₂ * γ⁻¹ ^ 2 * (UE.val z ρ' ua * UE.val z ρ' ub) := by ring
              _ = i₂ * 1 * (1 * (↑d.cx / (2 * ↑d.p)) * (UE.val z ρ' ua * UE.val z ρ' ub)) := by
                rw [hγinv2]; ring
          · ring
          · ring
          · ring
          · calc i₂ * γ⁻¹ * UE.val z ρ' ua * (1 * γ⁻¹ * UE.val z ρ' ub)
                = i₂ * γ⁻¹ ^ 2 * (UE.val z ρ' ua * UE.val z ρ' ub) := by ring
              _ = i₂ * 1 * (1 * (↑d.cx / (2 * ↑d.p)) * (UE.val z ρ' ua * UE.val z ρ' ub)) := by
                rw [hγinv2]; ring
          · calc i₂ * 1 * UE.val z ρ' ua * (i₂ * 1 * UE.val z ρ' ub)
                = i₂ ^ 2 * (UE.val z ρ' ua * UE.val z ρ' ub) := by ring
              _ = 1 * 1 * (-1 * 1 * (UE.val z ρ' ua * UE.val z ρ' ub)) := by
                rw [hi2]; ring
          · calc i₂ * 1 * UE.val z ρ' ua * (i₂ * γ⁻¹ * UE.val z ρ' ub)
                = i₂ ^ 2 * γ⁻¹ * (UE.val z ρ' ua * UE.val z ρ' ub) := by ring
              _ = 1 * γ⁻¹ * (-1 * 1 * (UE.val z ρ' ua * UE.val z ρ' ub)) := by
                rw [hi2]; ring
          · calc i₂ * γ⁻¹ * UE.val z ρ' ua * (i₂ * 1 * UE.val z ρ' ub)
                = i₂ ^ 2 * γ⁻¹ * (UE.val z ρ' ua * UE.val z ρ' ub) := by ring
              _ = 1 * γ⁻¹ * (-1 * 1 * (UE.val z ρ' ua * UE.val z ρ' ub)) := by
                rw [hi2]; ring
          · calc i₂ * γ⁻¹ * UE.val z ρ' ua * (i₂ * γ⁻¹ * UE.val z ρ' ub)
                = i₂ ^ 2 * γ⁻¹ ^ 2 * (UE.val z ρ' ua * UE.val z ρ' ub) := by ring
              _ = 1 * 1 * (-1 * (↑d.cx / (2 * ↑d.p)) * (UE.val z ρ' ua * UE.val z ρ' ub)) := by
                rw [hi2, hγinv2]; ring
        | inv a =>
          obtain ⟨⟨pia, pga, ua⟩, ha, heq⟩ := Option.map_eq_some_iff.mp h
          dsimp only at heq
          obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          have iha := sgT_val φ d x ρ z i₂ γ u0v ρ' hp0 hcx0 hα0 hi2 hγ2 hγ0 hxTU hcTU hrxTU
            harcv hzdef a pia pga ua ha
          have hiinv : i₂⁻¹ = -i₂ := inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, hi2]; ring)
          have hγeq : (γ⁻¹)⁻¹ = (2 * (d.p : F₂) / (d.cx : F₂)) * γ⁻¹ := by
            rw [inv_inv]
            calc γ = γ ^ 2 * γ⁻¹ := by rw [sq, mul_inv_cancel_right₀ hγ0]
              _ = (2 * (d.p : F₂) / (d.cx : F₂)) * γ⁻¹ := by rw [hγ2]; push_cast; rfl
          simp only [UE.val, map_inv₀, iha]
          cases pia <;> cases pga <;>
            simp only [Bool.false_eq_true, ↓reduceIte, mul_inv, inv_one] <;>
            push_cast
          · ring
          · rw [hγeq]; ring
          · rw [hiinv]; ring
          · rw [hiinv, hγeq]; ring
        | root k a =>
          dsimp only at h
          split_ifs at h with h1 h2
          · obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Option.some.inj h)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
            have heqC : UE.root k a = d.trigC := beq_iff_eq.mp h1
            simp only [↓reduceIte, Bool.false_eq_true, mul_one, hcTU]
            rw [← heqC]; rfl
          · obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Option.some.inj h)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
            have heqR : UE.root k a = d.rx := beq_iff_eq.mp h2
            simp only [↓reduceIte, Bool.false_eq_true, one_mul, hrxTU]
            rw [← heqR]; rfl
      · rw [harc] at h
        dsimp only at h
        obtain ⟨rfl, h2⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        unfold readArcTerm at harc
        obtain ⟨⟨b0, a0⟩, hlin, hif⟩ := Option.bind_eq_some_iff.mp harc
        split_ifs at hif with hcond
        obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Option.some.inj hif)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
        have hrel : (b0 : F₂) * (d.α : F₂) =
            ((a0 * arcScale d.ac : ℚ) : F₂) * (d.β : F₂) := by
          exact_mod_cast hcond.2
        have hb0eq : (b0 : F₂) = ((a0 * arcScale d.ac : ℚ) : F₂) * (d.β : F₂) / (d.α : F₂) := by
          field_simp [hαF]; exact hrel
        rw [arcLinOf_val x ρ d.arc m b0 a0 hlin]
        simp only [map_add, map_mul, map_ratCast, harcv, ↓reduceIte, Bool.false_eq_true, mul_one,
          UE.val, hzdef]
        have hmul : (a0 : F₂) * ((arcScale d.ac : F₂) * u0v) =
            ((a0 * arcScale d.ac : ℚ) : F₂) * u0v := by push_cast; ring
        rw [hmul, hb0eq]
        push_cast
        calc (a0 : F₂) * (arcScale d.ac : F₂) * (d.β : F₂) / (d.α : F₂) +
              (a0 : F₂) * (arcScale d.ac : F₂) * u0v
            = (a0 : F₂) * (arcScale d.ac : F₂) * (u0v + (d.β : F₂) / (d.α : F₂)) := by ring
          _ = -(i₂ ^ 2) * ((a0 : F₂) * (arcScale d.ac : F₂) *
                (u0v + (d.β : F₂) / (d.α : F₂))) := by rw [hi2]; ring
          _ = i₂ * (-((a0 : F₂) * (arcScale d.ac : F₂)) *
                (i₂ * (u0v + (d.β : F₂) / (d.α : F₂)))) := by ring
    · rw [hpm] at h
      dsimp only at h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, polyTU_val z ρ' (xTU d) pm, hxTU]
      rw [UE.polyOf_val x ρ m pm hpm]
      have := Polynomial.hom_eval₂ (toPoly pm) (algebraMap ℚ E) φ x
      have hcompQ : φ.comp (algebraMap ℚ E) = algebraMap ℚ F₂ := Subsingleton.elim _ _
      rw [hcompQ] at this
      simpa [Biquad.P, aeval_def] using this
termination_by m => sizeOf m

/-! ### Padded `UE`, candidate discovery, and soundness -/

/-- Validity checks on a plan `d` for `e`. -/
def ok (d : Dat) (e : UE) : Bool :=
  decide (AT.linOf d.L = some (d.q, d.p)) &&
    decide (AT.linOf d.Rx = some (d.dx0, d.cx)) &&
    decide (d.p ≠ 0) && decide (d.cx ≠ 0) && decide (d.α ≠ 0) &&
    decide (d.arc ∈ e.nodes) && decide (d.trigC ∈ e.nodes) && decide (d.rx ∈ e.nodes) &&
    e.nodes.all (fun nd ↦ decide (nd = d.arc ∨ nd = d.trigC ∨ nd = d.rx) || isConstRoot nd)

/-- Padded `UE` in `z`, `T = exp z`, and `θ = thNode d`. -/
def mkNewE (d : Dat) (u : UE) : UE :=
  .add (.mul (dxdzTU d) u) (.mul (.cst 0) (.add tExp (thNode d)))

lemma mkNewE_nodes (d : Dat) (u : UE)
    (hu : ∀ s ∈ u.nodes, s = tExp ∨ s = thNode d) :
    ∀ s ∈ (mkNewE d u).nodes, s = tExp ∨ s = thNode d := by
  intro s hs
  unfold mkNewE at hs
  rcases List.mem_append.mp hs with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · exact Or.inl (dxdzTU_nodes d s h1a)
    · exact hu s h1b
  · simp only [UE.nodes, List.nil_append] at h2
    rcases List.mem_append.mp h2 with h2a | h2b
    · exact Or.inl (by simpa [tExp, UE.nodes] using h2a)
    · rcases List.mem_append.mp h2b with h2ba | h2bb
      · exact Or.inl (radTU_nodes d s h2ba)
      · exact Or.inr (List.mem_singleton.mp h2bb)

lemma mem_mkNewE_tExp (d : Dat) (u : UE) : tExp ∈ (mkNewE d u).nodes := by
  unfold mkNewE
  refine List.mem_append_right _ ?_
  simp [tExp, UE.nodes]

lemma mem_mkNewE_thNode (d : Dat) (u : UE) : thNode d ∈ (mkNewE d u).nodes := by
  unfold mkNewE
  refine List.mem_append_right _ ?_
  simp [thNode, UE.nodes]

/-- Collect all subexpressions of `m` (for discovering affine shifts `β + α u₀`). -/
def subExprs : UE → List UE
  | .x => [.x]
  | .cst c => [.cst c]
  | .neg a => .neg a :: subExprs a
  | .inv a => .inv a :: subExprs a
  | .exp a => .exp a :: subExprs a
  | .log a => .log a :: subExprs a
  | .atan a => .atan a :: subExprs a
  | .root k a => .root k a :: subExprs a
  | .add a b => .add a b :: (subExprs a ++ subExprs b)
  | .mul a b => .mul a b :: (subExprs a ++ subExprs b)

/-- Discover candidate plans `Dat` from `e`. -/
def cands (e : UE) : List Dat :=
  let eb := (stripConstRoots e).2
  let ns := eb.nodes.eraseDups
  let subs := (subExprs eb).eraseDups
  ns.flatMap fun n1 ↦
    let arcOpts : List (Bool × UE) :=
      match n1 with
      | .atan (.mul (.root 2 _) (.inv (.add (.cst 1) L))) =>
        if n1 == AT.arcN true L then [(true, L)] else []
      | .atan (.mul L (.inv (.root 2 _))) =>
        if n1 == AT.arcN false L then [(false, L)] else []
      | _ => []
    arcOpts.flatMap fun (ac, L) ↦
      match AT.linOf L with
      | some (q, p) =>
        if p == 0 then [] else
        let shifts : List (ℚ × ℚ) :=
          ((subs.filterMap fun sub ↦
            match arcLinOf (AT.arcN ac L) sub with
            | some (b0, a0) =>
              if a0 != 0 then some (b0, a0 * arcScale ac) else none
            | none => none) ++ [(0, 1)]).eraseDups
        ns.flatMap fun n2 ↦
          match n2 with
          | .root 2 Rx =>
            if n2 == .root 2 (omL L) then []
            else
              match AT.linOf Rx with
              | some (dx0, cx) =>
                if cx == 0 then []
                else shifts.map fun (β, α) ↦
                  { ac := ac, L := L, Rx := Rx, q := q, p := p,
                    dx0 := dx0, cx := cx, β := β, α := α }
              | none => []
          | _ => []
      | none => []

/-- Run a `UOK` decider `D` after the `acos` / `asin` + linear-radical substitution. -/
def acosRadD (D : UE → Option Bool) (e : UE) : Option Bool :=
  let eb := (stripConstRoots e).2
  (cands e).findSome? fun d ↦
    if ok d e then
      match sgT d eb with
      | some (_, _, u) => D (mkNewE d u)
      | none => none
    else none

set_option maxHeartbeats 800000 in
-- two quadratic constant extensions, derivation rescaling, and intermediate-field generation
/-- **Core soundness theorem for `acos` / `asin` beside a linear square root**: if `ok d e = true`,
`sgT d (stripConstRoots e).2 = some (pi, pg, u)`, and `D (mkNewE d u) = some ans` for a `UOK`
decider `D`, then `ans = true ↔ HasElementaryIntegral (val e)`. -/
theorem acosRadCore_spec {D : UE → Option Bool} (hD : UOK D) (d : Dat) (e : UE)
    (pi pg : Bool) (u : UE) (ans : Bool)
    (hok : ok d e = true) (hs : sgT d (stripConstRoots e).2 = some (pi, pg, u))
    (h : D (mkNewE d u) = some ans)
    (Kc E : Type) [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E]
    [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0)
    (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  -- Step 1: Unpack `ok d e`
  unfold ok at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlinL, hlinR⟩, hp0⟩, hcx0⟩, hα0⟩, harc_mem⟩, htrig_mem⟩, hrx_mem⟩, hnodes⟩ := hok
  have hpE : (d.p : E) ≠ 0 := by exact_mod_cast hp0
  have hLE : UE.val x ρ d.L = (d.q : E) + (d.p : E) * x := AT.linOf_val x ρ d.L d.q d.p hlinL
  have hRxE : UE.val x ρ d.Rx = (d.dx0 : E) + (d.cx : E) * x :=
    AT.linOf_val x ρ d.Rx d.dx0 d.cx hlinR
  -- Step 2: `L_E`, `C_E = √(1 - L_E²)`, `u₀ = val (AT.arcU d.ac d.L)` and their derivatives in `E`
  set LE : E := UE.val x ρ d.L with hLEdef
  set CE : E := ρ d.trigC with hCEdef
  have hLE' : LE′ = (d.p : E) := by
    rw [hLE, map_add, Derivation.leibniz, hx,
      Differential.deriv_ratCast_L d.q, Differential.deriv_ratCast_L d.p]
    simp [smul_eq_mul]
  have hCE2 : CE ^ 2 = 1 - LE ^ 2 := by
    have h1 := hR.1 2 (omL d.L) htrig_mem
    simpa [CE, Dat.trigC, omL, UE.val, sq, sub_eq_add_neg, hLEdef] using h1
  have hCE0 : CE ≠ 0 := by
    intro h0
    have h1 : LE * LE = 1 := by rw [h0] at hCE2; linear_combination hCE2
    have h2 : (LE * LE)′ = 0 := by rw [h1, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, hLE'] at h2
    simp only [smul_eq_mul] at h2
    have h3 : (2 * (d.p : E)) * LE = 0 := by linear_combination h2
    have h4 : LE = 0 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero two_ne_zero hpE)
    rw [h4, zero_mul] at h1
    exact zero_ne_one h1
  have hCE' : CE′ = -(LE * (d.p : E)) / CE := by
    have h2 := congrArg (fun w : E ↦ w′) hCE2
    simp only [sq, Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hLE', smul_eq_mul] at h2
    field_simp [hCE0]
    linear_combination h2 / 2
  set u0E : E := UE.val x ρ (AT.arcU d.ac d.L) with hu0Edef
  have hu0E' : u0E′ = (d.p : E) / CE := by
    cases h_ac : d.ac
    · have harc_eq : d.arc = asinN d.L := by simp [Dat.arc, AT.arcN, h_ac]
      have hasin : UE.atan (.mul d.L (.inv (.root 2 (omL d.L)))) ∈ e.nodes := by
        simpa [harc_eq, asinN] using harc_mem
      have hatan : u0E′ = (LE * CE⁻¹)′ / (1 + (LE * CE⁻¹) ^ 2) := by
        have h1 := (hR.2.2.2.1 (.mul d.L (.inv (.root 2 (omL d.L)))) hasin).1
        simpa [hu0Edef, h_ac, AT.arcU, asinN, UE.val, hLEdef, hCEdef, Dat.trigC] using h1
      have h1w : 1 + (LE * CE⁻¹) ^ 2 = (CE ^ 2)⁻¹ := by
        field_simp [hCE0]; linear_combination hCE2
      have hw' : (LE * CE⁻¹)′ = (d.p : E) / CE ^ 3 := by
        rw [Derivation.leibniz, Derivation.leibniz_inv, hLE', hCE']
        simp only [smul_eq_mul]; field_simp [hCE0]; linear_combination hCE2
      rw [hatan, hw', h1w]; field_simp [hCE0]
    · have harc_eq : d.arc = AT.acosN d.L := by simp [Dat.arc, AT.arcN, h_ac]
      have hacos : UE.atan (.mul (.root 2 (omL d.L)) (.inv (.add (.cst 1) d.L))) ∈ e.nodes := by
        simpa [harc_eq, AT.acosN] using harc_mem
      have h1pL : 1 + LE ≠ 0 := by
        intro h0
        have h2 : (1 + LE)′ = 0 := by rw [h0, map_zero]
        rw [map_add, Derivation.map_one_eq_zero, zero_add, hLE'] at h2
        exact hpE h2
      set N0 : E := ρ (AT.acosN d.L) with hN0
      have hu0_N0 : u0E = -2 * N0 := by
        simp [hu0Edef, h_ac, AT.arcU, AT.acosN, UE.val, hN0]
      have hatan : N0′ = (CE * (1 + LE)⁻¹)′ / (1 + (CE * (1 + LE)⁻¹) ^ 2) := by
        have h1 := (hR.2.2.2.1 (.mul (.root 2 (omL d.L)) (.inv (.add (.cst 1) d.L))) hacos).1
        simpa [hN0, AT.acosN, UE.val, hLEdef, hCEdef, Dat.trigC] using h1
      have h1w : 1 + (CE * (1 + LE)⁻¹) ^ 2 = 2 * (1 + LE)⁻¹ := by
        field_simp [h1pL]; linear_combination hCE2
      have hw' : (CE * (1 + LE)⁻¹)′ = -((d.p : E) / (CE * (1 + LE))) := by
        rw [Derivation.leibniz, Derivation.leibniz_inv, hCE', map_add, Derivation.map_one_eq_zero,
          zero_add, hLE']
        simp only [smul_eq_mul]; field_simp [hCE0, h1pL]; linear_combination -hCE2
      have hm2' : (-2 : E)′ = 0 := by
        simpa using (Differential.deriv_ratCast_L (-2) : ((-2 : ℚ) : E)′ = 0)
      rw [hu0_N0, Derivation.leibniz, hatan, hw', h1w, hm2']
      simp only [smul_eq_mul, mul_zero, add_zero]
      field_simp [hCE0, h1pL]
  have harcE : ρ d.arc = (arcScale d.ac : E) * u0E := by
    cases h_ac : d.ac <;>
      simp only [Dat.arc, AT.arcN, AT.arcU, AT.acosN, asinN, arcScale, hu0Edef, h_ac, ↓reduceIte,
        Bool.false_eq_true, UE.val] <;>
      push_cast <;> ring
  have hrxE2 : ρ d.rx ^ 2 = (d.dx0 : E) + (d.cx : E) * x := by
    rw [Dat.rx, hR.1 2 d.Rx hrx_mem, hRxE]
  -- Step 3: Build `F₁ = E(i)` (`i² = -1`) and `F₂ = F₁(γ)` (`γ² = 2 p / cx`)
  have hkap0 : d.kap ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hp0) hcx0
  obtain ⟨F₁, _, dF₁, _, _, _, hel₁, i₁, hi1_2, hi1_0, hi1', hgenF₁⟩ :=
    ext_const_sq Kc E (-1) (by norm_num)
  obtain ⟨F₂, _, dF₂, _, _, _, hel₂, γ, hγ2, hγ0, hγ', hgenF₂⟩ :=
    ext_const_sq E F₁ d.kap hkap0
  let φ₁ : E →+* F₁ := algebraMap E F₁
  let φ₂ : F₁ →+* F₂ := algebraMap F₁ F₂
  let φ : E →+* F₂ := φ₂.comp φ₁
  have hφd : ∀ w : E, (φ w)′ = φ (w′) := fun w ↦ by
    change (algebraMap F₁ F₂ (algebraMap E F₁ w))′ = _
    rw [deriv_algebraMap, deriv_algebraMap]; rfl
  set i₂ : F₂ := φ₂ i₁ with hi₂def
  have hi2 : i₂ ^ 2 = -1 := by
    rw [hi₂def, ← map_pow, hi1_2]; simp
  have hi2_0 : i₂ ≠ 0 := (map_ne_zero_iff φ₂ φ₂.injective).mpr hi1_0
  have hi2' : i₂′ = 0 := by
    change (algebraMap F₁ F₂ i₁)′ = 0
    rw [deriv_algebraMap, hi1', map_zero]
  -- Step 4: Variables `Lv, Cv, u0v, rxv, z, T, θ` in `F₂`
  have hpF : (d.p : F₂) ≠ 0 := by exact_mod_cast hp0
  have hcxF : (d.cx : F₂) ≠ 0 := by exact_mod_cast hcx0
  have hαF : (d.α : F₂) ≠ 0 := by exact_mod_cast hα0
  set Lv : F₂ := φ LE with hLvdef
  set Cv : F₂ := φ CE with hCvdef
  set u0v : F₂ := φ u0E with hu0vdef
  set rxv : F₂ := φ (ρ d.rx) with hrxvdef
  have hCv0 : Cv ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hCE0
  have hLv_x : Lv = (d.q : F₂) + (d.p : F₂) * φ x := by
    rw [hLvdef, hLE]; simp [map_ratCast]
  have hLC2 : Lv ^ 2 + Cv ^ 2 = 1 := by
    have h1 : φ (CE ^ 2 + LE ^ 2) = φ 1 := congrArg φ (by linear_combination hCE2)
    simpa [hLvdef, hCvdef, add_comm] using h1
  have hLv' : Lv′ = (d.p : F₂) := by rw [hLvdef, hφd, hLE', map_ratCast]
  have hCv' : Cv′ = -(Lv * (d.p : F₂)) / Cv := by
    rw [hCvdef, hφd, hCE']; simp [hLvdef, map_ratCast]
  have hu0v' : u0v′ = (d.p : F₂) / Cv := by
    rw [hu0vdef, hφd, hu0E']; simp [hCvdef, map_ratCast]
  have harcv : φ (ρ d.arc) = (arcScale d.ac : F₂) * u0v := by
    rw [harcE, map_mul, map_ratCast, hu0vdef]
  have hrxv2 : rxv ^ 2 = (d.dx0 : F₂) + (d.cx : F₂) * φ x := by
    have h1 := congrArg φ hrxE2
    simpa [hrxvdef, map_ratCast] using h1
  set z : F₂ := i₂ * (u0v + (d.β : F₂) / (d.α : F₂)) with hzdef
  set T : F₂ := Lv - i₂ * Cv with hTdef
  have hTTinv : T * (Lv + i₂ * Cv) = 1 := by
    rw [hTdef]
    calc (Lv - i₂ * Cv) * (Lv + i₂ * Cv) = Lv ^ 2 - i₂ ^ 2 * Cv ^ 2 := by ring
      _ = Lv ^ 2 + Cv ^ 2 := by rw [hi2]; ring
      _ = 1 := hLC2
  have hT0 : T ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hTTinv, h0, zero_mul])
  have hTinv : T⁻¹ = Lv + i₂ * Cv := inv_eq_of_mul_eq_one_right hTTinv
  have hTpT : T + T⁻¹ = 2 * Lv := by rw [hTdef, hTinv]; ring
  have hTmT : T - T⁻¹ = -(2 * i₂ * Cv) := by rw [hTdef, hTinv]; ring
  have hLv_T : (T ^ 2 + 1) / (2 * T) = Lv := by
    have h1 : T ^ 2 + 1 = T * (T + T⁻¹) := by rw [mul_add, mul_inv_cancel₀ hT0]; ring
    rw [h1, hTpT]; field_simp [hT0]
  have hCv_T : i₂ * ((T ^ 2 - 1) / (2 * T)) = Cv := by
    have h1 : T ^ 2 - 1 = T * (T - T⁻¹) := by rw [mul_sub, mul_inv_cancel₀ hT0]; ring
    rw [h1, hTmT]; field_simp [hT0]; rw [hi2]; ring
  have hx_T : ((2 * (d.p : F₂))⁻¹) * ((T ^ 2 + (-2 * (d.q : F₂) * T + 1)) * T⁻¹) = φ x := by
    have h1 : φ x = ((d.p : F₂)⁻¹) * (Lv - (d.q : F₂)) := by
      rw [hLv_x]; field_simp [hpF]; ring
    rw [h1, ← hLv_T]; field_simp [hpF, hT0]; ring
  set θ : F₂ := γ * T * rxv with hθdef
  have hθ2 : θ ^ 2 = T * (T ^ 2 + ((d.bmid : F₂) * T + 1)) := by
    have hx_sub : φ x = (T ^ 2 - 2 * (d.q : F₂) * T + 1) / (2 * (d.p : F₂) * T) := by
      rw [← hx_T]; field_simp [hpF, hT0]; ring
    have hkap_eq : γ ^ 2 = 2 * (d.p : F₂) / (d.cx : F₂) := by
      rw [hγ2, Dat.kap]; push_cast; rfl
    have hbmid_eq : (d.bmid : F₂) =
        2 * ((d.p : F₂) * (d.dx0 : F₂) - (d.q : F₂) * (d.cx : F₂)) / (d.cx : F₂) := by
      rw [Dat.bmid]; push_cast; rfl
    rw [hθdef, mul_pow, mul_pow, hkap_eq, hrxv2, hx_sub, hbmid_eq]
    field_simp [hpF, hcxF, hT0]; ring
  -- Step 5: Rescaled derivation `rescale dF₂ ψ` (`ψ = -(i₂ * Cv / p)`)
  have hz' : z′ = i₂ * (d.p : F₂) / Cv := by
    have hsh' : ((d.β : F₂) / (d.α : F₂))′ = 0 := by
      have : ((d.β / d.α : ℚ) : F₂)′ = 0 := Differential.deriv_ratCast_L (d.β / d.α)
      simpa using this
    rw [hzdef, Derivation.leibniz, hi2', map_add, hu0v', hsh']
    simp only [smul_eq_mul, mul_zero, add_zero]; ring
  have hT' : T′ = z′ * T := by
    rw [hTdef, map_sub, hLv', Derivation.leibniz, hi2', hCv', hz']
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp [hCv0]
    calc Cv - -(i₂ * Lv) = i₂ * Lv - (-1) * Cv := by ring
      _ = i₂ * (Lv - i₂ * Cv) := by rw [← hi2]; ring
  set ψ : F₂ := -(i₂ * Cv / (d.p : F₂)) with hψdef
  have hψ0 : ψ ≠ 0 := by
    rw [hψdef]; exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hi2_0 hCv0) hpF)
  have hd₂ : ∀ w : F₂, (rescale dF₂ ψ).deriv w = ψ * w′ := fun _ ↦ rfl
  have hdz : (rescale dF₂ ψ).deriv z = 1 := by
    rw [hd₂, hψdef, hz']; field_simp [hpF, hCv0]; rw [hi2]; ring
  have hdT : (rescale dF₂ ψ).deriv T = (rescale dF₂ ψ).deriv z * T := by
    rw [hdz, one_mul, hd₂, hT', ← mul_assoc, ← hd₂, hdz, one_mul]
  -- Step 6: Realization of `eT = mkNewE d u` in `(F₂, rescale dF₂ ψ)`
  set eT := mkNewE d u with heTdef
  set ρ' : UE → F₂ := fun nd ↦
    if nd = tExp then T else if nd = thNode d then θ else 0 with hρ'def
  have htne : tExp ≠ thNode d := by simp [tExp, thNode]
  have hρT : ρ' tExp = T := by simp [hρ'def]
  have hρθ : ρ' (thNode d) = θ := by simp [hρ'def, htne.symm]
  have hvT : UE.val z ρ' tExp = T := hρT
  have hvθ : UE.val z ρ' (thNode d) = θ := hρθ
  have hxTU_v : UE.val z ρ' (xTU d) = φ x := by
    simp only [xTU, UE.val, hvT]; push_cast
    rw [← sq]; exact hx_T
  have hcTU_v : i₂ * UE.val z ρ' cTU = Cv := by
    simp only [cTU, UE.val, hvT]; push_cast
    rw [← hCv_T]; field_simp [hT0]; ring
  have hrxTU_v : γ⁻¹ * UE.val z ρ' (rxTU d) = rxv := by
    simp only [rxTU, UE.val, hvθ, hvT, hθdef]
    field_simp [hγ0, hT0]
  have hdxdz_v : UE.val z ρ' (dxdzTU d) = ψ := by
    simp only [dxdzTU, UE.val, hvT]; push_cast
    rw [hψdef, ← hCv_T]; field_simp [hpF, hT0]; rw [hi2]; ring
  have hγ2_eq : γ ^ 2 = ((2 * d.p / d.cx : ℚ) : F₂) := by rw [hγ2, Dat.kap]
  have hu_val := sgT_val φ d x ρ z i₂ γ u0v ρ' hp0 hcx0 hα0 hi2 hγ2_eq hγ0
    hxTU_v hcTU_v hrxTU_v harcv hzdef (stripConstRoots e).2 pi pg u hs
  obtain ⟨hcprod0, hcprod'⟩ := cprodVal_const x ρ e hR (stripConstRoots e).1
    (stripConstRoots_fst e)
  set cF : F₂ := φ (cprodVal ρ (stripConstRoots e).1) with hcFdef
  have hcF0 : cF ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hcprod0
  have hcF' : cF′ = 0 := by rw [hcFdef, hφd, hcprod', map_zero]
  set κc : F₂ := cF * (if pi then i₂ else 1) * (if pg then γ⁻¹ else 1) with hκcdef
  have hκc0 : κc ≠ 0 := by
    rw [hκcdef]
    refine mul_ne_zero (mul_ne_zero hcF0 ?_) ?_
    · cases pi <;> simp [hi2_0]
    · cases pg <;> simp [hγ0]
  have hκc_d0 : κc′ = 0 := by
    have hpi' : (if pi then i₂ else 1)′ = 0 := by cases pi <;> simp [hi2']
    have hpg' : (if pg then γ⁻¹ else 1)′ = 0 := by
      cases pg
      · simp
      · simp only [↓reduceIte, Derivation.leibniz_inv, hγ', smul_zero]
    rw [hκcdef, Derivation.leibniz, Derivation.leibniz, hcF', hpi', hpg']
    simp
  have heT_val : κc * UE.val z ρ' eT = ψ * φ (UE.val x ρ e) := by
    have hcore : UE.val z ρ' eT = UE.val z ρ' (dxdzTU d) * UE.val z ρ' u := by
      simp [heTdef, mkNewE, UE.val]
    rw [hcore, hdxdz_v, stripConstRoots_val x ρ e, map_mul, ← hcFdef, hu_val, hκcdef]
    ring
  have hReT : @UE.Realizes F₂ _ _ (rescale dF₂ ψ) z ρ' eT := by
    have hnd := mkNewE_nodes d u (sgT_nodes d (stripConstRoots e).2 pi pg u hs)
    refine ⟨fun k a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun q hn _ _ _ ↦ ?_⟩
    · rcases hnd _ hn with h1 | h1
      · simp [tExp] at h1
      · simp only [thNode, UE.root.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rw [show UE.root 2 (radTU d) = thNode d from rfl, hρθ]
        simp only [radTU, UE.val, hvT, Rat.cast_one]
        rw [hθ2]; ring
    · rcases hnd _ hn with h1 | h1
      · simp only [tExp, UE.exp.injEq] at h1
        subst h1
        rw [show UE.exp .x = tExp from rfl, hρT]
        exact ⟨hdT, hT0⟩
      · simp [thNode] at h1
    · rcases hnd _ hn with h1 | h1 <;> simp [tExp, thNode] at h1
    · rcases hnd _ hn with h1 | h1 <;> simp [tExp, thNode] at h1
    · rcases hnd _ hn with h1 | h1 <;> simp [tExp, thNode] at h1
  -- Step 7: Constants subfield `sfK₂` and `UE.Gen` for `(F₂, rescale dF₂ ψ)`
  let sfK₂ : Subfield F₂ :=
    { carrier := {c : F₂ | (rescale dF₂ ψ).deriv c = 0}
      mul_mem' := fun {a b} ha hb ↦ by
        change ψ * (a * b)′ = 0
        have ha' : a′ = 0 := (mul_eq_zero.mp ha).resolve_left hψ0
        have hb' : b′ = 0 := (mul_eq_zero.mp hb).resolve_left hψ0
        rw [Derivation.leibniz, ha', hb']; simp
      one_mem' := by change ψ * (1 : F₂)′ = 0; simp
      add_mem' := fun {a b} ha hb ↦ by
        change ψ * (a + b)′ = 0
        have ha' : a′ = 0 := (mul_eq_zero.mp ha).resolve_left hψ0
        have hb' : b′ = 0 := (mul_eq_zero.mp hb).resolve_left hψ0
        rw [map_add, ha', hb']; simp
      zero_mem' := by change ψ * (0 : F₂)′ = 0; simp
      neg_mem' := fun {a} ha ↦ by
        change ψ * (-a)′ = 0
        have ha' : a′ = 0 := (mul_eq_zero.mp ha).resolve_left hψ0
        rw [map_neg, ha']; simp
      inv_mem' := fun {a} ha ↦ by
        change ψ * (a⁻¹)′ = 0
        have ha' : a′ = 0 := (mul_eq_zero.mp ha).resolve_left hψ0
        rw [Derivation.leibniz_inv, ha']; simp }
  let dK₂ : Differential sfK₂ := ⟨0⟩
  have hDA₂ : @DifferentialAlgebra sfK₂ F₂ _ _ _ dK₂ (rescale dF₂ ψ) :=
    @DifferentialAlgebra.mk sfK₂ F₂ _ _ _ dK₂ (rescale dF₂ ψ) (fun c ↦ c.2)
  have hCK₂ : ∀ c : sfK₂, dK₂.deriv c = 0 := fun _ ↦ rfl
  have hCZ₂ : CharZero sfK₂ := inferInstance
  have hconst₂ : ∀ w : F₂, (rescale dF₂ ψ).deriv w = 0 → w ∈ Set.range (algebraMap sfK₂ F₂) :=
    fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩
  have hGeT : @UE.Gen F₂ _ sfK₂ _ _ z ρ' eT := by
    intro w
    set M := adjoin sfK₂ (insert z (ρ' '' {s | s ∈ eT.nodes}))
    have hcM : ∀ c : F₂, c′ = 0 → c ∈ M := fun c hc ↦
      M.algebraMap_mem ⟨c, by change ψ * c′ = 0; rw [hc, mul_zero]⟩
    have hratM : ∀ r : ℚ, (r : F₂) ∈ M := fun r ↦ hcM _ (Differential.deriv_ratCast_L r)
    have hiM : i₂ ∈ M := hcM i₂ hi2'
    have hγM : γ ∈ M := hcM γ hγ'
    have hzM : z ∈ M := subset_adjoin _ _ (Or.inl rfl)
    have hTM : T ∈ M := by
      rw [← hρT]; exact subset_adjoin _ _ (Or.inr ⟨tExp, mem_mkNewE_tExp d u, rfl⟩)
    have hθM : θ ∈ M := by
      rw [← hρθ]; exact subset_adjoin _ _ (Or.inr ⟨thNode d, mem_mkNewE_thNode d u, rfl⟩)
    have hu0M : u0v ∈ M := by
      have : u0v = z * i₂⁻¹ - (d.β : F₂) * (d.α : F₂)⁻¹ := by
        rw [hzdef]; field_simp [hi2_0, hαF]; ring
      rw [this]
      exact sub_mem (mul_mem hzM (inv_mem hiM))
        (mul_mem (hratM d.β) (inv_mem (hratM d.α)))
    have harcM : φ (ρ d.arc) ∈ M := by
      rw [harcv]; exact mul_mem (hratM (arcScale d.ac)) hu0M
    have hCvM : Cv ∈ M := by
      rw [← hCv_T]
      exact mul_mem hiM (div_mem (sub_mem (pow_mem hTM 2) (one_mem M))
        (mul_mem (ofNat_mem M 2) hTM))
    have hrxM : rxv ∈ M := by
      have : rxv = γ⁻¹ * (θ * T⁻¹) := by rw [hθdef]; field_simp [hγ0, hT0]
      rw [this]; exact mul_mem (inv_mem hγM) (mul_mem hθM (inv_mem hTM))
    have hxM : φ x ∈ M := by
      rw [← hx_T]
      have hm2q : (-2 * (d.q : F₂)) ∈ M := by
        simpa using hratM (-2 * d.q)
      exact mul_mem (inv_mem (mul_mem (ofNat_mem M 2) (hratM d.p)))
        (mul_mem (add_mem (pow_mem hTM 2)
          (add_mem (mul_mem hm2q hTM) (one_mem M)))
          (inv_mem hTM))
    let M₀ : IntermediateField Kc E :=
      (M.toSubfield.comap φ).toIntermediateField fun c ↦ by
        change φ (algebraMap Kc E c) ∈ M
        exact hcM _ (by rw [hφd, deriv_algebraMap, hC c, map_zero, map_zero])
    have hEM : ∀ v : E, φ v ∈ M := by
      intro v
      have hle : adjoin Kc (insert x (ρ '' {t | t ∈ e.nodes})) ≤ M₀ := by
        rw [adjoin_le_iff]
        rintro v (rfl | ⟨nd, hnd, rfl⟩)
        · exact hxM
        · rcases hnodes nd hnd with (rfl | rfl | rfl) | hcr
          · exact harcM
          · exact hCvM
          · exact hrxM
          · obtain ⟨_, hnd'⟩ := isConstRoot_deriv x ρ e hR nd hnd hcr
            exact hcM (φ (ρ nd)) (by rw [hφd, hnd', map_zero])
      exact hle (hG v)
    let M₁ : IntermediateField (constants F₁) F₁ :=
      (M.toSubfield.comap φ₂).toIntermediateField fun c ↦ by
        change φ₂ c.1 ∈ M
        exact hcM (φ₂ c.1) (by
          change (algebraMap F₁ F₂ c.1)′ = 0
          rw [deriv_algebraMap, c.2, map_zero])
    have hF₁M : ∀ v : F₁, φ₂ v ∈ M := by
      intro v
      have hle₁ : adjoin (constants F₁) (Set.range φ₁) ≤ M₁ := by
        rw [adjoin_le_iff]
        rintro v ⟨u_e, rfl⟩
        exact hEM u_e
      exact hle₁ (hgenF₁ v)
    have hle₂ : adjoin (constants F₂) (Set.range φ₂) ≤
        M.toSubfield.toIntermediateField (fun c ↦ hcM c.1 c.2) := by
      rw [adjoin_le_iff]
      rintro v ⟨u_1, rfl⟩
      exact hF₁M u_1
    exact hle₂ (hgenF₂ w)
  -- Step 8: Transfer decision from `(F₂, rescale dF₂ ψ)` back to `(F₂, dF₂)`, `F₁`, and `E`
  have key :=
    @hD eT ans h sfK₂ F₂ _ _ _ dK₂ (rescale dF₂ ψ) hDA₂ hCZ₂ _ hCK₂ hconst₂ z ρ' hdz hReT hGeT
  have hφ_eq : φ₂ (φ₁ (UE.val x ρ e)) = φ (UE.val x ρ e) := rfl
  rw [key, ← hasElementaryIntegral_elementary_iff hel₁ (UE.val x ρ e),
    ← hasElementaryIntegral_elementary_iff hel₂ (φ₁ (UE.val x ρ e)), hφ_eq,
    ← hasElementaryIntegral_rescale_iff dF₂ ψ (φ (UE.val x ρ e)) hψ0]
  have hκc' : (rescale dF₂ ψ).deriv κc = 0 := by
    change ψ * κc′ = 0; rw [hκc_d0, mul_zero]
  have hκcinv' : (rescale dF₂ ψ).deriv κc⁻¹ = 0 := by
    change ψ * (κc⁻¹)′ = 0
    rw [Derivation.leibniz_inv, hκc_d0]; simp
  rw [← heT_val]
  constructor
  · intro h1
    exact @HasElementaryIntegral.const_mul F₂ _ (rescale dF₂ ψ) _ h1 κc hκc'
  · intro h1
    have h2 := @HasElementaryIntegral.const_mul F₂ _ (rescale dF₂ ψ) _ h1 κc⁻¹ hκcinv'
    rwa [← mul_assoc, inv_mul_cancel₀ hκc0, one_mul] at h2

/-- **`acosRadD` is a `UOK` decider** for every `UOK` decider `D`. -/
theorem acosRadD_ok {D : UE → Option Bool} (hD : UOK D) : UOK (acosRadD D) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold acosRadD at h
  obtain ⟨d, _, hd⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hd with hok
  rcases hs : sgT d (stripConstRoots e).2 with _ | ⟨pi, pg, u⟩
  · rw [hs] at hd; cases hd
  rw [hs] at hd
  exact acosRadCore_spec hD d e pi pg u ans hok hs hd Kc E hC hconst x ρ hx hR hG

/-- Combined square-root-over-exponential `UE` decider after the `acos` / `asin` + linear-radical
substitution: `uDecideKRBr`, `uDecideSQ`, `uDecideBr .x`, `uDecideSP`, and `uDecideS`. -/
def acosRadUD (search : UE → (α : Type) → (UCert → Option α) → Option α) : UE → Option Bool :=
  fun e ↦
    ((((uDecideKRBr e).orElse fun _ ↦ uDecideSQ e).orElse fun _ ↦ uDecideBr .x e).orElse fun _ ↦
      uDecideSP e).orElse fun _ ↦ uDecideS (search e) e

theorem acosRadUD_ok (search : UE → (α : Type) → (UCert → Option α) → Option α) :
    UOK (acosRadUD search) := by
  have hsq : UOK uDecideSQ :=
    fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideSQ_spec e ans h hC hc x ρ hx hR hG
  have hbr : UOK (uDecideBr .x) :=
    fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideBr_spec .x e ans h hC hc x ρ hx hR hG
  have hsp : UOK uDecideSP :=
    fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideSP_spec e ans h hC hc x ρ hx hR hG
  have hs : UOK (fun e ↦ uDecideS (search e) e) :=
    fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideS_spec (search e) e ans h hC hc x ρ hx hR hG
  exact UOK.orElse (UOK.orElse (UOK.orElse (UOK.orElse uDecideKRBr_ok hsq) hbr) hsp) hs

/-- **The `acos L` / `asin L` + linear-radical decider** (`r504` and generalizations). -/
def acosRadDecide (search : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) :
    Option Bool :=
  acosRadD (acosRadUD search) e

/-- **`acosRadDecide` is unconditionally correct** (`UOK` and `uDecideS_spec` shape). -/
theorem acosRadDecide_ok (search : UE → (α : Type) → (UCert → Option α) → Option α) :
    UOK (acosRadDecide search) :=
  acosRadD_ok (acosRadUD_ok search)

theorem acosRadDecide_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (e : UE) (ans : Bool) (h : acosRadDecide search e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  acosRadDecide_ok search e ans h Kc E hC hconst x ρ hx hR hG

end ACR

end Uni
