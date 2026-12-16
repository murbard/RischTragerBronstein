import RischTragerBronstein.Mixed.UnifiedAsinTPD
import RischTragerBronstein.Mixed.UnifiedAsinLogM
import RischTragerBronstein.Mixed.UnifiedAsinQR
import RischTragerBronstein.Mixed.UnifiedAsinMG
import RischTragerBronstein.Mixed.UnifiedRexNZ

/-!
# `acos` read exactly, and decided in its former reading

`rtb` reads `acos z` as `2 atan(√(1 − z²)/(1 + z))`, equal to `acos z` on `(−1, 1]` (a131; the
former reading `atan(√(1 − z²)/z)` is `acos z − π` for `z < 0`, so the antiderivatives printed
from it were wrong there). Some deciders tuned to the former shape (`asnTP3`, `asnMG`, `LG.lgBM`,
`QR.qrB`) decide the integrand in that shape; the two shapes have the same derivative.

* `acF` (untrusted): every subterm `2 atan(√(1 − z²)/(1 + z))` written `atan(√(1 − z²)/z)`;
* `acB`: the way back, structural except at the arctangents `atan(√(1 − z²)/z)`, which become
  `2 atan(√(1 − z²)/(1 + z))`;
* `acOK`: `acB (acF e) = e`, every node of `acF e` sent by `acB` to a node of `e` (or of the
  form above, its parts unchanged by `acB` and nodes of `e`), every node of `e` reached;
* `acRead_core`: then the nodes of `acF e`, with the values `ρ' n = val ρ (acB n)`, realize
  `acF e`, generate the same field, and `acF e` has the value of `e`: in a realization, the
  derivative of `2 atan(Y/(1 + Z))` is that of `atan(Y/Z)` when `Y² = 1 − Z²` (`ac_deriv`);
* `acRd D`: `D` on `acF e`; `acRd_ok`: correct for every correct `D`; and the deciders wrapped
  (`asnTP3A_spec`, `asnMGA_spec`, `exDecideA_spec`, `rexDecideA_spec`, `rexDecideNA_spec`; under `RealBranch` for the plan of the former
  reading, `acBr_spec`: `lgBMA_spec`, `qrBA_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace AC

open UE

/-- `1 − z²`. -/
def omZ (z : UE) : UE := .add (.cst 1) (.neg (.mul z z))

/-- `z` when `a = √(1 − z²) · z⁻¹` (the argument of the former reading). -/
def oldArg? : UE → Option UE
  | .mul (.root 2 r) (.inv z) => if r = omZ z then some z else none
  | _ => none

/-- `2 atan(√(1 − z²)/(1 + z))`. -/
def newT (z : UE) : UE := .mul (.cst 2) (.atan (.mul (.root 2 (omZ z)) (.inv (.add (.cst 1) z))))

/-- `atan(√(1 − z²)/z)`. -/
def oldT (z : UE) : UE := .atan (.mul (.root 2 (omZ z)) (.inv z))

/-- **The way back**: structural, except `atan(√(1 − z²)/z) ↦ 2 atan(√(1 − z²)/(1 + z))`. -/
def acB : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (acB a) (acB b)
  | .mul a b => .mul (acB a) (acB b)
  | .neg a => .neg (acB a)
  | .inv a => .inv (acB a)
  | .root n a => .root n (acB a)
  | .exp a => .exp (acB a)
  | .log a => .log (acB a)
  | .atan a =>
    match oldArg? a with
    | some z => newT z
    | none => .atan (acB a)

/-- `z` when `t = 2 atan(√(1 − z²)/(1 + z))`. -/
def newArg? (t : UE) : Option UE :=
  match t with
  | .mul (.cst c) (.atan (.mul (.root 2 r) (.inv (.add (.cst o) z)))) =>
    if c = 2 ∧ o = 1 ∧ r = omZ z then some z else none
  | _ => none

/-- **The former reading** (untrusted): every `2 atan(√(1 − z²)/(1 + z))` written
`atan(√(1 − z²)/z)`. -/
def acF : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (acF a) (acF b)
  | .mul a b =>
    match newArg? (.mul a b) with
    | some z => oldT z
    | none => .mul (acF a) (acF b)
  | .neg a => .neg (acF a)
  | .inv a => .inv (acF a)
  | .root n a => .root n (acF a)
  | .exp a => .exp (acF a)
  | .log a => .log (acF a)
  | .atan a => .atan (acF a)

/-- The node `n'` of the former reading is an arctangent `atan(√(1 − z²)/z)` with `acB z = z`,
and `√(1 − z²)`, `atan(√(1 − z²)/(1 + z))` are nodes of `e`. -/
def specOK (e n' : UE) : Bool :=
  match n' with
  | .atan a =>
    match oldArg? a with
    | some z => decide (acB z = z) && decide (UE.root 2 (omZ z) ∈ e.nodes) &&
        decide (UE.atan (.mul (.root 2 (omZ z)) (.inv (.add (.cst 1) z))) ∈ e.nodes)
    | none => false
  | _ => false

/-- **The checks**: `acB` gives `e` back; every node of `e'` is sent to a node of `e` or is an
arctangent of the former reading; every node of `e` is reached. -/
def acOK (e' e : UE) : Bool :=
  decide (acB e' = e) &&
    e'.nodes.all (fun n' ↦ specOK e n' || decide (acB n' ∈ e.nodes)) &&
    e.nodes.all (fun n ↦ e'.nodes.any (fun n' ↦ decide (acB n' = n) ||
      decide (acB n' = .mul (.cst 2) n)))

/-! ### The values -/

section Sem

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

lemma val_acB : ∀ a : UE, val x (fun n ↦ val x ρ (acB n)) a = val x ρ (acB a)
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by simp only [UE.val, acB, val_acB a, val_acB b]
  | .mul a b => by simp only [UE.val, acB, val_acB a, val_acB b]
  | .neg a => by simp only [UE.val, acB, val_acB a]
  | .inv a => by simp only [UE.val, acB, val_acB a]
  | .root _ _ => rfl
  | .exp _ => rfl
  | .log _ => rfl
  | .atan _ => rfl

lemma oldArg?_eq {a z : UE} (h : oldArg? a = some z) : a = .mul (.root 2 (omZ z)) (.inv z) := by
  unfold oldArg? at h
  split at h
  · split_ifs at h with hr
    obtain rfl := Option.some.inj h
    rw [hr]
  · cases h

end Sem

/-- A product is not a node. -/
lemma mul_nmem : ∀ (m a b : UE), UE.mul a b ∉ m.nodes
  | .x, _, _ => by simp [nodes]
  | .cst _, _, _ => by simp [nodes]
  | .add c d, a, b => by
    simp only [nodes, List.mem_append, not_or]; exact ⟨mul_nmem c a b, mul_nmem d a b⟩
  | .mul c d, a, b => by
    simp only [nodes, List.mem_append, not_or]; exact ⟨mul_nmem c a b, mul_nmem d a b⟩
  | .neg c, a, b => by simpa only [nodes] using mul_nmem c a b
  | .inv c, a, b => by simpa only [nodes] using mul_nmem c a b
  | .root k c, a, b => by
    simp only [nodes, List.mem_append, List.mem_singleton, not_or]
    exact ⟨mul_nmem c a b, by simp⟩
  | .exp c, a, b => by
    simp only [nodes, List.mem_append, List.mem_singleton, not_or]
    exact ⟨mul_nmem c a b, by simp⟩
  | .log c, a, b => by
    simp only [nodes, List.mem_append, List.mem_singleton, not_or]
    exact ⟨mul_nmem c a b, by simp⟩
  | .atan c, a, b => by
    simp only [nodes, List.mem_append, List.mem_singleton, not_or]
    exact ⟨mul_nmem c a b, by simp⟩

lemma deriv_ratCast_A {M : Type*} [Field M] [CharZero M] [Differential M] (q : ℚ) :
    ((q : M))′ = 0 := by
  have hd : ((q.den : ℤ) : M) ≠ 0 := by exact_mod_cast q.den_nz
  have e : (q : M) * ((q.den : ℤ) : M) = ((q.num : ℤ) : M) := by
    rw [← Rat.cast_intCast, ← Rat.cast_intCast, ← Rat.cast_mul]
    congr 1
    exact_mod_cast Rat.mul_den_eq_num q
  have := congrArg (fun z : M ↦ z′) e
  simp only [Derivation.leibniz, Derivation.map_intCast, smul_eq_mul, mul_zero, zero_add] at this
  exact (mul_eq_zero.mp this).resolve_left hd

/-- **The derivative**: with `Y² = 1 − Z²`, `2 atan(Y/(1 + Z))` and `atan(Y/Z)` have the same
derivative. -/
lemma ac_deriv {M : Type*} [Field M] [CharZero M] [Differential M] (Y Z T : M)
    (hY : Y ^ 2 = 1 - Z * Z)
    (hT : T′ = (Y * (1 + Z)⁻¹)′ / (1 + (Y * (1 + Z)⁻¹) ^ 2)) :
    (2 * T)′ = (Y * Z⁻¹)′ / (1 + (Y * Z⁻¹) ^ 2) ∧ 1 + (Y * Z⁻¹) ^ 2 ≠ 0 := by
  have hYd : Y * Y′ = -(Z * Z′) := by
    have := congrArg (fun z : M ↦ z′) hY
    simp only [pow_two, Derivation.leibniz, smul_eq_mul, map_sub, Derivation.map_one_eq_zero]
      at this
    linear_combination this / 2
  have h2T : (2 * T)′ = 2 * T′ := by rw [two_mul, two_mul, map_add]
  rw [h2T, hT]
  by_cases hZ : Z = 0
  · subst hZ
    have hY1 : Y * Y = 1 := by rw [← pow_two, hY]; ring
    have hY0 : Y ≠ 0 := by rintro rfl; simp at hY1
    have hYd0 : Y′ = 0 := by
      have : Y * Y′ = 0 := by rw [hYd]; simp
      exact (mul_eq_zero.mp this).resolve_left hY0
    simp [hYd0]
  by_cases h1 : 1 + Z = 0
  · have hZ1 : Z = -1 := by linear_combination h1
    have hY0 : Y = 0 := by
      have : Y ^ 2 = 0 := by rw [hY, hZ1]; ring
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    subst hY0
    simp
  have hden : 1 + (Y * Z⁻¹) ^ 2 = (Z * Z)⁻¹ := by
    field_simp
    linear_combination hY
  have hden1 : 1 + (Y * (1 + Z)⁻¹) ^ 2 = 2 * (1 + Z)⁻¹ := by
    field_simp
    linear_combination hY
  refine ⟨?_, by rw [hden]; exact inv_ne_zero (mul_ne_zero hZ hZ)⟩
  rw [hden, hden1]
  simp only [Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, map_add,
    Derivation.map_one_eq_zero, zero_add]
  field_simp
  linear_combination Y * hYd - Y′ * hY

/-! ### The reading -/

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
/-- **The former reading is realized**, with the same field and the same value. -/
theorem acRead_core (e' e : UE) (hok : acOK e' e = true)
    (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    Realizes x (fun n ↦ val x ρ (acB n)) e' ∧
      Gen Kc x (fun n ↦ val x ρ (acB n)) e' ∧
      val x (fun n ↦ val x ρ (acB n)) e' = val x ρ e := by
  simp only [acOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.any_eq_true] at hok
  obtain ⟨⟨hinv, hfwd⟩, hback⟩ := hok
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
  set ρ' : UE → E := fun n ↦ val x ρ (acB n) with hρ'
  have hV : ∀ a, val x ρ' a = val x ρ (acB a) := val_acB x ρ
  -- a non-special node of `e'` is sent to a node of `e`
  have hnode : ∀ n', n' ∈ e'.nodes → specOK e n' = false → acB n' ∈ e.nodes := by
    intro n' hn' hs
    rcases hfwd n' hn' with h | h
    · rw [hs] at h; cases h
    · exact h
  refine ⟨⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
    fun c hn hc P hP ↦ ?_⟩, fun z ↦ ?_, ?_⟩
  · have h := hnode _ hn (by simp [specOK])
    show val x ρ (acB (.root k a)) ^ k = _
    rw [hV a]
    exact hRr k _ h
  · have h := hnode _ hn (by simp [specOK])
    show (val x ρ (acB (.exp a)))′ = (val x ρ' a)′ * val x ρ (acB (.exp a)) ∧
      val x ρ (acB (.exp a)) ≠ 0
    rw [hV a]
    exact hRe _ h
  · have h := hnode _ hn (by simp [specOK])
    show (val x ρ (acB (.log a)))′ = (val x ρ' a)′ / val x ρ' a ∧ val x ρ' a ≠ 0
    rw [hV a]
    exact hRl _ h
  · show (val x ρ (acB (.atan a)))′ = (val x ρ' a)′ / (1 + val x ρ' a ^ 2) ∧
      1 + val x ρ' a ^ 2 ≠ 0
    rw [hV a]
    cases hs : specOK e (.atan a)
    · have h := hnode _ hn hs
      have e2 : acB (.atan a) = .atan (acB a) := by
        cases ho : oldArg? a with
        | none => simp [acB, ho]
        | some z =>
          exfalso
          have : acB (.atan a) = newT z := by simp [acB, ho]
          rw [this] at h
          exact mul_nmem e _ _ h
      rw [e2] at h ⊢
      exact hRa _ h
    · simp only [specOK] at hs
      cases ho : oldArg? a with
      | none => rw [ho] at hs; cases hs
      | some z =>
        rw [ho] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨⟨hz, hr⟩, hN⟩ := hs
        have ha := oldArg?_eq ho
        have hBa : acB (.atan a) = newT z := by simp [acB, ho]
        have hBa' : acB a = a := by
          rw [ha]; simp [acB, omZ, hz]
        rw [hBa, hBa', ha]
        obtain ⟨hd, -⟩ := hRa _ hN
        have hy := hRr 2 _ hr
        simp only [UE.val, newT, omZ, Rat.cast_one, Rat.cast_ofNat] at hd hy ⊢
        exact ac_deriv _ _ _ (by rw [hy]; ring) hd
  · have h := hnode _ hn (by simp [specOK])
    exact hRt c (by simpa [acB] using h) hc P hP
  · have key : adjoin Kc (insert x (ρ '' {t | t ∈ e.nodes})) ≤
        adjoin Kc (insert x (ρ' '' {t | t ∈ e'.nodes})) := by
      rw [adjoin_le_iff]
      intro w hw
      rcases hw with rfl | ⟨n, hn, rfl⟩
      · exact subset_adjoin Kc _ (Set.mem_insert _ _)
      · obtain ⟨n', hn', hb⟩ := hback n hn
        have hm : ρ' n' ∈ adjoin Kc (insert x (ρ' '' {t | t ∈ e'.nodes})) :=
          subset_adjoin Kc _ (Or.inr ⟨n', hn', rfl⟩)
        rcases hb with hb | hb
        · have : ρ' n' = ρ n := by
            show val x ρ (acB n') = ρ n
            rw [hb]
            exact val_of_node x ρ e n hn
          rw [← this]
          exact hm
        · have h2 : ρ' n' = 2 * ρ n := by
            show val x ρ (acB n') = _
            rw [hb]
            simp [UE.val, val_of_node x ρ e n hn]
          have : ρ n = ρ' n' / 2 := by rw [h2]; ring
          rw [this]
          exact div_mem hm (by
            rw [← map_ofNat (algebraMap Kc E) 2]; exact IntermediateField.algebraMap_mem _ _)
    exact key (hG z)
  · rw [hV e', hinv]

/-- **A decider on the former reading of `acos`**. -/
def acRd (D : UE → Option Bool) (e : UE) : Option Bool :=
  if acF e ≠ e ∧ acOK (acF e) e = true then D (acF e) else none

/-- **`acRd` is correct** for every correct `D`. -/
theorem acRd_ok (D : UE → Option Bool) (hD : UOK D) : UOK (acRd D) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold acRd at h
  split_ifs at h with hok
  obtain ⟨hR', hG', hval⟩ := acRead_core (Kc := K) (acF e) e hok.2 x ρ hR hG
  have key := hD (acF e) ans h K F hC hconst x _ hx hR' hG'
  rw [hval] at key
  exact key

/-- The gate of a decider, on the former reading. -/
def acGate (g : UE → Bool) (e : UE) : Bool := g (acF e)

end AC

open AC UE

/-- **`asnTP3` on the former reading of `acos`** (`acos(x) acos(2x)`). -/
def asnTP3A (D0 : UE → Option Bool) (e : UE) : Option Bool := acRd (asnTP3 D0) e

theorem asnTP3A_spec (search : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : asnTP3A (fun g ↦ uDecideS (search g) g) e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  acRd_ok _ (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
    asnTP3S_spec search e₀ ans' h' hC' hc' x' ρ' hx' hR' hG') e ans h _ _ hC hconst x ρ hx hR hG

/-- **`asnMG` on the former reading of `acos`** (`acos(√x) acos(x)/x`). -/
def asnMGA (e : UE) : Option Bool := acRd asnMG e

theorem asnMGA_spec (e : UE) (ans : Bool) (h : asnMGA e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  acRd_ok _ (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
    asnMG_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG') e ans h _ _ hC hconst x ρ hx hR hG

/-- **`exDecide` on the former reading of `acos`** (its ansatz is quick on that shape). -/
def exDecideA (e : UE) : Option Bool := acRd exDecide e

theorem exDecideA_spec (e : UE) (ans : Bool) (h : exDecideA e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  acRd_ok _ (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ _ _ x' ρ' hx' hR' _ ↦
    exDecide_spec e₀ ans' h' x' ρ' hx' hR') e ans h _ _ hC hconst x ρ hx hR hG

/-- **`rexDecide` on the former reading of `acos`**. -/
def rexDecideA (e : UE) : Option Bool := acRd rexDecide e

theorem rexDecideA_spec (e : UE) (ans : Bool) (h : rexDecideA e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  acRd_ok _ (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ _ _ x' ρ' hx' hR' _ ↦
    rexDecide_spec e₀ ans' h' x' ρ' hx' hR') e ans h _ _ hC hconst x ρ hx hR hG

/-- **`rexDecideN` on the former reading of `acos`**. -/
def rexDecideNA (e : UE) : Option Bool := acRd rexDecideN e

theorem rexDecideNA_spec (e : UE) (ans : Bool) (h : rexDecideNA e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  acRd_ok _ (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ _ _ x' ρ' hx' hR' _ ↦
    rexDecideN_spec e₀ ans' h' x' ρ' hx' hR') e ans h _ _ hC hconst x ρ hx hR hG

/-- **A decider under `RealBranch` on the former reading**: the plan of `brFind` on the former
reading, its root and its term unchanged by `acB`, then `brRun D`; or `D` alone. -/
def acBr (D : UE → Option Bool) (e : UE) : Option Bool :=
  acRd (fun e' ↦ match brFind e' with
    | some pl =>
      if acB (.root pl.n pl.a) = .root pl.n pl.a ∧ acB pl.term = pl.term then brRun D pl e'
      else none
    | none => D e') e

/-- **`acBr` is correct** for a correct `D`, under `RealBranch` for the plan of `brFind` on the
former reading (the same root and term, with the values of the input). -/
theorem acBr_spec (D : UE → Option Bool) (hD : UOK D) (e : UE) (ans : Bool) (h : acBr D e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB1 : ∀ pl, brFind (acF e) = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold acBr acRd at h
  split_ifs at h with hok
  obtain ⟨hR', hG', hval⟩ := acRead_core (Kc := K') (acF e) e hok.2 x ρ hR hG
  rw [← hval]
  simp only at h
  split at h
  next pl hpl =>
    split_ifs at h with hpl2
    have hB' : RealBranch x (fun n ↦ UE.val x ρ (acB n)) pl := by
      unfold RealBranch
      show UE.val x ρ (acB (.root pl.n pl.a)) = _
      rw [val_acB x ρ pl.term, hpl2.1, hpl2.2]
      exact hB1 pl hpl
    exact brRun_spec _ hD pl (acF e) ans h hC hconst x _ hx hR' hG' hB'
  next => exact hD (acF e) ans h K' F' hC hconst x _ hx hR' hG'

namespace LG

/-- **`lgBM` on the former reading of `acos`** (`log(acos(x/4))/…`). -/
def lgBMA (e : UE) : Option Bool := acBr (lgSplit acDM₁) e

theorem lgBMA_spec (e : UE) (ans : Bool) (h : lgBMA e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB1 : ∀ pl, brFind (acF e) = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  acBr_spec _ (lgSplit_ok acDM₁ acDM₁_ok) e ans h hC hconst x ρ hx hR hG hB1

end LG

namespace QR

/-- **`qrB` on the former reading of `acos`** (`(acos x + log(x + 2))/(acos(x)² + acos(x/2)²)`). -/
def qrBA (e : UE) : Option Bool := acBr qrD₁ e

theorem qrBA_spec (e : UE) (ans : Bool) (h : qrBA e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB1 : ∀ pl, brFind (acF e) = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  acBr_spec _ qrD₁_ok e ans h hC hconst x ρ hx hR hG hB1

end QR

end Uni
