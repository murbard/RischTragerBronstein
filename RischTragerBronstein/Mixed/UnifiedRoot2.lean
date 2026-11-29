import RischTragerBronstein.Mixed.UnifiedRepl

/-!
# Two radicals of one radicand with coprime orders

`r₁ = root(a, j₁)`, `r₂ = root(a, j₂)`, `gcd(j₁, j₂) = 1`, `a` a non-zero polynomial: with
`c j₁ + d j₂ = 1`, `w = r₁ᵈ r₂ᶜ` satisfies `w^{j₂} = r₁`, `w^{j₁} = r₂`, `w^{j₁ j₂} = a`, and
generates the same field over `ℚ(x)`. The expression with `r₁ ↦ w^{j₂}`, `r₂ ↦ w^{j₁}` has one
radical `root(a, j₁ j₂)`, and its decision by `uDecideS` is the decision for the original
expression (`uDecideR2_spec`): `√x/(1 + ∛x)`, `√(x³+1) ∛(x³+1)`, `∛x + ⁴√x`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- `root(a, j₁) ↦ wᵐ²`, `root(a, j₂) ↦ wᵐ¹` with `w = root(a, j₁ j₂)`; no other node. -/
def r2Sig (j₁ j₂ : ℕ) (a : UE) : UE → Option UE
  | .x => some .x
  | .cst q => some (.cst q)
  | .add u v => (r2Sig j₁ j₂ a u).bind fun u' ↦ (r2Sig j₁ j₂ a v).map fun v' ↦ .add u' v'
  | .mul u v => (r2Sig j₁ j₂ a u).bind fun u' ↦ (r2Sig j₁ j₂ a v).map fun v' ↦ .mul u' v'
  | .neg u => (r2Sig j₁ j₂ a u).map .neg
  | .inv u => (r2Sig j₁ j₂ a u).map .inv
  | .root n b =>
    if n = j₁ ∧ b = a then some (pw (.root (j₁ * j₂) a) j₂)
    else if n = j₂ ∧ b = a then some (pw (.root (j₁ * j₂) a) j₁)
    else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

lemma polyOf_nodes : ∀ (a : UE) (p : CPoly ℚ), polyOf a = some p → a.nodes = []
  | .x, _, _ => rfl
  | .cst _, _, _ => rfl
  | .add u v, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, -⟩ := Option.bind_eq_some_iff.mp h
    simp [nodes, polyOf_nodes u p₁ h₁, polyOf_nodes v p₂ h₂]
  | .mul u v, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, -⟩ := Option.bind_eq_some_iff.mp h
    simp [nodes, polyOf_nodes u p₁ h₁, polyOf_nodes v p₂ h₂]
  | .neg u, p, h => by
    obtain ⟨p₁, h₁, -⟩ := Option.bind_eq_some_iff.mp h
    simp [nodes, polyOf_nodes u p₁ h₁]
  | .inv _, _, h => by cases h
  | .root _ _, _, h => by cases h
  | .exp _, _, h => by cases h
  | .log _, _, h => by cases h
  | .atan _, _, h => by cases h

section Val

variable {E : Type*} [Field E] (x : E) (ρ ρ' : UE → E) (j₁ j₂ : ℕ) (a : UE) (w : E)

lemma r2Sig_val (hw₁ : w ^ j₂ = ρ (.root j₁ a)) (hw₂ : w ^ j₁ = ρ (.root j₂ a))
    (hρ' : ρ' (.root (j₁ * j₂) a) = w) :
    ∀ (m m' : UE), r2Sig j₁ j₂ a m = some m' → UE.val x ρ' m' = UE.val x ρ m
  | .x, m', h => by obtain rfl := Option.some.inj h; rfl
  | .cst q, m', h => by obtain rfl := Option.some.inj h; rfl
  | .add u v, m', h => by
    simp only [r2Sig] at h
    obtain ⟨u', hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v', hv, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, r2Sig_val hw₁ hw₂ hρ' u u' hu, r2Sig_val hw₁ hw₂ hρ' v v' hv]
  | .mul u v, m', h => by
    simp only [r2Sig] at h
    obtain ⟨u', hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v', hv, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, r2Sig_val hw₁ hw₂ hρ' u u' hu, r2Sig_val hw₁ hw₂ hρ' v v' hv]
  | .neg u, m', h => by
    simp only [r2Sig] at h
    obtain ⟨u', hu, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, r2Sig_val hw₁ hw₂ hρ' u u' hu]
  | .inv u, m', h => by
    simp only [r2Sig] at h
    obtain ⟨u', hu, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, r2Sig_val hw₁ hw₂ hρ' u u' hu]
  | .root n b, m', h => by
    simp only [r2Sig] at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      obtain ⟨rfl, rfl⟩ := h1
      rw [val_pw]
      show ρ' (.root (n * j₂) b) ^ j₂ = _
      rw [hρ', hw₁]
      rfl
    · obtain rfl := Option.some.inj h
      obtain ⟨rfl, rfl⟩ := h2
      rw [val_pw]
      show ρ' (.root (j₁ * n) b) ^ j₁ = _
      rw [hρ', hw₂]
      rfl
  | .exp _, m', h => by simp [r2Sig] at h
  | .log _, m', h => by simp [r2Sig] at h
  | .atan _, m', h => by simp [r2Sig] at h

end Val

/-- **Two radicals `root(a, j₁)`, `root(a, j₂)` with `c j₁ + d j₂ = 1`**, read as powers of
`root(a, j₁ j₂)`, decided by `uDecideS`. -/
def uDecideR2 (search : (α : Type) → (UCert → Option α) → Option α) (j₁ j₂ : ℕ) (c d : ℤ)
    (a e : UE) : Option Bool :=
  (polyOf a).bind fun p ↦
    (r2Sig j₁ j₂ a e).bind fun e' ↦
      if decide (c * j₁ + d * j₂ = 1) && decide (0 < j₁) && decide (0 < j₂) && !CPoly.isZero p &&
          e.nodes.all (fun n ↦ decide (n = .root j₁ a) || decide (n = .root j₂ a)) &&
          decide (UE.root j₁ a ∈ e.nodes) && decide (UE.root j₂ a ∈ e.nodes) &&
          e'.nodes.all (fun n ↦ decide (n = .root (j₁ * j₂) a)) &&
          decide (UE.root (j₁ * j₂) a ∈ e'.nodes) then
        uDecideS search e'
      else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the powers of the two radicals
/-- **`uDecideR2` is correct**, for every search. -/
theorem uDecideR2_spec (search : (α : Type) → (UCert → Option α) → Option α) (j₁ j₂ : ℕ)
    (c d : ℤ) (a e : UE) (ans : Bool) (h : uDecideR2 search j₁ j₂ c d a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideR2 at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    Bool.or_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcd, hj₁⟩, hj₂⟩, hp0⟩, hen⟩, hm₁⟩, hm₂⟩, he'n⟩, hmem⟩ := hchk
  have ha0 : a.nodes = [] := polyOf_nodes a p hp
  obtain ⟨A, hA⟩ : ∃ A : E, A = UE.val x ρ a := ⟨_, rfl⟩
  have hAP : A = P x p := by rw [hA]; exact polyOf_val x ρ a p hp
  have hA0 : A ≠ 0 := by rw [hAP]; exact P_ne_zero hC x hx p hp0
  obtain ⟨r₁, hr₁⟩ : ∃ r : E, r = ρ (.root j₁ a) := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r : E, r = ρ (.root j₂ a) := ⟨_, rfl⟩
  have h₁ : r₁ ^ j₁ = A := by rw [hr₁, hA]; exact hR.1 j₁ a hm₁
  have h₂ : r₂ ^ j₂ = A := by rw [hr₂, hA]; exact hR.1 j₂ a hm₂
  have hr₁0 : r₁ ≠ 0 := fun h0 ↦ hA0 (by rw [← h₁, h0, zero_pow (Nat.pos_iff_ne_zero.mp hj₁)])
  have hr₂0 : r₂ ≠ 0 := fun h0 ↦ hA0 (by rw [← h₂, h0, zero_pow (Nat.pos_iff_ne_zero.mp hj₂)])
  obtain ⟨w, hw⟩ : ∃ w : E, w = r₁ ^ d * r₂ ^ c := ⟨_, rfl⟩
  have z₁ : r₁ ^ ((j₁ : ℤ)) = A := by rw [zpow_natCast, h₁]
  have z₂ : r₂ ^ ((j₂ : ℤ)) = A := by rw [zpow_natCast, h₂]
  have hw₁ : w ^ j₂ = r₁ := by
    rw [hw, mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    have e1 : d * (j₂ : ℤ) = 1 - c * j₁ := by linarith
    have e2 : r₁ ^ (1 - c * (j₁ : ℤ)) = r₁ * (A ^ c)⁻¹ := by
      rw [zpow_sub₀ hr₁0, zpow_one, mul_comm c, zpow_mul, z₁, div_eq_mul_inv]
    have e3 : r₂ ^ (c * (j₂ : ℤ)) = A ^ c := by rw [mul_comm, zpow_mul, z₂]
    rw [e1, e2, e3, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero c hA0), mul_one]
  have hw₂ : w ^ j₁ = r₂ := by
    rw [hw, mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    have e1 : c * (j₁ : ℤ) = 1 - d * j₂ := by linarith
    have e2 : r₂ ^ (1 - d * (j₂ : ℤ)) = r₂ * (A ^ d)⁻¹ := by
      rw [zpow_sub₀ hr₂0, zpow_one, mul_comm d, zpow_mul, z₂, div_eq_mul_inv]
    have e3 : r₁ ^ (d * (j₁ : ℤ)) = A ^ d := by rw [mul_comm, zpow_mul, z₁]
    rw [e1, e2, e3, mul_comm (A ^ d), mul_assoc, inv_mul_cancel₀ (zpow_ne_zero d hA0), mul_one]
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = fun _ ↦ w := ⟨_, rfl⟩
  have hval : UE.val x ρ' e' = UE.val x ρ e :=
    r2Sig_val x ρ ρ' j₁ j₂ a w (by rw [hw₁, hr₁]) (by rw [hw₂, hr₂]) (by rw [hρ']) e e' he'
  have hvala : UE.val x ρ' a = A := by
    rw [hA]
    exact val_congr x ρ' ρ a (by rw [ha0]; intro n hn; cases hn)
  have hR' : Realizes x ρ' e' := by
    refine ⟨fun k b hn ↦ ?_, fun b hn ↦ ?_, fun b hn ↦ ?_, fun b hn ↦ ?_, fun q hn ↦ ?_⟩
    · obtain ⟨rfl, rfl⟩ : k = j₁ * j₂ ∧ b = a := by
        have := he'n _ hn
        injection this with h1 h2
        exact ⟨h1, h2⟩
      rw [hvala, hρ']
      show w ^ (j₁ * j₂) = A
      rw [pow_mul, hw₂, h₂]
    · cases he'n _ hn
    · cases he'n _ hn
    · cases he'n _ hn
    · cases he'n _ hn
  have hG' : Gen Kc x ρ' e' := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    have hwM : w ∈ adjoin Kc (insert x (ρ' '' {t | t ∈ e'.nodes})) :=
      subset_adjoin Kc _ (Or.inr ⟨_, hmem, by rw [hρ']⟩)
    rintro v (rfl | ⟨n, hn, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl rfl)
    · rcases hen n hn with h1 | h1
      · rw [h1, ← hr₁, ← hw₁]
        exact pow_mem hwM _
      · rw [h1, ← hr₂, ← hw₂]
        exact pow_mem hwM _
  have key := uDecideS_spec search e' ans h hC hconst x ρ' hx hR' hG'
  rw [hval] at key
  exact key

end Uni
