import RischTragerBronstein.Mixed.UnifiedRadNorm
import RischTragerBronstein.Mixed.UnifiedRoot2

/-!
# Two radicals of different radicands that occur only through their product

`r₁ = root(a₁, n)`, `r₂ = root(a₂, n)` with `a₁`, `a₂` non-zero polynomials. If the expression
uses the radicals only through the product `r₁ r₂` (`pSig` replaces each product by
`root(a₁ a₂, n)`), then `w = r₁ r₂` is an `n`-th root of `a₁ a₂` whatever roots `r₁`, `r₂` are,
the expression in `w` is decided in the field `ℚ(x, w)`, and the whole field
`ℚ(x, w)(r₁) ∋ r₂ = w/r₁` is a finite extension of it, which does not change the elementary
integrals (`subG_spec` with a root generator): `uDecideProd_spec`, `∛(x³+1) ∛(x³+2)`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- `root(a₁, n) root(a₂, n) ↦ root(a₁ a₂, n)`; no other occurrence of the radicals. -/
def pSig (n : ℕ) (a₁ a₂ : UE) : UE → Option UE
  | .x => some .x
  | .cst q => some (.cst q)
  | .add a b => (pSig n a₁ a₂ a).bind fun a' ↦ (pSig n a₁ a₂ b).map fun b' ↦ .add a' b'
  | .mul a b =>
    if (a = .root n a₁ ∧ b = .root n a₂) ∨ (a = .root n a₂ ∧ b = .root n a₁) then
      some (.root n (.mul a₁ a₂))
    else (pSig n a₁ a₂ a).bind fun a' ↦ (pSig n a₁ a₂ b).map fun b' ↦ .mul a' b'
  | .neg a => (pSig n a₁ a₂ a).map .neg
  | .inv a => (pSig n a₁ a₂ a).map .inv
  | .root _ _ => none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

lemma pSig_val {E : Type*} [Field E] (x : E) (ρ ρ' : UE → E) (n : ℕ) (a₁ a₂ : UE)
    (hw : ρ' (.root n (.mul a₁ a₂)) = ρ (.root n a₁) * ρ (.root n a₂)) :
    ∀ (m m' : UE), pSig n a₁ a₂ m = some m' → UE.val x ρ' m' = UE.val x ρ m
  | .x, m', h => by obtain rfl := Option.some.inj h; rfl
  | .cst q, m', h => by obtain rfl := Option.some.inj h; rfl
  | .add a b, m', h => by
    simp only [pSig] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, pSig_val x ρ ρ' n a₁ a₂ hw a a' ha, pSig_val x ρ ρ' n a₁ a₂ hw b b' hb]
  | .mul a b, m', h => by
    simp only [pSig] at h
    split_ifs at h with hab
    · obtain rfl := Option.some.inj h
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · show ρ' _ = _
        rw [hw]
        rfl
      · show ρ' _ = _
        rw [hw, mul_comm]
        rfl
    · obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [UE.val, pSig_val x ρ ρ' n a₁ a₂ hw a a' ha, pSig_val x ρ ρ' n a₁ a₂ hw b b' hb]
  | .neg a, m', h => by
    simp only [pSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, pSig_val x ρ ρ' n a₁ a₂ hw a a' ha]
  | .inv a, m', h => by
    simp only [pSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, pSig_val x ρ ρ' n a₁ a₂ hw a a' ha]
  | .root _ _, m', h => by simp [pSig] at h
  | .exp _, m', h => by simp [pSig] at h
  | .log _, m', h => by simp [pSig] at h
  | .atan _, m', h => by simp [pSig] at h

/-- **The decision with the two radicals read through their product.** -/
def uDecideProd (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (n : ℕ) (a₁ a₂ e : UE) :
    Option Bool :=
  (polyOf a₁).bind fun p₁ ↦ (polyOf a₂).bind fun p₂ ↦
    (pSig n a₁ a₂ e).bind fun e' ↦
      if decide (0 < n) && !CPoly.isZero p₁ && !CPoly.isZero p₂ &&
          e.nodes.all (fun m ↦ decide (m = .root n a₁) || decide (m = .root n a₂)) &&
          decide (UE.root n a₁ ∈ e.nodes) && decide (UE.root n a₂ ∈ e.nodes) &&
          e'.nodes.all (fun m ↦ decide (m = .root n (.mul a₁ a₂))) &&
          decide (UE.root n (.mul a₁ a₂) ∈ e'.nodes) && rootsPos e' then
        uDecideX search cert e'
      else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the product radical, the finite extension
/-- **`uDecideProd` is correct**, for every search and certificate function. -/
theorem uDecideProd_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (n : ℕ) (a₁ a₂ e : UE)
    (ans : Bool) (h : uDecideProd search cert n a₁ a₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideProd at h
  obtain ⟨p₁, hp₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p₂, hp₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    Bool.or_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hp10⟩, hp20⟩, hen⟩, hm₁⟩, hm₂⟩, he'n⟩, hmem⟩, hroots⟩ := hchk
  have ha₁ : a₁.nodes = [] := polyOf_nodes a₁ p₁ hp₁
  have ha₂ : a₂.nodes = [] := polyOf_nodes a₂ p₂ hp₂
  obtain ⟨r₁, hr₁⟩ : ∃ r : E, r = ρ (.root n a₁) := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r : E, r = ρ (.root n a₂) := ⟨_, rfl⟩
  have h₁ : r₁ ^ n = P x p₁ := by rw [hr₁, ← polyOf_val x ρ a₁ p₁ hp₁]; exact hR.1 n a₁ hm₁
  have h₂ : r₂ ^ n = P x p₂ := by rw [hr₂, ← polyOf_val x ρ a₂ p₂ hp₂]; exact hR.1 n a₂ hm₂
  have hr₁0 : r₁ ≠ 0 := fun h0 ↦ P_ne_zero hC x hx p₁ hp10 (by
    rw [← h₁, h0, zero_pow (Nat.pos_iff_ne_zero.mp hn)])
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = fun _ ↦ r₁ * r₂ := ⟨_, rfl⟩
  have hval : UE.val x ρ' e' = UE.val x ρ e :=
    pSig_val x ρ ρ' n a₁ a₂ (by rw [hρ', ← hr₁, ← hr₂]) e e' he'
  have hR' : Realizes x ρ' e' := by
    refine ⟨fun k b hn' ↦ ?_, fun b hn' ↦ ?_, fun b hn' ↦ ?_, fun b hn' ↦ ?_, fun q hn' ↦ ?_⟩
    · have := he'n _ hn'
      injection this with h1 h2
      subst h1 h2
      show ρ' _ ^ _ = UE.val x ρ' a₁ * UE.val x ρ' a₂
      rw [polyOf_val x ρ' a₁ p₁ hp₁, polyOf_val x ρ' a₂ p₂ hp₂, hρ', mul_pow, h₁, h₂]
    · cases he'n _ hn'
    · cases he'n _ hn'
    · cases he'n _ hn'
    · cases he'n _ hn'
  have hdec := fun (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
      (hC' : ∀ c : K', c′ = 0) (hc' : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
      (x' : F') (ρ'' : UE → F') (hx' : x'′ = 1) (hR'' : Realizes x' ρ'' e')
      (hG'' : Gen K' x' ρ'' e') ↦
    uDecideX_spec search cert e' ans h hC' hc' x' ρ'' hx' hR'' hG''
  have hxM : ∀ (S : Set E), x ∈ adjoin Kc (insert x S) := fun S ↦ subset_adjoin Kc _ (Or.inl rfl)
  have key := subG_spec e' ans hdec hroots hC hconst x ρ' hx hR' r₁ (P x p₁)
    (by
      rw [← polyOf_val x ρ' a₁ p₁ hp₁]
      exact val_mem_of_nodes x ρ' _ (hxM _) a₁ (by rw [ha₁]; intro n hn; cases hn))
    (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨n, hn, h₁⟩)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      have hθ : r₁ ∈ adjoin Kc (insert r₁ (insert x (ρ' '' {s | s ∈ e'.nodes}))) :=
        subset_adjoin Kc _ (Or.inl rfl)
      have hwM : r₁ * r₂ ∈ adjoin Kc (insert r₁ (insert x (ρ' '' {s | s ∈ e'.nodes}))) :=
        subset_adjoin Kc _ (Or.inr (Or.inr ⟨_, hmem, by rw [hρ']⟩))
      rintro v (rfl | ⟨m, hm, rfl⟩)
      · exact subset_adjoin Kc _ (Or.inr (Or.inl rfl))
      · rcases hen m hm with rfl | rfl
        · rw [← hr₁]; exact hθ
        · rw [← hr₂]
          have : r₂ = r₁ * r₂ / r₁ := by field_simp
          rw [this]
          exact div_mem hwM hθ)
  rw [hval] at key
  exact key

end Uni
