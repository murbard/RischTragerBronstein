import RischTragerBronstein.Mixed.UnifiedProd
import RischTragerBronstein.Mixed.UnifiedCheb

/-!
# Two radicals of one order through their product, decided by any correct decider (a164)

`uDecideProd` (`UnifiedProd.lean`) reads `root(a₁, n) root(a₂, n)` as `root(a₁ a₂, n)` and decides
the result by `uDecideX`. Here the same reading with any decider `D` with `UOK D`
(`prodD`, **`prodD_ok`**): with `D = chebDecide`, `(x + 1)^(−1/3) (x² − x + 1)^(−1/3)` becomes
the Chebyshev binomial `(x³ + 1)^(−1/3)`, decided at once (`prodCheb`, **`prodCheb_ok`**; on a radical of a binomial that `chebDecide`
does not decide, `uDecideX` after it: `chebX`, **`chebX_ok`**).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- **The decision with the two radicals read through their product**, by `D`. -/
def prodD (D : UE → Option Bool) (n : ℕ) (a₁ a₂ e : UE) : Option Bool :=
  (polyOf a₁).bind fun p₁ ↦ (polyOf a₂).bind fun p₂ ↦
    (pSig n a₁ a₂ e).bind fun e' ↦
      if decide (0 < n) && !CPoly.isZero p₁ && !CPoly.isZero p₂ &&
          e.nodes.all (fun m ↦ decide (m = .root n a₁) || decide (m = .root n a₂)) &&
          decide (UE.root n a₁ ∈ e.nodes) && decide (UE.root n a₂ ∈ e.nodes) &&
          e'.nodes.all (fun m ↦ decide (m = .root n (.mul a₁ a₂))) &&
          decide (UE.root n (.mul a₁ a₂) ∈ e'.nodes) && rootsPos e' then
        D e'
      else none

set_option maxHeartbeats 1600000 in
-- the product radical, the finite extension
/-- **`prodD` is correct** when `D` is. -/
theorem prodD_ok (D : UE → Option Bool) (hD : UOK D) (n : ℕ) (a₁ a₂ : UE) :
    UOK (prodD D n a₁ a₂) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold prodD at h
  obtain ⟨p₁, hp₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p₂, hp₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    Bool.or_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hp10⟩, hp20⟩, hen⟩, hm₁⟩, hm₂⟩, he'n⟩, hmem⟩, hroots⟩ := hchk
  have ha₁ : a₁.nodes = [] := polyOf_nodes a₁ p₁ hp₁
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
  have hdec := fun (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
      (hC' : ∀ c : K', c′ = 0) (hc' : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
      (x' : F') (ρ'' : UE → F') (hx' : x'′ = 1) (hR'' : Realizes x' ρ'' e')
      (hG'' : Gen K' x' ρ'' e') ↦
    hD e' ans h K' F' hC' hc' x' ρ'' hx' hR'' hG''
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

/-- A radical of a binomial (two nonzero coefficients): the shape of a Chebyshev binomial. -/
def binomRad (e : UE) : Bool :=
  match e.nodes.eraseDups with
  | [.root _ a] =>
    ((polyOf a).map fun (p : CPoly ℚ) ↦ decide ((p.filter (· ≠ 0)).length = 2)).getD false
  | _ => false

/-- `chebDecide`, then, on a radical of a binomial, `uDecideX` (the certificate search). -/
def chebX (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (chebDecide search cert e).orElse fun _ ↦ if binomRad e then uDecideX search cert e else none

/-- **`chebX` is correct**, for every search and certificate function. -/
theorem chebX_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (chebX search cert) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold chebX at h
  cases h₁ : chebDecide search cert e with
  | some b =>
    simp only [h₁, Option.orElse] at h
    obtain rfl := Option.some.inj h
    exact chebDecide_spec search cert e b h₁ hC hc x ρ hx hR hG
  | none =>
    simp only [h₁, Option.orElse] at h
    split_ifs at h
    exact uDecideX_spec search cert e ans h hC hc x ρ hx hR hG

/-- **Two radicals of one order through their product, read as a Chebyshev binomial**: the
nodes of `e` are exactly `root(a₁, n)`, `root(a₂, n)` with `a₁ ≠ a₂`, and `chebX` decides the
expression with the product radical `root(a₁ a₂, n)`. -/
def prodCheb (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n₁ a₁, .root n₂ a₂] =>
    if n₁ = n₂ ∧ a₁ ≠ a₂ then prodD (chebX search cert) n₁ a₁ a₂ e else none
  | _ => none

/-- **`prodCheb` is correct**, for every search and certificate function. -/
theorem prodCheb_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (prodCheb search cert) := by
  intro e ans h
  unfold prodCheb at h
  split at h
  · split_ifs at h
    exact prodD_ok _ (chebX_ok search cert) _ _ _ e ans h
  · exact absurd h (by simp)

end Uni
