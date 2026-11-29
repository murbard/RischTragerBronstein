import RischTragerBronstein.Mixed.UnifiedCoverMob

/-!
# The covers with one certificate after the normalization

`uDecideCov`, `uDecideCovM` run `uDecideS` on the integrand on the cover; without a certificate
for it `uDecideS` falls back to the total decision on the curve, which can take very long on a
cover of genus `4` with poles at finite places. Here the decision after the normalization of the
radical is any decision function `D` (`uDecideRNG`, `uDecideRNG_spec`, the proof of
`uDecideRN_spec`), and `uDecideCovC`, `uDecideCovMC` take for `D` the run of **one** certificate
`c` (`uRun c`, `uRun_spec`): the residue-free decider for the cheap first attempt.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- **`uDecideRN` with any decision function `D`** after the normalization. -/
def uDecideRNG (D : UE → Option Bool) (n : ℕ) (r₀ sn sd : CPoly ℚ) (a e : UE) : Option Bool :=
  (ratOf a).bind fun ND ↦
    (rnSig (.root n a) (rnT n r₀ sn sd) e).bind fun e' ↦
      if decide (0 < n) && !CPoly.isZero ND.2 && !CPoly.isZero sn && !CPoly.isZero sd &&
          CPoly.isZero (CPoly.sub (CPoly.mul ND.1 (cpowN sd n))
            (CPoly.mul ND.2 (CPoly.mul r₀ (cpowN sn n)))) &&
          e.nodes.all (fun m ↦ decide (m = .root n a)) && decide (UE.root n a ∈ e.nodes) &&
          e'.nodes.all (fun m ↦ decide (m = .root n (ofPolyU r₀))) &&
          decide (UE.root n (ofPolyU r₀) ∈ e'.nodes) then
        D e'
      else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the new radical
/-- **`uDecideRNG` is correct** for a correct decision function `D`. -/
theorem uDecideRNG_spec (D : UE → Option Bool)
    (hDs : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀))) (n : ℕ)
    (r₀ sn sd : CPoly ℚ) (a e : UE) (ans : Bool) (h : uDecideRNG D n r₀ sn sd a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideRNG at h
  obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hD0⟩, hsn0⟩, hsd0⟩, hid⟩, hen⟩, hmem⟩, he'n⟩, hmem'⟩ := hchk
  have hP : ∀ q : CPoly ℚ, CPoly.isZero q = false → P x q ≠ 0 := fun q hq ↦
    P_ne_zero hC x hx q hq
  have hA : UE.val x ρ a = P x ND.1 / P x ND.2 := ratOf_val x ρ hP a ND hND
  obtain ⟨r, hr⟩ : ∃ r : E, r = ρ (.root n a) := ⟨_, rfl⟩
  have hrn : r ^ n = P x ND.1 / P x ND.2 := by rw [hr, ← hA]; exact hR.1 n a hmem
  have hPD := hP _ hD0
  have hPsn := hP _ hsn0
  have hPsd := hP _ hsd0
  have hidP : P x ND.1 * P x sd ^ n = P x ND.2 * (P x r₀ * P x sn ^ n) := by
    have h0 := (CPoly.isZero_iff _).mp hid
    have : P x (CPoly.sub (CPoly.mul ND.1 (cpowN sd n))
        (CPoly.mul ND.2 (CPoly.mul r₀ (cpowN sn n)))) = 0 := by unfold P; rw [h0, map_zero]
    rw [P_sub, P_mul, P_mul, P_mul, P_cpowN, P_cpowN] at this
    exact sub_eq_zero.mp this
  obtain ⟨w, hw⟩ : ∃ w : E, w = r * P x sd / P x sn := ⟨_, rfl⟩
  have hwn : w ^ n = P x r₀ := by
    rw [hw, div_pow, mul_pow, hrn]
    field_simp
    linear_combination hidP
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = fun _ ↦ w := ⟨_, rfl⟩
  have hvP : ∀ q : CPoly ℚ, UE.val x ρ' (ofPolyU q) = P x q := fun q ↦ ofPolyU_val x ρ' q
  have ht : UE.val x ρ' (rnT n r₀ sn sd) = ρ (.root n a) := by
    show ρ' _ * (UE.val x ρ' (ofPolyU sn) * (UE.val x ρ' (ofPolyU sd))⁻¹) = _
    rw [hvP, hvP, hρ', ← hr, hw]
    field_simp
  have hval : UE.val x ρ' e' = UE.val x ρ e := rnSig_val x ρ ρ' _ _ ht e e' he'
  have hR' : Realizes x ρ' e' := by
    refine ⟨fun k b hn' ↦ ?_, fun b hn' ↦ ?_, fun b hn' ↦ ?_, fun b hn' ↦ ?_, fun q hn' ↦ ?_⟩
    · have := he'n _ hn'
      injection this with h1 h2
      subst h1 h2
      rw [hvP, hρ']
      exact hwn
    · cases he'n _ hn'
    · cases he'n _ hn'
    · cases he'n _ hn'
    · cases he'n _ hn'
  have hG' : Gen Kc x ρ' e' := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    have hxM : x ∈ adjoin Kc (insert x (ρ' '' {t | t ∈ e'.nodes})) :=
      subset_adjoin Kc _ (Or.inl rfl)
    have hwM : w ∈ adjoin Kc (insert x (ρ' '' {t | t ∈ e'.nodes})) :=
      subset_adjoin Kc _ (Or.inr ⟨_, hmem', by rw [hρ']⟩)
    have hqM : ∀ q : CPoly ℚ, P x q ∈ adjoin Kc (insert x (ρ' '' {t | t ∈ e'.nodes})) := by
      intro q
      rw [← hvP q]
      exact val_mem_of_nodes x ρ' _ hxM (ofPolyU q) (by rw [ofPolyU_nodes]; intro n hn; cases hn)
    rintro v (rfl | ⟨m, hm, rfl⟩)
    · exact hxM
    · rw [hen m hm, ← hr]
      have : r = w * P x sn / P x sd := by rw [hw]; field_simp
      rw [this]
      exact div_mem (mul_mem hwM (hqM sn)) (hqM sd)
  have key := hDs e' ans h Kc E hC hconst x ρ' hx hR' hG'
  rw [hval] at key
  exact key

/-- **The cover `x = r + vᵏ` with one certificate `c`** for the normalized integrand. -/
def uDecideCovC (c : UCert) (r : ℚ) (k n : ℕ) (r₀ sn sd : CPoly ℚ) (a e : UE) : Option Bool :=
  uDecideCovG (uDecideRNG (uRun c) n r₀ sn sd (covSig r k a)) r k n a e

/-- **`uDecideCovC` is correct**, for every certificate. -/
theorem uDecideCovC_spec (c : UCert) (r : ℚ) (k n : ℕ) (r₀ sn sd : CPoly ℚ) (a e : UE)
    (ans : Bool) (h : uDecideCovC c r k n r₀ sn sd a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideCovG_spec _
    (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideRNG_spec (uRun c)
        (fun e₁ ans₁ h₁ _ _ _ _ _ _ _ _ _ _ hC₁ hc₁ x₁ ρ₁ hx₁ hR₁ hG₁ ↦
          uRun_spec c e₁ ans₁ h₁ hC₁ hc₁ x₁ ρ₁ hx₁ hR₁ hG₁)
        n r₀ sn sd (covSig r k a) e₀ ans h hC' hc' x' ρ' hx' hR' hG')
    r k n a e ans h hC hconst x ρ hx hR hG

/-- **The cover `x = (α + β vᵏ)/(γ + δ vᵏ)` with one certificate `c`** for the normalized
integrand. -/
def uDecideCovMC (c : UCert) (α β γ δ : ℚ) (k n : ℕ) (r₀ sn sd : CPoly ℚ) (a e : UE) :
    Option Bool :=
  uDecideCovMG (uDecideRNG (uRun c) n r₀ sn sd (covSigX (mobU α β γ δ k) a)) α β γ δ k n a e

/-- **`uDecideCovMC` is correct**, for every certificate. -/
theorem uDecideCovMC_spec (c : UCert) (α β γ δ : ℚ) (k n : ℕ) (r₀ sn sd : CPoly ℚ) (a e : UE)
    (ans : Bool) (h : uDecideCovMC c α β γ δ k n r₀ sn sd a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideCovMG_spec _
    (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideRNG_spec (uRun c)
        (fun e₁ ans₁ h₁ _ _ _ _ _ _ _ _ _ _ hC₁ hc₁ x₁ ρ₁ hx₁ hR₁ hG₁ ↦
          uRun_spec c e₁ ans₁ h₁ hC₁ hc₁ x₁ ρ₁ hx₁ hR₁ hG₁)
        n r₀ sn sd (covSigX (mobU α β γ δ k) a) e₀ ans h hC' hc' x' ρ' hx' hR' hG')
    α β γ δ k n a e ans h hC hconst x ρ hx hR hG

end Uni
