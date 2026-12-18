import RischTragerBronstein.Mixed.UnifiedEuler
import RischTragerBronstein.Mixed.UnifiedTrigSub

/-!
# Euler's substitution `w = x + √(x² + c)` for any correct decider (a167)

a?'s `uDecideEuler` reads an expression in `x`, `y = √(x² + c)` and nodes over them in
`w = x + y` (`eSig`, `x = (w² − c)/(2w)`, `y = (w² + c)/(2w)`, the derivation `(y/w) d/dx`,
`D w = 1`) and decides the reading by `uDecideX`. `√(x + √(x² + 1)) eˣ` needs another decider
after the reading: the radicand of the nested root becomes `w` (a Möbius radical,
`uDecideMob`). `eulerG D` is the same reading decided by any `D`;
**`eulerG_ok : UOK D → UOK (eulerG D c a₀)`** (the proof of `uDecideEuler_spec` with `D` in
place of `uDecideX`). `eulerRead` is the read expression, for the CLI (which decides it by the
reference chain).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- **The read expression** `dx/dw · eSig e`, after the checks of `uDecideEuler`. -/
def eulerRead (c : ℚ) (a₀ e : UE) : Option UE :=
  (polyOf a₀).bind fun p ↦
    (eSig a₀ c e).bind fun e' ↦
      if decide (CPoly.trim p = [c, 0, 1]) && decide (c ≠ 0) &&
          decide (UE.root 2 a₀ ∈ e.nodes) &&
          e.nodes.all (fun n ↦ e.nodes.all fun m ↦
            decide (n ≠ .root 2 a₀) → decide (m ≠ .root 2 a₀) →
              decide (eSig a₀ c n = eSig a₀ c m) → decide (n = m)) then
        some (.mul (dxdw c) e')
      else none

/-- **The decision after Euler's substitution** for `y = √a₀`, `a₀ = x² + c`, by `D`. -/
def eulerG (D : UE → Option Bool) (c : ℚ) (a₀ e : UE) : Option Bool :=
  (polyOf a₀).bind fun p ↦
    (eSig a₀ c e).bind fun e' ↦
      if decide (CPoly.trim p = [c, 0, 1]) && decide (c ≠ 0) &&
          decide (UE.root 2 a₀ ∈ e.nodes) &&
          e.nodes.all (fun n ↦ e.nodes.all fun m ↦
            decide (n ≠ .root 2 a₀) → decide (m ≠ .root 2 a₀) →
              decide (eSig a₀ c n = eSig a₀ c m) → decide (n = m)) then
        D (.mul (dxdw c) e')
      else none

/-- `eulerG D` is `D` on `eulerRead`. -/
lemma eulerG_eq (D : UE → Option Bool) (c : ℚ) (a₀ e : UE) :
    eulerG D c a₀ e = (eulerRead c a₀ e).bind D := by
  unfold eulerG eulerRead
  cases polyOf a₀ <;> simp only [Option.bind_none, Option.bind_some]
  cases eSig a₀ c e <;> simp only [Option.bind_none, Option.bind_some]
  split_ifs <;> rfl

set_option maxHeartbeats 6400000 in
-- the reading, the rescaled derivation
/-- **`eulerG D` is correct** when `D` is. -/
theorem eulerG_ok (D : UE → Option Bool) (hD : UOK D) (c : ℚ) (a₀ : UE) :
    UOK (eulerG D c a₀) := by
  intro e ans h Kc E _ _ _ _ dE _ _ _ hC hconst x ρ hx hR hG
  classical
  unfold eulerG at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨hp2, hc0⟩, hym⟩, hinj⟩ := hchk
  have ha₀ : a₀.nodes = [] := polyOf_nodes a₀ p hp
  -- `y² = x² + c`
  obtain ⟨y, hyd⟩ : ∃ y : E, y = ρ (.root 2 a₀) := ⟨_, rfl⟩
  have hy2 : y ^ 2 = x ^ 2 + (c : E) := by
    have h1 := hR.1 2 a₀ hym
    rw [polyOf_val x ρ a₀ p hp] at h1
    have h2 : P x p = P x (CPoly.trim p) := by unfold P; rw [toPoly_trim]
    rw [h2, hp2] at h1
    rw [hyd, h1]
    simp [P, CPoly.toPoly]
    ring
  have hcE : (c : E) ≠ 0 := by exact_mod_cast hc0
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hy2
    have h3 : x ^ 2 = -(c : E) := by linear_combination -hy2
    have h4 : (x ^ 2)′ = 0 := by
      rw [h3, map_neg]
      simp [Differential.deriv_ratCast_L]
    rw [Derivation.leibniz_pow, hx] at h4
    simp only [nsmul_eq_mul, smul_eq_mul, mul_one] at h4
    have hx0 : x = 0 := by
      have : (2 : E) * x = 0 := by simpa using h4
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    rw [hx0] at h3
    exact hcE (by linear_combination h3)
  obtain ⟨w, hw⟩ : ∃ w : E, w = x + y := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by
    intro h0
    have : y = -x := by linear_combination h0 - hw
    rw [this] at hy2
    exact hcE (by linear_combination -hy2)
  have hwx : w * w + ((-c : ℚ) : E) = 2 * x * w := by
    rw [hw]
    push_cast
    linear_combination hy2
  have hwy : w * w + (c : E) = 2 * y * w := by
    rw [hw]
    linear_combination -hy2
  have hxw : (w * w + ((-c : ℚ) : E)) * (2 * w)⁻¹ = x := by
    rw [hwx]
    field_simp
  have hyw : (w * w + (c : E)) * (2 * w)⁻¹ = ρ (.root 2 a₀) := by
    rw [hwy, ← hyd]
    field_simp
  -- `y′ = x/y`, `w′ = w/y`
  have hy' : y′ = x / y := by
    have h1 : (y ^ 2)′ = (x ^ 2 + (c : E))′ := by rw [hy2]
    rw [Derivation.leibniz_pow, map_add, Derivation.leibniz_pow, hx,
      Differential.deriv_ratCast_L] at h1
    simp only [nsmul_eq_mul, smul_eq_mul, mul_one, add_zero] at h1
    field_simp
    linear_combination h1 / 2
  have hw' : w′ = w / y := by
    rw [hw, map_add, hx, hy']
    field_simp
    ring
  -- the rescaled derivation `D = (y/w) d/dx`
  obtain ⟨k, hk⟩ : ∃ k : E, k = y / w := ⟨_, rfl⟩
  have hk0 : k ≠ 0 := by rw [hk]; exact div_ne_zero hy0 hw0
  have hd : ∀ z : E, (rescale dE k).deriv z = k * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE k) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE k) (fun a ↦ by
      change k * dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′)
      rw [show dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE k).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ by
      rw [hd] at hz
      exact hconst z ((mul_eq_zero.mp hz).resolve_left hk0)
  have hDw : (rescale dE k).deriv w = 1 := by
    rw [hd, hw', hk]
    field_simp
  -- the values of the nodes of the image
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = eulerRho a₀ c e ρ := ⟨_, rfl⟩
  have hρ'n : ∀ n ∈ e.nodes, n ≠ .root 2 a₀ → ∀ n', eSig a₀ c n = some n' → ρ' n' = ρ n := by
    intro n hn hny n' hsn
    rw [hρ', eulerRho]
    have hfind : (e.nodes.find? fun m ↦ decide (m ≠ .root 2 a₀) &&
        decide (eSig a₀ c m = some n')).isSome := by
      rw [List.find?_isSome]
      exact ⟨n, hn, by simp [hny, hsn]⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hfind
    rw [hm]
    have hmm := List.mem_of_find?_eq_some hm
    have hsm := List.find?_some hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsm
    have := hinj m hmm n hn hsm.1 hny (by rw [hsm.2, hsn])
    rw [this]
  have hvsub : ∀ m : UE, (∀ s ∈ m.nodes, s ∈ e.nodes) → ∀ m', eSig a₀ c m = some m' →
      UE.val w ρ' m' = UE.val x ρ m := fun m hm m' hs ↦
    eSig_val x w ρ ρ' a₀ c hxw hyw m m' hs fun n hn hny n' hsn ↦
      hρ'n n (hm n hn) hny n' hsn
  have harg : ∀ (f : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (f a).nodes) → f a ∈ e.nodes →
      ∀ s ∈ a.nodes, s ∈ e.nodes := fun f a hf hn s hs ↦ nodes_sub e _ hn s (hf s hs)
  obtain ⟨e'', he''⟩ : ∃ e'' : UE, e'' = .mul (dxdw c) e' := ⟨_, rfl⟩
  rw [← he''] at h
  have hn'' : ∀ n' ∈ e''.nodes, ∃ n ∈ e.nodes, n ≠ .root 2 a₀ ∧ eSig a₀ c n = some n' := by
    intro n' hn'
    rw [he''] at hn'
    simp only [UE.nodes, dxdw, eulerQ, List.nil_append, List.append_nil] at hn'
    exact eSig_nodes a₀ c e e' he' n' hn'
  have hval : UE.val w ρ' e'' = k * UE.val x ρ e := by
    rw [he'']
    show UE.val w ρ' (dxdw c) * UE.val w ρ' e' = _
    rw [hvsub e (fun _ hs ↦ hs) e' he']
    congr 1
    show UE.val w ρ' (eulerQ c) * w⁻¹ = k
    rw [show UE.val w ρ' (eulerQ c) = (w * w + (c : E)) * (2 * w)⁻¹ by
      simp only [eulerQ, UE.val]; push_cast; ring, hyw, ← hyd, hk]
    ring
  have hR' : @UE.Realizes E _ _ (rescale dE k) w ρ' e'' := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun j a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun q hn hq P hP ↦ ?_⟩
    · obtain ⟨n, hn, hny, hsn⟩ := hn'' _ hn
      obtain ⟨a, rfl, ha₁⟩ := eSig_root hsn hny
      rw [hρ'n _ hn hny _ hsn, hvsub a (harg (UE.root j) a
        (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₁]
      exact hRr j a hn
    · obtain ⟨n, hn, hny, hsn⟩ := hn'' _ hn
      obtain ⟨a, rfl, ha₁⟩ := eSig_exp hsn hny
      have hv := hvsub a (harg UE.exp a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₁
      rw [hρ'n _ hn hny _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRe a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hny, hsn⟩ := hn'' _ hn
      obtain ⟨a, rfl, ha₁⟩ := eSig_log hsn hny
      have hv := hvsub a (harg UE.log a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₁
      rw [hρ'n _ hn hny _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRl a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hny, hsn⟩ := hn'' _ hn
      obtain ⟨a, rfl, ha₁⟩ := eSig_atan hsn hny
      have hv := hvsub a (harg UE.atan a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₁
      rw [hρ'n _ hn hny _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRa a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hny, hsn⟩ := hn'' _ hn
      obtain ⟨a, rfl, ha₁⟩ := eSig_log hsn hny
      obtain rfl := eSig_cst ha₁
      rw [hρ'n _ hn hny _ hsn]
      exact hRt q hn hq P hP
  have hG' : UE.Gen Kc w ρ' e'' := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    have hwM : w ∈ adjoin Kc (insert w (ρ' '' {s | s ∈ e''.nodes})) :=
      subset_adjoin Kc _ (Or.inl rfl)
    have hcM : ∀ q : ℚ, (q : E) ∈ adjoin Kc (insert w (ρ' '' {s | s ∈ e''.nodes})) := fun q ↦ by
      rw [← map_ratCast (algebraMap Kc E) q]
      exact IntermediateField.algebraMap_mem _ _
    have hqM : ∀ k' : ℚ, (w * w + (k' : E)) * (2 * w)⁻¹ ∈
        adjoin Kc (insert w (ρ' '' {s | s ∈ e''.nodes})) := fun k' ↦
      mul_mem (add_mem (mul_mem hwM hwM) (hcM k'))
        (inv_mem (mul_mem (by simpa using hcM 2) hwM))
    rintro v (rfl | ⟨n, hn, rfl⟩)
    · rw [← hxw]
      exact hqM (-c)
    · by_cases hny : n = .root 2 a₀
      · rw [hny, ← hyw]
        exact hqM c
      · obtain ⟨n', hsn, hn'⟩ := eSig_nodes_fwd a₀ c ha₀ e e' he' n hn hny
        have hn3 : n' ∈ e''.nodes := by
          rw [he'']
          simp only [UE.nodes, dxdw, eulerQ, List.nil_append]
          exact hn'
        rw [← hρ'n n hn hny n' hsn]
        exact subset_adjoin Kc _ (Or.inr ⟨n', hn3, rfl⟩)
  have key := @hD e'' ans h Kc E _ _ _ _ (rescale dE k) hDA _ _ hC hconst' w ρ' hDw hR' hG'
  rw [hval] at key
  exact key.trans (hasElementaryIntegral_rescale_iff dE k _ hk0)

end Uni
