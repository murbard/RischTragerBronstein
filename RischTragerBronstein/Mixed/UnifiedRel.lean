import RischTragerBronstein.Mixed.UnifiedRadTransE
import RischTragerBronstein.Mixed.UnifiedTowerSearch

/-!
# Relation cases: an integrand minus explicit logarithmic derivatives

When the poles of `e` lie in a class of finite order on the curve of its radical (a function `U`
with the divisor of the residues exists), the logarithmic part `c · U′/U` is elementary and the
question for `e` is the question for the remainder `e − c · U′/U`, which has no poles left.

* **The check** `relCheck e e' Ls`: the logarithmic terms `Ls` (`RTX.lgUE`: `∑ c D′/D`) over
  the nodes of `e`, the remainder `e'` with the same nodes as `e`, and `e − (L + e') = 0` in the
  normal forms reduced by the relations of the radicals (`AX.nf4` with the nonzero test
  `RTX.nzE` for the denominators `θ ± h`, the root `θ` known nonzero when its radicand is by
  `nzT` with 8 levels of elimination, `flK`, and the same test for the polynomials inverted;
  the zero test on the numerator).
* **`relCheck_iff`**: then `e` has an elementary integral iff `e'` has.
* **`relRun D Ls e' e`**: the decision `D` on `e'` after the check; **`relRun_spec`**: correct
  for every `D` correct in the shape of `uDecideS_spec`; **`relRun_ok`** (`UOK`).
* **`relE`**: the case `e' = 0` (no decider needed): *elementary*, `relE_spec`.

The proposals `Ls`, `e'` are untrusted (`UnifiedRelProp.lean`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace REL

open LD AX RTX

/-- A root known nonzero: its radicand is nonzero by `nzT` with `K` levels of elimination (a
polynomial in `x` and an exponential with `K + 1` terms: `K P′ + L P` has one term less). -/
def atomNZK (e : UE) (f : ℕ → Bool) (K : ℕ) (u : UE) : Bool :=
  match u with
  | .root n a => decide (0 < n) &&
      match nf4 (UE.x :: e.nodes) f (clE e) (nzD e f 1) (smE e f) a with
      | some r => nzT e f K r.1
      | none => false
  | _ => false

/-- The atoms known nonzero: those of `fl`, and the roots of `atomNZK`. -/
def flKw (fl : List Bool) (e : UE) (K : ℕ) : List Bool :=
  (List.range (e.nodes.length + 1)).map fun i ↦
    fl.getD i false || atomNZK e (fun j ↦ fl.getD j false) K ((UE.x :: e.nodes).getD i (.cst 0))

/-- The atoms known nonzero: `fListD e 1`, and the roots of `atomNZK`. -/
def flK (e : UE) (K : ℕ) : List Bool := flKw (fListD e 1) e K

section SemK

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) (e : UE)
  (hR : Realizes x ρ e) (hx : x′ = 1)
include hR hx

lemma atomNZK_ne (f : ℕ → Bool) (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0)
    (K : ℕ) (u : UE) (hu : u ∈ e.nodes) (h : atomNZK e f K u = true) : UE.val x ρ u ≠ 0 := by
  unfold atomNZK at h
  have hX := nzD_ne x ρ e hR hx f hf 1
  have hcl := pev_clE x ρ e hR hx
  cases u with
  | root n a =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hn, h⟩ := h
    split at h
    · next r hr =>
      obtain ⟨⟨hm, hq⟩, hv⟩ := nf4_val x ρ _ f _ _ hf hcl (smE e f) (smE_ok x ρ e hR hx f hf)
        hX a r hr
      simp only [AX.ev] at hv
      have ha : UE.val x ρ a ≠ 0 := by
        rw [hv]
        exact mul_ne_zero (nzT_ne x ρ e hR hx f hf K _ h)
          (inv_ne_zero (mul_ne_zero (mev_ne_zero _ _ _ hf hm) hq))
      intro h0
      have h1 := hR.1 n a hu
      simp only [UE.val] at h0
      rw [h0, zero_pow hn.ne'] at h1
      exact ha h1.symm
    · cases h
  | x => simp at h
  | cst _ => simp at h
  | add _ _ => simp at h
  | mul _ _ => simp at h
  | neg _ => simp at h
  | inv _ => simp at h
  | exp _ => simp at h
  | log _ => simp at h
  | atan _ => simp at h

lemma flK_ok (K i : ℕ) (h : (flK e K).getD i false = true) :
    gA x ρ (UE.x :: e.nodes) i ≠ 0 := by
  have hf := fListD_ok x ρ e hR hx 1
  simp only [flK, flKw] at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at h
  by_cases hi : i < e.nodes.length + 1
  · rw [List.getElem?_range hi] at h
    simp only [Option.map_some, Option.getD_some, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hf i h
    · change UE.val x ρ ((UE.x :: e.nodes).getD i (.cst 0)) ≠ 0
      rcases ex_memA e i with h0 | h0
      · rw [h0] at h
        simp [atomNZK] at h
      · rcases List.mem_cons.mp h0 with h1 | h1
        · rw [h1] at h
          simp [atomNZK] at h
        · exact atomNZK_ne x ρ e hR hx _ hf K _ h1 h
  · rw [List.getElem?_eq_none (by simpa using hi)] at h
    simp at h

end SemK

/-- `d = 0` in the normal forms of the nodes of `e`, the atoms of `fl` known nonzero. -/
def zeroNFw (fl : List Bool) (e d : UE) : Bool :=
  match nf4 (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e)
      (fun P ↦ nzE e (fun j ↦ fl.getD j false) P || nzT e (fun j ↦ fl.getD j false) 8 P)
      (smE e (fun j ↦ fl.getD j false)) d with
  | some r => decide (clE e r.1 = [])
  | none => false

/-- `d = 0` in the normal forms of the nodes of `e`. -/
def zeroNF (e d : UE) : Bool := zeroNFw (flK e 8) e d

theorem zeroNF_val {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e d : UE) (hR : Realizes x ρ e) (hx : x′ = 1) (h : zeroNF e d = true) :
    UE.val x ρ d = 0 := by
  unfold zeroNF zeroNFw at h
  have hfl := flK_ok x ρ e hR hx 8
  have hcl := pev_clE x ρ e hR hx
  have hX : ∀ P, (nzE e (fun j ↦ (flK e 8).getD j false) P ||
      nzT e (fun j ↦ (flK e 8).getD j false) 8 P) = true →
      pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := fun P hP ↦ by
    rcases Bool.or_eq_true _ _ ▸ hP with hP | hP
    · exact nzE_ne x ρ e hR hx _ hfl P hP
    · exact nzT_ne x ρ e hR hx _ hfl 8 P hP
  have hsm := smE_ok x ρ e hR hx _ hfl
  split at h
  · next r hr =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨-, v₁⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
    rw [v₁, AX.ev, ← hcl r.1, h, pev_nil, zero_mul]
  · simp at h

/-- **The check**: the logarithmic terms over the nodes of `e`, the remainder with the nodes of
`e`, and `e = L + e'`. -/
def relCheck (e e' : UE) (Ls : List (ℚ × UE)) : Bool :=
  Ls.all (fun p ↦ p.2.nodes.all fun n ↦ decide (n ∈ e.nodes)) &&
    e'.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    match lgUE Ls with
    | some L =>
      L.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && zeroNF e (.add e (.neg (.add L e')))
    | none => false

/-- **The reduction**: under the check, `e` and `e'` differ by logarithmic derivatives. -/
theorem relCheck_iff {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e e' : UE) (Ls : List (ℚ × UE)) (hR : Realizes x ρ e) (hx : x′ = 1)
    (h : relCheck e e' Ls = true) :
    (HasElementaryIntegral (UE.val x ρ e) ↔ HasElementaryIntegral (UE.val x ρ e')) ∧
      Realizes x ρ e' := by
  unfold relCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hn'⟩, hm⟩ := h
  split at hm
  · next L hL =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
    obtain ⟨-, hz⟩ := hm
    have h0 := zeroNF_val x ρ e _ hR hx hz
    have h2 := lgUE_hei x ρ e hR hx Ls L (fun p hp n hn'' ↦ hn p hp n hn'') hL
    have heq : UE.val x ρ e = UE.val x ρ L + UE.val x ρ e' := by
      simp only [UE.val] at h0
      linear_combination h0
    refine ⟨⟨fun he ↦ ?_, fun he ↦ ?_⟩, realizes_of_sub x ρ hn' hR⟩
    · have : UE.val x ρ e' = UE.val x ρ e - UE.val x ρ L := by rw [heq]; ring
      rw [this]
      exact he.sub h2
    · rw [heq]
      exact h2.add he
  · simp at hm

/-- **The decision of `D` on the remainder**, after the check; the nodes of `e` are those of
`e'` (the field generated is the same). -/
def relRun (D : UE → Option Bool) (Ls : List (ℚ × UE)) (e' e : UE) : Option Bool :=
  if relCheck e e' Ls = true ∧ (e.nodes.all fun n ↦ decide (n ∈ e'.nodes)) = true then D e'
  else none

universe u

/-- **Every answer of `relRun` is correct**, for a decider `D` correct on `e'`. -/
theorem relRun_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential E]
    [CharZero E] (D : UE → Option Bool) (Ls : List (ℚ × UE)) (e' e : UE) (ans : Bool)
    (h : relRun D Ls e' e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1)
    (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (hD : D e' = some ans → Realizes x ρ e' → Gen Kc x ρ e' →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e'))) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold relRun at h
  split_ifs at h with hc
  obtain ⟨hc, hn⟩ := hc
  simp only [List.all_eq_true, decide_eq_true_eq] at hn
  obtain ⟨hiff, hR'⟩ := relCheck_iff x ρ e e' Ls hR hx hc
  have hG' : Gen Kc x ρ e' := fun z ↦
    IntermediateField.adjoin.mono Kc _ _
      (Set.insert_subset_insert (Set.image_mono fun t ht ↦ hn t ht)) (hG z)
  rw [hiff]
  exact hD h hR' hG'

/-- `relRun` in the shape `UOK`. -/
theorem relRun_ok (D : UE → Option Bool) (hD : UOK D) (Ls : List (ℚ × UE)) (e' : UE) :
    UOK (relRun D Ls e') := fun e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
  relRun_spec D Ls e' e ans h x ρ hx hR hG fun h' hR' hG' ↦
    hD e' ans h' K' F' hC hc x ρ hx hR' hG'

/-- **The integrand is a sum of logarithmic derivatives**: elementary. -/
def relE (Ls : List (ℚ × UE)) (e : UE) : Option Bool :=
  if relCheck e (.cst 0) Ls then some true else none

theorem relE_spec {E : Type*} [Field E] [CharZero E] [Differential E] (Ls : List (ℚ × UE))
    (e : UE) (ans : Bool) (h : relE Ls e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1)
    (hR : Realizes x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold relE at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
  rw [(relCheck_iff x ρ e _ Ls hR hx hc).1]
  have : UE.val x ρ (.cst 0) = (0 : E)′ := by simp [UE.val]
  rw [this]
  exact hasElementaryIntegral_of_deriv _

end REL

end Uni
