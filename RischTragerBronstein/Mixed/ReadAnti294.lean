import RischTragerBronstein.Mixed.ReadReal290
import RischTragerBronstein.Mixed.RelAnti232

/-!
# (a294, round 18) The antiderivative of a checked reading, for the function typed

`Uni.R290.read_real` carries a *decision* on a reading `b` to the function of the typed
expression `a`. The relation routes (`Uni.RA232.uRel…A`) also return an antiderivative
`A = (G, [(c₁, D₁), …])` with a theorem `…_anti`: in every differential field realizing the nodes
of `b`, `b = G′ + ∑ cᵢ Dᵢ′/Dᵢ`. **`anti_real`** instantiates such a theorem in the field of the
germs of the functions at a rational point `t` and states the result for the function typed:

  the germ at `t` of `UET.fv a` is `g′ + ∑ cᵢ dᵢ′/dᵢ`, `g` the germ of the complex function of
  `G` and `dᵢ` that of `Dᵢ` (`Uni.RM.fv`: principal branches),

when `rd t a.toUE b` passes, `b` is good at `t` and has no logarithm of a constant, and every
node of `G` and of the `Dᵢ` is a node of `b` (`antiSub`, a decidable check: then their values in
that field are the germs of their own functions, `Uni.RM.val_R_coe`, `val_M`). No transcendence
statement and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`. Nothing is
differentiated and compared: the identity is the one of the theorem `…_anti`.
-/

open Filter Topology Set Polynomial Differential
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false

noncomputable section

namespace Uni.R294

open Uni Uni.RM Uni.GE Uni.HR Uni.R290

/-- Every node of `G` and of the `Dᵢ` is a node of `b`. -/
def antiSub (b : UE) (A : RA232.Anti) : Bool :=
  (A.1.nodes.all fun s ↦ decide (s ∈ b.nodes)) &&
    A.2.all fun p ↦ p.2.nodes.all fun s ↦ decide (s ∈ b.nodes)

/-- The statement of the theorems `Uni.RA232.uRel…A_anti` for the expression `b` and the
antiderivative `A`. -/
def AntiOK (b : UE) (A : RA232.Anti) : Prop :=
  ∀ {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E),
    x′ = 1 → UE.Realizes x ρ b →
      UE.val x ρ b = (UE.val x ρ A.1)′ +
        (A.2.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum

/-- **`A = (G, [(cᵢ, Dᵢ)])` is an antiderivative of the function typed, as germs at `t`**: the
germ of `UET.fv a` is `g′ + ∑ cᵢ dᵢ′/dᵢ`, `g` the germ of the function of `G`, `dᵢ` the value of
`Dᵢ` in the field of the germs, which is the germ of the function of `Dᵢ` (last clause). -/
def AntiAt (a : UET) (t : ℚ) (A : RA232.Anti) : Prop :=
  ∃ (hm : MeromorphicAt a.fv (t : ℂ)) (hG : Good (t : ℂ) ov0 A.1),
    (mk a.fv hm : Mer (t : ℂ)) = (mk (fv ov0 A.1) (mer A.1 hG))′ +
      (A.2.map fun p ↦ ((p.1 : ℚ) : Mer (t : ℂ)) *
        (UE.val (xM (t : ℂ)) (ρM (t : ℂ) ov0) p.2)′ *
        (UE.val (xM (t : ℂ)) (ρM (t : ℂ) ov0) p.2)⁻¹).sum ∧
    ∀ p ∈ A.2, ∃ h : Good (t : ℂ) ov0 p.2,
      UE.val (xM (t : ℂ)) (ρM (t : ℂ) ov0) p.2 = mk (fv ov0 p.2) (mer p.2 h)

/-- **The antiderivative of a checked reading is one of the function typed, as germs at `t`.**
`a` the typed expression, `b` its reading, `A = (G, [(cᵢ, Dᵢ)])` with `AntiOK b A`. -/
theorem anti_real {a : UET} {b : UE} {t : ℚ} {A : RA232.Anti} (hA : AntiOK b A)
    (hr : rd t a.toUE b = true) (hgb : Good (t : ℂ) ov0 b) (hn : noCLog b = true)
    (hs : antiSub b A = true) : AntiAt a t A := by
  simp only [antiSub, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  obtain ⟨hsG, hsD⟩ := hs
  have hgood : ∀ u : UE, (∀ s ∈ u.nodes, s ∈ b.nodes) → Good (t : ℂ) ov0 u := fun u hu ↦
    good_of_nodes u fun s hs' ↦ good_of_node b hgb s (hu s hs')
  have hG := hgood A.1 hsG
  -- the function typed is the function of `b` near `t`
  have hfe : a.fv =ᶠ[𝓝 (t : ℂ)] fv ov0 b := by
    filter_upwards [rd_spec _ _ hr] with z hz
    rw [← UET.fv_toUE a z, hz]
  have hm : MeromorphicAt a.fv (t : ℂ) :=
    (mer b hgb).congr (hfe.symm.filter_mono nhdsWithin_le_nhds)
  refine ⟨hm, hG, ?_, fun p hp ↦
    ⟨hgood p.2 (hsD p hp), val_M p.2 (hgood p.2 (hsD p hp))⟩⟩
  -- the identity in the field of the germs
  have h1 := hA (xR (t : ℂ) ov0 b) (ρR (t : ℂ) ov0 b) (xR_deriv b) (realizes_R_noCLog b hgb hn)
  have h2 := congrArg (DS (Uni.RM.T (t : ℂ) ov0 b)).val.toRingHom h1
  have hL : (DS (Uni.RM.T (t : ℂ) ov0 b)).val.toRingHom
      (UE.val (xR (t : ℂ) ov0 b) (ρR (t : ℂ) ov0 b) b) = mk a.fv hm := by
    have := gR_coe (z₀ := (t : ℂ)) (ov := ov0) b hgb
    rw [gR] at this
    change ((UE.val (xR (t : ℂ) ov0 b) (ρR (t : ℂ) ov0 b) b : Uni.RM.RF (t : ℂ) ov0 b) :
      Mer (t : ℂ)) = _
    rw [this, mk_eq_mk]
    exact hfe.symm.filter_mono nhdsWithin_le_nhds
  have hv : ∀ u : UE, (∀ s ∈ u.nodes, s ∈ b.nodes) →
      (DS (Uni.RM.T (t : ℂ) ov0 b)).val.toRingHom
        (UE.val (xR (t : ℂ) ov0 b) (ρR (t : ℂ) ov0 b) u) =
        UE.val (xM (t : ℂ)) (ρM (t : ℂ) ov0) u := fun u hu ↦ val_R_coe b u hu
  have hd : ∀ z : Uni.RM.RF (t : ℂ) ov0 b,
      (DS (Uni.RM.T (t : ℂ) ov0 b)).val.toRingHom (z′) =
        ((DS (Uni.RM.T (t : ℂ) ov0 b)).val.toRingHom z)′ := fun _ ↦ rfl
  rw [hL, map_add, hd, hv A.1 hsG, val_M A.1 hG, map_list_sum, List.map_map] at h2
  rw [h2]
  congr 2
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp, map_mul, map_inv₀, hd, hv p.2 (hsD p hp), map_ratCast]

end Uni.R294
