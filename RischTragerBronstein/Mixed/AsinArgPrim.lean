import RischTragerBronstein.Mixed.AsinDep
import RischTragerBronstein.Mixed.UnifiedTrigArg

/-!
# An exponential of `S · u` after the arcsine substitution: the shape `expArgPrim` over
`ℚ(i)(T)` (a149)

`cos(x asin x)`, `sin(x asin(x/2))`: after a140's reading in `u` (`x = sin u`, the derivation
rescaled by `dx/du`) and `T = exp(i u)`, the integrand has the nodes `i`, `T` and `exp(i S u)`
with `S = (T − 1/T)/(2i)`. The argument `i S u` is `S θ` for `θ = i u`, a polynomial of degree one
in the logarithm `θ` of `T` (`D θ = 1/T` for `D = (i T)⁻¹ d/du`, `D T = 1`). The tower
`ℚ(i)(T)(θ)(exp(S θ))` is the shape `expArgPrim` of `Tower.decide3` (`θ′ = 1/T`, the argument a
polynomial in `θ` over `ℚ(i)(T)`), the integrator a133 used for `x cos(x log x)` over `ℚ(i)(x)`
(`UnifiedTrigArg.apFor`): here over `ℚ(i)(T)` with `T` an exponential of the variable, read as in
a133's `tqFor1` (`v = exp(α x)`, `θ = α x`, `x = θ/α`).

* `toMEv`: the tree of an argument over the atoms `0 ↦ v`, `1 ↦ θ`, `3 ↦ i`; `toMEv_val`;
* **`apvFor_spec`**: `decide3` of the shape `expArgPrim` decides `φ e` (`φ = (α v)⁻¹`), hence `e`
  (`hasElementaryIntegral_rescale_iff`);
* **`apvDecide_ok : UOK apvDecide`** (the exponential nodes as the variable, in turn).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

namespace AVP

/-- The tree over the atoms `0 ↦ nv`, `1 ↦ θ = α x`, `3 ↦ κ` (no other node): `x` is `θ/α`. -/
def toMEv (rκ nv : UE) (aT : ME) : UE → Option ME
  | .x => some (ME.mul (ME.inv aT) (ME.atom 1))
  | .cst q => some (ME.cst q)
  | .add a b => (toMEv rκ nv aT a).bind fun a' ↦
      (toMEv rκ nv aT b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b => (toMEv rκ nv aT a).bind fun a' ↦
      (toMEv rκ nv aT b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toMEv rκ nv aT a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEv rκ nv aT a).bind fun a' ↦ some (ME.inv a')
  | .root n a => if UE.root n a = rκ then some (ME.atom 3) else none
  | .exp a => if UE.exp a = nv then some (ME.atom 0) else none
  | .log _ => none
  | .atan _ => none

lemma toMEv_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (rκ nv : UE) (aT : ME)
    (g : ℕ → E) (a : E) (ha : aT.ev g = a)
    (h0 : g 0 = ρ nv) (h1 : g 1 = a * x) (h3 : g 3 = ρ rκ) (ha0 : a ≠ 0) :
    ∀ (e : UE) (t : ME), toMEv rκ nv aT e = some t → t.ev g = UE.val x ρ e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    rw [ME.ev, ME.ev, ME.ev, ha, h1, UE.val]
    field_simp
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a' b, t, h => by
    obtain ⟨a'', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEv_val x ρ rκ nv aT g a ha h0 h1 h3 ha0 a' a'' h₁,
      toMEv_val x ρ rκ nv aT g a ha h0 h1 h3 ha0 b b' h₂]
  | .mul a' b, t, h => by
    obtain ⟨a'', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEv_val x ρ rκ nv aT g a ha h0 h1 h3 ha0 a' a'' h₁,
      toMEv_val x ρ rκ nv aT g a ha h0 h1 h3 ha0 b b' h₂]
  | .neg a', t, h => by
    obtain ⟨a'', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEv_val x ρ rκ nv aT g a ha h0 h1 h3 ha0 a' a'' h₁]
  | .inv a', t, h => by
    obtain ⟨a'', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEv_val x ρ rκ nv aT g a ha h0 h1 h3 ha0 a' a'' h₁]
  | .root n a', t, h => by
    by_cases hr : UE.root n a' = rκ
    · rw [toMEv, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, hr, h3]
    · rw [toMEv, if_neg hr] at h
      cases h
  | .exp a', t, h => by
    by_cases hv : UE.exp a' = nv
    · rw [toMEv, if_pos hv] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, hv, h0]
    · rw [toMEv, if_neg hv] at h
      cases h
  | .log _, t, h => by cases h
  | .atan _, t, h => by cases h

/-- The shape `expArgPrim` for `θ′ = 1/v` and the argument code `a`. -/
def apvSp {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] (a : GPoly (GFrac (NFC.NF f))) :
    Tower.Tower3Spec (NFC.NF f) :=
  .expArgPrim [1] [0, 1] (CPoly.integrateRational [1] [0, 1]) a

/-- **The variable `v = exp av` (`av = β + α x`), `θ = α x`, one more exponential `exp b` with
`b` a polynomial in `θ` over `ℚ(i)(v)`**: the nodes of `e` are `i`, `exp av`, `exp b`; the
decision `Tower.decide3` of the shape `expArgPrim` over `ℚ(i)(v)` for `φ e`, `φ = (α v)⁻¹`. -/
def apvFor (av b e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, .exp av, .exp b] then
      (polyK fIae UT.kap av).bind fun pv ↦
        match trim pv with
        | [_, α] =>
          (tqAlpha fIae α).bind fun ak ↦
          (toMEv UT.kap (.exp av) (tqAT ak) b).bind fun tA ↦
          (Tower.argCodeP ([1] : CPoly (NFC.NF fIae)) [0, 1] (fun _ ↦ NFC.mk fIae [0, 1])
            tA).bind fun a ↦
            if (apvSp a).certs then
              (toMEθ UT.kap (.exp av) (.exp b) (tqAT ak) e).map fun t ↦
                Tower.decide3 (apvSp a) (fun _ ↦ NFC.mk fIae [0, 1])
                  (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t)
            else none
        | _ => none
    else none
  else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the rescaled derivation, the number field `ℚ(i)` as a field of constants
theorem apvFor_spec (av b e : UE) (ans : Bool) (h : apvFor av b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold apvFor at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨pv, hpv, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i β α htrimv
    obtain ⟨ak, hak, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tA, htA, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨acode, hacode, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hcert
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    -- `i`
    have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) :=
      hR.1 2 (.cst (-1)) (hmem UT.kap List.mem_cons_self)
    have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
    have hκ0 : ρ UT.kap ≠ 0 := by
      intro h0
      rw [h0] at hκn
      norm_num at hκn
    have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
      simp [fIae, CPoly.toPoly]
      push_cast at hκn
      linear_combination hκn
    obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
    have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
    have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
    -- `α`, as a tree
    obtain ⟨a, hadef⟩ : ∃ a : E, a = ι α := ⟨_, rfl⟩
    obtain ⟨k, c⟩ := ak
    obtain ⟨hc0, hk⟩ := tqAlpha_spec fIae α k c hak
    have haT : ∀ g : ℕ → E, g 3 = ρ UT.kap → (tqAT (k, c)).ev g = a := by
      intro g hg3
      rcases hk with ⟨rfl, hα⟩ | ⟨rfl, hα⟩
      · rw [hadef, hα, map_ratCast]
        rfl
      · rw [hadef, hα, map_mul, map_ratCast, hιg]
        show ((c : ℚ) : E) * g 3 = _
        rw [hg3]
    have ha0 : a ≠ 0 := by
      rcases hk with ⟨rfl, hα⟩ | ⟨rfl, hα⟩
      · rw [hadef, hα, map_ratCast]
        exact Rat.cast_ne_zero.mpr hc0
      · rw [hadef, hα, map_mul, map_ratCast, hιg]
        exact mul_ne_zero (Rat.cast_ne_zero.mpr hc0) hκ0
    -- the variable
    have hV := hR.2.1 av (hmem _ (by simp))
    have hT := hR.2.1 b (hmem _ (by simp))
    obtain ⟨V, hVdef⟩ : ∃ V : E, V = ρ (.exp av) := ⟨_, rfl⟩
    rw [← hVdef] at hV
    have hvd : (UE.val x ρ av)′ = a := by
      rw [polyK_val x ρ fIae UT.kap ι hιg av pv hpv, deriv_eval₂_const ι hιc x hx,
        ← toPoly_trim pv, htrimv, hadef]
      simp [CPoly.toPoly]
    have hV1 : V′ = a * V := by rw [hV.1, hvd]
    have hV0 := hV.2
    obtain ⟨φ, hφdef⟩ : ∃ φ : E, φ = (a * V)⁻¹ := ⟨_, rfl⟩
    have hφ0 : φ ≠ 0 := by rw [hφdef]; exact inv_ne_zero (mul_ne_zero ha0 hV0)
    -- the derivation `(α v)⁻¹ d/dx`
    have hd : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun z ↦ rfl
    have hu : (rescale dE φ).deriv V = 1 := by
      rw [hd, hV1, hφdef, inv_mul_cancel₀ (mul_ne_zero ha0 hV0)]
    have hιc' : ∀ r, (rescale dE φ).deriv (ι r) = 0 := fun r ↦ by
      rw [hd, hιc, mul_zero]
    obtain ⟨θ, hθdef⟩ : ∃ θ : E, θ = a * x := ⟨_, rfl⟩
    have ha' : a′ = 0 := by rw [hadef]; exact hιc α
    have hθ : (rescale dE φ).deriv θ = eval₂ ι V (toPoly ([1] : CPoly (NFC.NF fIae))) /
        eval₂ ι V (toPoly ([0, 1] : CPoly (NFC.NF fIae))) := by
      rw [hd, hθdef, Derivation.leibniz, ha', hx, hφdef]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
      simp [CPoly.toPoly]
      field_simp
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx
      exact zero_ne_one hx
    have hθ0 : θ ≠ 0 := by rw [hθdef]; exact mul_ne_zero ha0 hx0
    -- the argument
    have hgA3 : Tower.envA ι V θ (fun _ ↦ NFC.mk fIae [0, 1]) 3 = ρ UT.kap := by
      show ι (NFC.mk fIae [0, 1]) = _
      exact hιg
    have hbv : tA.ev (Tower.envA ι V θ (fun _ ↦ NFC.mk fIae [0, 1])) = UE.val x ρ b :=
      toMEv_val x ρ UT.kap (.exp av) (tqAT (k, c)) _ a (haT _ hgA3) hVdef hθdef hgA3 ha0 b tA htA
    have hT1 : (rescale dE φ).deriv (ρ (.exp b)) =
        (rescale dE φ).deriv (tA.ev (Tower.envA ι V θ (fun _ ↦ NFC.mk fIae [0, 1]))) *
          ρ (.exp b) := by
      rw [hbv, hd, hd, hT.1]
      ring
    have gen : ∀ z : E, z ∈ @Subfield.closure E _ (({V, θ, ρ (.exp b)} : Set E) ∪
        {c : E | (rescale dE φ).deriv c = 0}) := by
      intro z
      have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
          insert x (ρ '' {s | s ∈ e.nodes})) := hG z
      refine Subfield.closure_le.mpr ?_ hz
      have hcst : ∀ k : Kc, algebraMap Kc E k ∈ @Subfield.closure E _
          (({V, θ, ρ (.exp b)} : Set E) ∪
          {c : E | (rescale dE φ).deriv c = 0}) := fun k ↦ Subfield.subset_closure (Or.inr (by
        show (rescale dE φ).deriv (algebraMap Kc E k) = 0
        rw [hd, deriv_algebraMap, hC, map_zero, mul_zero]))
      rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
      · exact hcst k
      · have hxe : w = a⁻¹ * θ := by rw [hθdef]; field_simp
        rw [hxe]
        obtain ⟨k, hk⟩ := hconst _ (show (a⁻¹)′ = 0 by rw [Derivation.leibniz_inv, ha', smul_zero])
        rw [← hk]
        exact mul_mem (hcst k) (Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl))))
      · rcases List.mem_cons.mp (hsub s hs) with rfl | h2
        · obtain ⟨k, hk⟩ := hconst _ hκ'
          rw [← hk]
          exact hcst k
        · rcases List.mem_cons.mp h2 with rfl | h3
          · rw [← hVdef]
            exact Subfield.subset_closure (Or.inl (Or.inl rfl))
          · rw [List.mem_singleton.mp h3]
            exact Subfield.subset_closure (Or.inl (Or.inr (Or.inr rfl)))
    letI : Differential (NFC.NF fIae) := ⟨0⟩
    have key := @Tower.decide3_expArgPrim_code (NFC.NF fIae) _ _ _ _ _ _ E _ (rescale dE φ) _
      (fun _ ↦ rfl) [1] [0, 1] (CPoly.integrateRational [1] [0, 1])
      (fun _ ↦ NFC.mk fIae [0, 1]) tA acode hacode hcert ι V θ (ρ (.exp b)) hιc' hu hθ hθ0
      hT1 hT.2 gen (ME.mul (ME.inv (ME.mul (tqAT (k, c)) (ME.atom 0))) t)
    have htv := toMEθ_val x ρ UT.kap (.exp av) (.exp b) (tqAT (k, c))
      (Tower.envEE ι V θ (ρ (.exp b)) fun _ ↦ NFC.mk fIae [0, 1]) a
      (haT _ (by show ι (NFC.mk fIae [0, 1]) = _; exact hιg)) hVdef hθdef rfl
      (by show ι (NFC.mk fIae [0, 1]) = _; exact hιg) ha0 e t ht
    have hval : (ME.mul (ME.inv (ME.mul (tqAT (k, c)) (ME.atom 0))) t).ev
        (Tower.envEE ι V θ (ρ (.exp b)) fun _ ↦ NFC.mk fIae [0, 1]) = φ * UE.val x ρ e := by
      rw [ME.ev, ME.ev, ME.ev, htv, haT _ (by show ι (NFC.mk fIae [0, 1]) = _; exact hιg), hφdef]
      rfl
    rw [hval] at key
    have hres := hasElementaryIntegral_rescale_iff dE φ (UE.val x ρ e) hφ0
    exact ⟨fun h1 ↦ hres.mp (key.mpr h1), fun h1 ↦ key.mp (hres.mpr h1)⟩
  · cases h

end Spec

/-- **The exponential nodes as the variable, in turn.** -/
def apvDecide (e : UE) : Option Bool :=
  match expNodes e with
  | [.exp a, .exp b] => firstAns [apvFor a b e, apvFor b a e]
  | _ => none

theorem apvDecide_ok : UOK apvDecide := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold apvDecide at h
  split at h
  · have hm := firstAns_mem _ ans h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1
    · exact apvFor_spec _ _ e ans h1.symm hC hconst x ρ hx hR hG
    · exact apvFor_spec _ _ e ans h1.symm hC hconst x ρ hx hR hG
  · cases h

end AVP

end Uni
