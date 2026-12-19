import RischTragerBronstein.Mixed.GermSteps
import RischTragerBronstein.Mixed.RealModelTrig
import RischTragerBronstein.Mixed.LWCheckDep
import RischTragerBronstein.Mixed.TrigShiftAlg
import RischTragerBronstein.Mixed.MuTransc
import RischTragerBronstein.Mixed.GoodPoint

/-!
# The real-germ bridge for `tDecideSN` and `tDecideSA` (`cos h` transcendental discharged, a172)

`tDecideSN` (`Mixed/UnifiedTrigShiftR.lean`, `Mixed/UnifiedTrigShiftV.lean`) and `tDecideSA`
(`Mixed/TrigShiftAlg.lean`) decide expressions in `sin bⱼ`, `cos bⱼ` whose polynomial arguments
differ by rational or quadratic-irrational constants (`bⱼ = kⱼ β + nⱼ h`, `kⱼ ≠ 0`), under the
abstract differential-field hypotheses of `tDecideS_spec` (`S = sin β`, `C = cos β`, constants
`P = cos h`, `Q = sin h` with `P` transcendental over `ℚ`).

Here both routes are proved for the functions themselves in the germ model `LW.eT bs e`
(`Mixed/RealModelTrig.lean`):

* **Multiple-angle identities on `ℂ` and on germs**: `csK_sin_cos`, `csZ_cos_sin`, `rot_cos_sin`
  (`US.rot (sin θ) (cos θ) (cos h) (sin h) k n = (cos(k θ + n h), sin(k θ + n h))`), lifted to
  `Mer z₀` (`sinG_coe`, `cosG_coe`, `val_utn_eq_us`);
* **The base germ field with `exp(i β)`**: `eβ := eT [ueOfPoly β] (.u u.core)`. Every generator of
  `DS (T (eT bs e))` lies in `DS (T eβ)` (`exp(i(kⱼ β + nⱼ h)) = exp(i nⱼ h) · exp(i β)^{kⱼ}` and
  any constant node `√m` lies in `ℂ`), while `DS (T eβ)` is generated over `DS (T (eT bs e))` by
  the single exponential germ `exp(i β(z))`, so `hei_DS_of_expPolySteps` transfers
  `HasElementaryIntegral`;
* **`Transcendental ℚ (cos h)` discharged**: `η ≠ 0` (enforced by `shiftRead`) and
  `h₁ + h₂ √m ≠ 0` (enforced by `shiftReadA` for irrational `√m`) are nonzero algebraic numbers,
  so `cos h` is transcendental over `ℚ` by `Uni.mu_transc_of_algebraic` (Hermite–Lindemann /
  Schanuel);
* Composed theorems: **`Uni.LW.tDecideSN_real`**, **`Uni.LW.tDecideSA_real`**.

`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`, `RTB.Schanuel.schanuel`.
-/

open Filter Topology Set Polynomial Differential IntermediateField
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace Uni.LW

open RM CPoly Biquad

local notation "ov₀" => (fun _ : UE ↦ (none : Option ℂ))

/-! ### Multiple-angle formulas on `ℂ` and through ring homomorphisms -/

lemma csK_sin_cos (θ : ℂ) :
    ∀ k : ℕ, UT.csK (Complex.sin θ) (Complex.cos θ) k =
      (Complex.cos ((k : ℂ) * θ), Complex.sin ((k : ℂ) * θ))
  | 0 => by simp [UT.csK]
  | k + 1 => by
    rw [US.csK_succ, csK_sin_cos θ k]
    simp only [US.mulP, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Complex.cos_add, Complex.sin_add]

lemma csZ_cos_sin (h : ℂ) :
    ∀ n : ℤ, US.csZ (Complex.cos h) (Complex.sin h) n =
      (Complex.cos ((n : ℂ) * h), Complex.sin ((n : ℂ) * h))
  | .ofNat m => by
    simp only [US.csZ, Int.ofNat_eq_natCast, Int.cast_natCast]
    exact csK_sin_cos h m
  | .negSucc m => by
    simp only [US.csZ, csK_sin_cos h (m + 1), Int.cast_negSucc, neg_mul,
      Complex.cos_neg, Complex.sin_neg]

lemma rot_cos_sin (θ h : ℂ) (k : ℕ) (n : ℤ) :
    US.rot (Complex.sin θ) (Complex.cos θ) (Complex.cos h) (Complex.sin h) k n =
      (Complex.cos ((k : ℂ) * θ + (n : ℂ) * h), Complex.sin ((k : ℂ) * θ + (n : ℂ) * h)) := by
  simp only [US.rot, csK_sin_cos, csZ_cos_sin, US.mulP,
    Complex.cos_add, Complex.sin_add]

private lemma ue_val_map {E₁ E₂ : Type*} [Field E₁] [Field E₂] (φ : E₁ →+* E₂)
    (x : E₁) (ρ : UE → E₁) :
    ∀ w : UE, φ (UE.val x ρ w) = UE.val (φ x) (fun s ↦ φ (ρ s)) w
  | .x => rfl
  | .cst c => map_ratCast φ c
  | .add a b => by simp only [UE.val, map_add, ue_val_map φ x ρ a, ue_val_map φ x ρ b]
  | .mul a b => by simp only [UE.val, map_mul, ue_val_map φ x ρ a, ue_val_map φ x ρ b]
  | .neg a => by simp only [UE.val, map_neg, ue_val_map φ x ρ a]
  | .inv a => by simp only [UE.val, map_inv₀, ue_val_map φ x ρ a]
  | .root _ _ => rfl
  | .exp _ => rfl
  | .log _ => rfl
  | .atan _ => rfl

lemma csK_map {E₁ E₂ : Type*} [Field E₁] [Field E₂] (φ : E₁ →+* E₂) (S C : E₁) :
    ∀ k : ℕ, UT.csK (φ S) (φ C) k = (φ (UT.csK S C k).1, φ (UT.csK S C k).2)
  | 0 => by simp [UT.csK]
  | k + 1 => by
    simp only [UT.csK, csK_map φ S C k, map_sub, map_add, map_mul]

lemma csZ_map {E₁ E₂ : Type*} [Field E₁] [Field E₂] (φ : E₁ →+* E₂) (P Q : E₁) :
    ∀ n : ℤ, US.csZ (φ P) (φ Q) n = (φ (US.csZ P Q n).1, φ (US.csZ P Q n).2)
  | .ofNat m => by simp only [US.csZ, csK_map]
  | .negSucc m => by simp only [US.csZ, csK_map, map_neg]

lemma utn_val_map {E₁ E₂ : Type*} [Field E₁] [Field E₂] (φ : E₁ →+* E₂)
    (x : E₁) (ρ : UE → E₁) (S C : ℕ → E₁) :
    ∀ d : UTN, φ (d.val x ρ S C) =
      d.val (φ x) (fun s ↦ φ (ρ s)) (fun j ↦ φ (S j)) (fun j ↦ φ (C j))
  | .u w => ue_val_map φ x ρ w
  | .add a b => by simp only [UTN.val, map_add, utn_val_map φ x ρ S C a, utn_val_map φ x ρ S C b]
  | .mul a b => by simp only [UTN.val, map_mul, utn_val_map φ x ρ S C a, utn_val_map φ x ρ S C b]
  | .neg a => by simp only [UTN.val, map_neg, utn_val_map φ x ρ S C a]
  | .inv a => by simp only [UTN.val, map_inv₀, utn_val_map φ x ρ S C a]
  | .sinK j m => by simp only [UTN.val, csK_map]
  | .cosK j m => by simp only [UTN.val, csK_map]

lemma us_val_map {E₁ E₂ : Type*} [Field E₁] [Field E₂] (φ : E₁ →+* E₂)
    (x : E₁) (ρ : UE → E₁) (S C P Q : E₁) :
    ∀ u : US, φ (u.val x ρ S C P Q) =
      u.val (φ x) (fun s ↦ φ (ρ s)) (φ S) (φ C) (φ P) (φ Q)
  | .u w => ue_val_map φ x ρ w
  | .add a b => by
    simp only [US.val, map_add, us_val_map φ x ρ S C P Q a, us_val_map φ x ρ S C P Q b]
  | .mul a b => by
    simp only [US.val, map_mul, us_val_map φ x ρ S C P Q a, us_val_map φ x ρ S C P Q b]
  | .neg a => by simp only [US.val, map_neg, us_val_map φ x ρ S C P Q a]
  | .inv a => by simp only [US.val, map_inv₀, us_val_map φ x ρ S C P Q a]
  | .sinK k n => by simp only [US.val, csK_map, csZ_map, map_add, map_mul]
  | .cosK k n => by simp only [US.val, csK_map, csZ_map, map_sub, map_mul]

lemma us_val_congr {E : Type*} [Field E] (x : E) {ρ₁ ρ₂ : UE → E} (S C P Q : E) :
    ∀ u : US, (∀ s ∈ u.core.nodes, ρ₁ s = ρ₂ s) → u.val x ρ₁ S C P Q = u.val x ρ₂ S C P Q
  | .u w, h => UE.val_congr x ρ₁ ρ₂ w h
  | .add a b, h => by
    simp only [US.val,
      us_val_congr x S C P Q a (fun s hs ↦ h s (List.mem_append_left _ hs)),
      us_val_congr x S C P Q b (fun s hs ↦ h s (List.mem_append_right _ hs))]
  | .mul a b, h => by
    simp only [US.val,
      us_val_congr x S C P Q a (fun s hs ↦ h s (List.mem_append_left _ hs)),
      us_val_congr x S C P Q b (fun s hs ↦ h s (List.mem_append_right _ hs))]
  | .neg a, h => by simp only [US.val, us_val_congr x S C P Q a h]
  | .inv a, h => by simp only [US.val, us_val_congr x S C P Q a h]
  | .sinK _ _, _ => rfl
  | .cosK _ _, _ => rfl

lemma usOfN_core_nodes (ks : List (ℤ × ℤ)) :
    ∀ (e : UTN) (u : US), usOfN ks e = some u → u.core.nodes = e.core.nodes
  | .u w, u, h => by obtain rfl := Option.some.inj h; rfl
  | .add a c, u, h => by
    simp only [usOfN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c', hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [US.core, UTN.core, UE.nodes,
      usOfN_core_nodes ks a a' ha, usOfN_core_nodes ks c c' hc]
  | .mul a c, u, h => by
    simp only [usOfN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c', hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [US.core, UTN.core, UE.nodes,
      usOfN_core_nodes ks a a' ha, usOfN_core_nodes ks c c' hc]
  | .neg a, u, h => by
    simp only [usOfN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [US.core, UTN.core, usOfN_core_nodes ks a a' ha]
  | .inv a, u, h => by
    simp only [usOfN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [US.core, UTN.core, usOfN_core_nodes ks a a' ha]
  | .sinK j m, u, h => by
    simp only [usOfN] at h
    obtain ⟨⟨k, n⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h <;> obtain rfl := Option.some.inj h <;> rfl
  | .cosK j m, u, h => by
    simp only [usOfN] at h
    obtain ⟨⟨k, n⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h <;> obtain rfl := Option.some.inj h <;> rfl

/-! ### Germs of `sinG` and `cosG` -/

lemma sin_eq_exp_I (w : ℂ) :
    (2 * Complex.I)⁻¹ * (Complex.exp (Complex.I * w) - (Complex.exp (Complex.I * w))⁻¹) =
      Complex.sin w := by
  rw [← Complex.exp_neg, Complex.sin]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  apply mul_left_cancel₀ h2I
  rw [← mul_assoc, mul_inv_cancel₀ h2I, one_mul, mul_comm w Complex.I,
    show -w * Complex.I = -(Complex.I * w) by ring]
  linear_combination (Complex.exp (Complex.I * w) - Complex.exp (-(Complex.I * w))) *
    Complex.I_mul_I

lemma cos_eq_exp_I (w : ℂ) :
    (1 / 2 : ℂ) * (Complex.exp (Complex.I * w) + (Complex.exp (Complex.I * w))⁻¹) =
      Complex.cos w := by
  rw [← Complex.exp_neg, Complex.cos, mul_comm w Complex.I,
    show -w * Complex.I = -(Complex.I * w) by ring]
  ring

lemma sinG_coe {z₀ : ℂ} {bs : List UE} {e : UTN} (hg : Good z₀ ov₀ (eT bs e))
    {j : ℕ} (hj : j < bs.length) :
    ∃ hm, cR z₀ (eT bs e) (sinG z₀ bs e j) =
      mk (fun z ↦ Complex.sin (fv ov₀ (UTN.arg bs j) z)) hm := by
  obtain ⟨hmτ, hτ⟩ := tau_coe (e := e) hg hj
  have hsin_eq : (fun z ↦ Complex.sin (fv ov₀ (UTN.arg bs j) z)) =
      fun z ↦ (2 * Complex.I)⁻¹ *
        (Complex.exp (Complex.I * fv ov₀ (UTN.arg bs j) z) -
          (Complex.exp (Complex.I * fv ov₀ (UTN.arg bs j) z))⁻¹) := by
    funext z; exact (sin_eq_exp_I _).symm
  have hms : MeromorphicAt (fun z ↦ Complex.sin (fv ov₀ (UTN.arg bs j) z)) z₀ := by
    rw [hsin_eq]; exact (MeromorphicAt.const _ z₀).mul (hmτ.sub hmτ.inv)
  refine ⟨hms, ?_⟩
  simp only [sinG, map_mul, map_sub, map_inv₀]
  change algebraMap ℂ (Mer z₀) (2 * Complex.I)⁻¹ *
      (((tauG z₀ bs e j : RM.RF z₀ ov₀ (eT bs e)) : Mer z₀) -
        ((tauG z₀ bs e j : RM.RF z₀ ov₀ (eT bs e)) : Mer z₀)⁻¹) = _
  rw [hτ, Mer.algebraMap_eq, mk_inv, mk_sub, mk_mul, mk_eq_mk]
  exact Eventually.of_forall fun z ↦ sin_eq_exp_I _

lemma cosG_coe {z₀ : ℂ} {bs : List UE} {e : UTN} (hg : Good z₀ ov₀ (eT bs e))
    {j : ℕ} (hj : j < bs.length) :
    ∃ hm, cR z₀ (eT bs e) (cosG z₀ bs e j) =
      mk (fun z ↦ Complex.cos (fv ov₀ (UTN.arg bs j) z)) hm := by
  obtain ⟨hmτ, hτ⟩ := tau_coe (e := e) hg hj
  have hcos_eq : (fun z ↦ Complex.cos (fv ov₀ (UTN.arg bs j) z)) =
      fun z ↦ (1 / 2 : ℂ) *
        (Complex.exp (Complex.I * fv ov₀ (UTN.arg bs j) z) +
          (Complex.exp (Complex.I * fv ov₀ (UTN.arg bs j) z))⁻¹) := by
    funext z; exact (cos_eq_exp_I _).symm
  have hmc : MeromorphicAt (fun z ↦ Complex.cos (fv ov₀ (UTN.arg bs j) z)) z₀ := by
    rw [hcos_eq]; exact (MeromorphicAt.const _ z₀).mul (hmτ.add hmτ.inv)
  refine ⟨hmc, ?_⟩
  simp only [cosG, map_mul, map_add, map_inv₀]
  change algebraMap ℂ (Mer z₀) (1 / 2) *
      (((tauG z₀ bs e j : RM.RF z₀ ov₀ (eT bs e)) : Mer z₀) +
        ((tauG z₀ bs e j : RM.RF z₀ ov₀ (eT bs e)) : Mer z₀)⁻¹) = _
  rw [hτ, Mer.algebraMap_eq, mk_inv, mk_add, mk_mul, mk_eq_mk]
  exact Eventually.of_forall fun z ↦ cos_eq_exp_I _

/-! ### Polynomials `ueOfPoly` -/

lemma nodes_ueOfPoly : ∀ p : CPoly ℚ, (ueOfPoly p).nodes = []
  | [] => rfl
  | _ :: p => by simp [ueOfPoly, UE.nodes, nodes_ueOfPoly p]

lemma fv_ueOfPoly (z : ℂ) : ∀ p : CPoly ℚ, fv ov₀ (ueOfPoly p) z = P z p
  | [] => by simp [ueOfPoly, fv, P]
  | c :: p => by
    simp only [ueOfPoly, fv, Pi.add_apply, Pi.mul_apply]
    rw [fv_ueOfPoly z p]
    simp [P, CPoly.toPoly_cons]

lemma good_tau_ueOfPoly (z₀ : ℂ) (β : CPoly ℚ) : Good z₀ ov₀ (UT.tau (ueOfPoly β)) := by
  refine ⟨⟨⟨trivial, two_ne_zero, Or.inr ⟨-1, rfl⟩⟩,
      good_of_nodes _ (by simp [nodes_ueOfPoly])⟩,
    fun _ hc ↦ absurd hc (by simp), fun _ ↦ ?_⟩
  have hf : fv ov₀ (.mul UT.kap (ueOfPoly β)) =
      fun z ↦ Complex.I * aeval z (CPoly.toPoly β) := by
    funext z; simp only [fv, Pi.mul_apply, fv_kap, fv_ueOfPoly, P]
  rw [hf]
  exact analyticAt_const.mul ((Polynomial.differentiable_aeval _).analyticAt z₀)

/-! ### The unified real-germ bridge for shifted arguments `bⱼ = kⱼ β + nⱼ h` -/

theorem tDecideShift_real (z₀ : ℂ) (bs : List UE) (e : UTN) (β : CPoly ℚ) (η : ℚ)
    (ks : List (ℤ × ℤ)) (u : US) (ans : Bool) (hC : ℂ)
    (hPt : Transcendental ℚ (Complex.cos hC))
    (hus : usOfN ks e = some u)
    (htd : tDecideS (ueOfPoly β) η u = some ans)
    (hlen : ks.length = bs.length)
    (hknz : ∀ p ∈ ks, p.1 ≠ 0)
    (harg : ∀ j (k n : ℤ), ks[j]? = some (k, n) →
      ∀ z : ℂ, fv ov₀ (UTN.arg bs j) z = (k : ℂ) * fv ov₀ (ueOfPoly β) z + (n : ℂ) * hC)
    (hbs_xfree : ∀ s ∈ (UTN.sumL bs).nodes, xFree s = true)
    (hg : Good z₀ ov₀ (eT bs e)) :
    ans = true ↔ HasElementaryIntegral (UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (sinG z₀ bs e) (cosG z₀ bs e) e) := by
  letI := cDiff
  set βU := ueOfPoly β
  set e₀ : UTN := .u u.core
  have hcore_eq : u.core.nodes = e.core.nodes := usOfN_core_nodes ks e u hus
  have hg_core : Good z₀ ov₀ u.core := by
    refine good_of_nodes u.core fun s hs ↦ ?_
    rw [hcore_eq] at hs
    exact good_of_node _ hg s (shadow_sub _ (List.mem_append_right _ hs))
  have hg₀ : Good z₀ ov₀ (eT [βU] e₀) := by
    refine ⟨⟨⟨good_of_nodes _ (by simp [βU, nodes_ueOfPoly]), trivial⟩, hg_core⟩, ?_⟩
    exact ⟨good_tau_ueOfPoly z₀ β, trivial⟩
  set F₀ := RM.RF z₀ ov₀ (eT [βU] e₀)
  set F₁ := RM.RF z₀ ov₀ (eT bs e)
  have := DF_diffAlg (T z₀ ov₀ (eT [βU] e₀))
  have := DF_diffAlg (T z₀ ov₀ (eT bs e))
  set x₀ := xR z₀ ov₀ (eT [βU] e₀)
  set ρ₀ := ρR z₀ ov₀ (eT [βU] e₀)
  set S₀ := sinG z₀ [βU] e₀ 0
  set C₀ := cosG z₀ [βU] e₀ 0
  set P₀ : F₀ := algebraMap ℂ F₀ (Complex.cos hC)
  set Q₀ : F₀ := algebraMap ℂ F₀ (Complex.sin hC)
  -- 1. `tDecideS_spec` in `F₀`
  have hsh_sub : ∀ s ∈ (u.shadow βU).nodes, s ∈ (e₀.shadow [βU]).nodes := by
    intro s hs
    simp only [e₀, βU, US.shadow, UTN.shadow, UTN.core, UTN.sumL, UE.nodes, nodes_ueOfPoly,
      List.nil_append, List.append_nil] at hs ⊢
    exact hs
  have hsh_sup : ∀ s ∈ (e₀.shadow [βU]).nodes, s ∈ (u.shadow βU).nodes := by
    intro s hs
    simp only [e₀, βU, US.shadow, UTN.shadow, UTN.core, UTN.sumL, UE.nodes, nodes_ueOfPoly,
      List.nil_append, List.append_nil] at hs ⊢
    exact hs
  have hR₀ : UE.Realizes x₀ ρ₀ (u.shadow βU) :=
    realizesN_mono (shadow_realizes hg₀) hsh_sub
  have harg0 : UTN.arg [βU] 0 = βU := rfl
  have hS₀' : S₀′ = (UE.val x₀ ρ₀ βU)′ * C₀ := by
    simpa [S₀, C₀, harg0] using sinG_deriv hg₀ 0 (by simp)
  have hC₀' : C₀′ = -((UE.val x₀ ρ₀ βU)′ * S₀) := by
    simpa [S₀, C₀, harg0] using cosG_deriv hg₀ 0 (by simp)
  have hSC₀ : S₀ ^ 2 + C₀ ^ 2 = 1 := sinG_cosG hg₀ 0 (by simp)
  have hP₀' : P₀′ = 0 := alg_deriv _
  have hQ₀' : Q₀′ = 0 := alg_deriv _
  have hPQ₀ : P₀ ^ 2 + Q₀ ^ 2 = 1 := by
    simp only [P₀, Q₀]
    rw [← map_pow, ← map_pow, ← map_add, Complex.cos_sq_add_sin_sq, map_one]
  have hPt₀ : Transcendental ℚ P₀ := transcendental_hom (algebraMap ℂ F₀) hPt
  have hG₀ : ∀ z : F₀, z ∈ IntermediateField.adjoin ℂ (({x₀, S₀, C₀} : Set F₀) ∪
      ρ₀ '' {s | s ∈ (u.shadow βU).nodes}) := by
    intro z
    refine (IntermediateField.adjoin_le_iff.mpr ?_) (gen_T hg₀ z)
    rintro y (rfl | ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨s, hs, rfl⟩))
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert _ _))
    · have hj0 : j = 0 := by simpa using hj
      subst hj0
      exact IntermediateField.subset_adjoin _ _
        (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · have hj0 : j = 0 := by simpa using hj
      subst hj0
      exact IntermediateField.subset_adjoin _ _
        (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨s, hsh_sup s hs, rfl⟩)
  have hspec₀ := tDecideS_spec βU η u ans htd (Kc := ℂ) (fun _ ↦ rfl) x₀ ρ₀ S₀ C₀ P₀ Q₀
    (xR_deriv _) hR₀ hS₀' hC₀' hSC₀ hP₀' hQ₀' hPQ₀ hPt₀ hG₀
  -- 2. Equality of the two germs in `Mer z₀`
  set f₁ : F₁ := UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
    (sinG z₀ bs e) (cosG z₀ bs e) e
  set f₀ : F₀ := u.val x₀ ρ₀ S₀ C₀ P₀ Q₀
  have hf_eq : (f₁ : Mer z₀) = (f₀ : Mer z₀) := by
    change cR z₀ (eT bs e) f₁ = cR z₀ (eT [βU] e₀) f₀
    rw [utn_val_map, us_val_map]
    set SM := cR z₀ (eT [βU] e₀) S₀
    set CM := cR z₀ (eT [βU] e₀) C₀
    set PM := cR z₀ (eT [βU] e₀) P₀
    set QM := cR z₀ (eT [βU] e₀) Q₀
    have hPM : PM = algebraMap ℂ (Mer z₀) (Complex.cos hC) := rfl
    have hQM : QM = algebraMap ℂ (Mer z₀) (Complex.sin hC) := rfl
    have hPQM : PM ^ 2 + QM ^ 2 = 1 := by
      rw [hPM, hQM, ← map_pow, ← map_pow, ← map_add, Complex.cos_sq_add_sin_sq, map_one]
    obtain ⟨hmS₀, hSM⟩ := sinG_coe (e := e₀) hg₀ (j := 0) (by simp)
    obtain ⟨hmC₀, hCM⟩ := cosG_coe (e := e₀) hg₀ (j := 0) (by simp)
    change SM = _ at hSM
    change CM = _ at hCM
    have hrot_mk : ∀ (k : ℕ) (n : ℤ), ∃ hmc hms,
        US.rot SM CM PM QM k n =
          (mk (fun z ↦ Complex.cos ((k : ℂ) * fv ov₀ βU z + (n : ℂ) * hC)) hmc,
           mk (fun z ↦ Complex.sin ((k : ℂ) * fv ov₀ βU z + (n : ℂ) * hC)) hms) := by
      -- Prove each coordinate by lifting `csK` and `csZ` on `mk`
      intro k n
      have hcsK : ∀ m : ℕ, ∃ hc hs, UT.csK SM CM m =
          (mk (fun z ↦ Complex.cos ((m : ℂ) * fv ov₀ βU z)) hc,
           mk (fun z ↦ Complex.sin ((m : ℂ) * fv ov₀ βU z)) hs) := by
        intro m
        induction m with
        | zero =>
          refine ⟨MeromorphicAt.const 1 z₀ |>.congr (Eventually.of_forall fun z ↦ by simp),
            MeromorphicAt.const 0 z₀ |>.congr (Eventually.of_forall fun z ↦ by simp), ?_⟩
          simp only [UT.csK, Prod.mk.injEq]
          exact ⟨by rw [mk_one, mk_eq_mk]; exact Eventually.of_forall fun z ↦ by simp,
                 by rw [mk_zero, mk_eq_mk]; exact Eventually.of_forall fun z ↦ by simp⟩
        | succ m ihm =>
          obtain ⟨hc, hs, hEq⟩ := ihm
          have h1 := congrArg Prod.fst hEq
          have h2 := congrArg Prod.snd hEq
          simp only at h1 h2
          have hcm' : MeromorphicAt (fun z ↦ Complex.cos (((m + 1 : ℕ) : ℂ) * fv ov₀ βU z)) z₀ := by
            have he : (fun z ↦ Complex.cos (((m + 1 : ℕ) : ℂ) * fv ov₀ βU z)) =
                fun z ↦ Complex.cos ((m : ℂ) * fv ov₀ βU z) * Complex.cos (fv ov₀ βU z) -
                  Complex.sin ((m : ℂ) * fv ov₀ βU z) * Complex.sin (fv ov₀ βU z) := by
              funext z; push_cast; rw [add_mul, one_mul, Complex.cos_add]
            rw [he]; exact (hc.mul hmC₀).sub (hs.mul hmS₀)
          have hsm' : MeromorphicAt (fun z ↦ Complex.sin (((m + 1 : ℕ) : ℂ) * fv ov₀ βU z)) z₀ := by
            have he : (fun z ↦ Complex.sin (((m + 1 : ℕ) : ℂ) * fv ov₀ βU z)) =
                fun z ↦ Complex.sin ((m : ℂ) * fv ov₀ βU z) * Complex.cos (fv ov₀ βU z) +
                  Complex.cos ((m : ℂ) * fv ov₀ βU z) * Complex.sin (fv ov₀ βU z) := by
              funext z; push_cast; rw [add_mul, one_mul, Complex.sin_add]
            rw [he]; exact (hs.mul hmC₀).add (hc.mul hmS₀)
          refine ⟨hcm', hsm', ?_⟩
          rw [US.csK_succ, US.mulP]
          simp only [Prod.mk.injEq]
          rw [h1, h2, hCM, hSM, mk_mul, mk_mul, mk_sub, mk_mul, mk_mul, mk_add,
            mk_eq_mk, mk_eq_mk]
          exact ⟨Eventually.of_forall fun z ↦ by
              simp only [Pi.sub_apply, Pi.mul_apply, harg0]; push_cast
              rw [add_mul, one_mul, Complex.cos_add],
            Eventually.of_forall fun z ↦ by
              simp only [Pi.add_apply, Pi.mul_apply, harg0]; push_cast
              rw [add_mul, one_mul, Complex.sin_add]⟩
      obtain ⟨hck, hsk, hkEq⟩ := hcsK k
      have hk1 := congrArg Prod.fst hkEq
      have hk2 := congrArg Prod.snd hkEq
      simp only at hk1 hk2
      have hcsZ : US.csZ PM QM n =
          (algebraMap ℂ (Mer z₀) (Complex.cos ((n : ℂ) * hC)),
           algebraMap ℂ (Mer z₀) (Complex.sin ((n : ℂ) * hC))) := by
        rw [hPM, hQM, csZ_map, csZ_cos_sin]
      have hz1 := congrArg Prod.fst hcsZ
      have hz2 := congrArg Prod.snd hcsZ
      simp only at hz1 hz2
      have hmc : MeromorphicAt (fun z ↦ Complex.cos ((k : ℂ) * fv ov₀ βU z + (n : ℂ) * hC)) z₀ := by
        have he : (fun z ↦ Complex.cos ((k : ℂ) * fv ov₀ βU z + (n : ℂ) * hC)) =
            fun z ↦ Complex.cos ((k : ℂ) * fv ov₀ βU z) * Complex.cos ((n : ℂ) * hC) -
              Complex.sin ((k : ℂ) * fv ov₀ βU z) * Complex.sin ((n : ℂ) * hC) := by
          funext z; rw [Complex.cos_add]
        rw [he]
        exact (hck.mul (MeromorphicAt.const _ z₀)).sub (hsk.mul (MeromorphicAt.const _ z₀))
      have hms : MeromorphicAt (fun z ↦ Complex.sin ((k : ℂ) * fv ov₀ βU z + (n : ℂ) * hC)) z₀ := by
        have he : (fun z ↦ Complex.sin ((k : ℂ) * fv ov₀ βU z + (n : ℂ) * hC)) =
            fun z ↦ Complex.cos ((k : ℂ) * fv ov₀ βU z) * Complex.sin ((n : ℂ) * hC) +
              Complex.sin ((k : ℂ) * fv ov₀ βU z) * Complex.cos ((n : ℂ) * hC) := by
          funext z; rw [Complex.sin_add]; ring
        rw [he]
        exact (hck.mul (MeromorphicAt.const _ z₀)).add (hsk.mul (MeromorphicAt.const _ z₀))
      refine ⟨hmc, hms, ?_⟩
      simp only [US.rot, US.mulP, Prod.mk.injEq]
      rw [hk1, hk2, hz1, hz2, Mer.algebraMap_eq, Mer.algebraMap_eq,
        mk_mul, mk_mul, mk_sub, mk_mul, mk_mul, mk_add, mk_eq_mk, mk_eq_mk]
      exact ⟨Eventually.of_forall fun z ↦ by
          simp only [Pi.sub_apply, Pi.mul_apply]; rw [Complex.cos_add],
        Eventually.of_forall fun z ↦ by
          simp only [Pi.add_apply, Pi.mul_apply]; rw [Complex.sin_add]⟩
    have hSC' : ∀ j (k n : ℤ), ks[j]? = some (k, n) →
        (0 < k → (cR z₀ (eT bs e) (cosG z₀ bs e j), cR z₀ (eT bs e) (sinG z₀ bs e j)) =
          US.rot SM CM PM QM k.toNat n) ∧
        (¬ 0 < k → (cR z₀ (eT bs e) (cosG z₀ bs e j), -cR z₀ (eT bs e) (sinG z₀ bs e j)) =
          US.rot SM CM PM QM (-k).toNat (-n)) := by
      intro j k n hkn
      have hj_lt : j < bs.length := by
        rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hkn).1
      obtain ⟨hmSj, hSj⟩ := sinG_coe (e := e) hg hj_lt
      obtain ⟨hmCj, hCj⟩ := cosG_coe (e := e) hg hj_lt
      have hk0 : k ≠ 0 := hknz (k, n) (List.mem_of_getElem? hkn)
      constructor
      · intro hkpos
        obtain ⟨_, _, hrot⟩ := hrot_mk k.toNat n
        rw [hrot, hCj, hSj, Prod.mk.injEq, mk_eq_mk, mk_eq_mk]
        have hk_cast : ((k.toNat : ℕ) : ℂ) = (k : ℂ) := by
          exact_mod_cast Int.toNat_of_nonneg hkpos.le
        exact ⟨Eventually.of_forall fun z ↦ by dsimp only; rw [harg j k n hkn z, hk_cast],
               Eventually.of_forall fun z ↦ by dsimp only; rw [harg j k n hkn z, hk_cast]⟩
      · intro hkneg
        have hknonpos : 0 ≤ -k := by omega
        have hk_cast : (((-k).toNat : ℕ) : ℂ) = -(k : ℂ) := by
          exact_mod_cast Int.toNat_of_nonneg hknonpos
        obtain ⟨_, _, hrot⟩ := hrot_mk (-k).toNat (-n)
        rw [hrot, hCj, hSj, mk_neg, Prod.mk.injEq, mk_eq_mk, mk_eq_mk]
        exact ⟨Eventually.of_forall fun z ↦ by
            dsimp only
            rw [harg j k n hkn z, hk_cast]
            rw [show -(k : ℂ) * fv ov₀ βU z + ((-n : ℤ) : ℂ) * hC =
              -((k : ℂ) * fv ov₀ βU z + (n : ℂ) * hC) by push_cast; ring, Complex.cos_neg],
          Eventually.of_forall fun z ↦ by
            simp only [Pi.neg_apply]
            rw [harg j k n hkn z, hk_cast]
            rw [show -(k : ℂ) * fv ov₀ βU z + ((-n : ℤ) : ℂ) * hC =
              -((k : ℂ) * fv ov₀ βU z + (n : ℂ) * hC) by push_cast; ring, Complex.sin_neg]⟩
    have husv := usOfN_val ks (xM z₀)
      (fun s ↦ cR z₀ (eT bs e) (ρR z₀ ov₀ (eT bs e) s)) SM CM PM QM hPQM
      (fun j ↦ cR z₀ (eT bs e) (sinG z₀ bs e j))
      (fun j ↦ cR z₀ (eT bs e) (cosG z₀ bs e j)) hSC' e u hus
    change UTN.val (xM z₀) _ _ _ e = US.val (xM z₀) _ SM CM PM QM u
    rw [husv]
    refine us_val_congr (xM z₀) SM CM PM QM u fun s hs ↦ ?_
    have hs1 : s ∈ (eT bs e).nodes := by
      rw [hcore_eq] at hs
      exact shadow_sub _ (List.mem_append_right _ hs)
    have hs0 : s ∈ (eT [βU] e₀).nodes := shadow_sub _ (List.mem_append_right _ hs)
    change ((ρR z₀ ov₀ (eT bs e) s : F₁) : Mer z₀) = ((ρR z₀ ov₀ (eT [βU] e₀) s : F₀) : Mer z₀)
    rw [ρR_coe hs1, ρR_coe hs0]
  -- 3. Transfer of `HasElementaryIntegral` between `F₁` and `F₀` via `hei_DS_of_expPolySteps`
  set S₁ := T z₀ ov₀ (eT bs e)
  set S₀_set := T z₀ ov₀ (eT [βU] e₀)
  set pβ : ℂ[X] := C Complex.I * (CPoly.toPoly β).map (algebraMap ℚ ℂ)
  have hpβ_eval : ∀ z : ℂ, pβ.eval z = Complex.I * fv ov₀ βU z := by
    intro z
    rw [show fv ov₀ βU z = P z β from fv_ueOfPoly z β, P, Polynomial.aeval_def,
      ← Polynomial.eval_map]
    simp only [pβ, Polynomial.eval_mul, Polynomial.eval_C]
  have hτ₀_eq : ρM z₀ ov₀ (UT.tau βU) = expPolyM z₀ pβ := by
    rw [ρM_eq (mer _ (good_tau_ueOfPoly z₀ β)), expPolyM, mk_eq_mk]
    exact Eventually.of_forall fun z ↦ by simp [UT.tau, fv, fv_kap, hpβ_eval, βU]
  have hx₁ : xM z₀ ∈ DS S₁ := subset_DS S₁ (Set.mem_insert _ _)
  have h₁₀ : ∀ t ∈ S₁, t ∈ DS S₀_set := by
    rintro t (rfl | ⟨s, hs, rfl⟩)
    · exact subset_DS S₀_set (Set.mem_insert _ _)
    · rcases List.mem_append.mp hs with hs | hs
      · rcases List.mem_append.mp hs with hs | hs
        · -- `s ∈ (UTN.sumL bs).nodes`: constant (`xFree`)
          have hxf := hbs_xfree s hs
          have hgs := good_of_node _ hg s (shadow_sub _ (List.mem_append_left _ hs))
          rw [ρM_eq (mer _ hgs)]
          have hconst : mk (fv ov₀ s) (mer _ hgs) = algebraMap ℂ (Mer z₀) (fv ov₀ s z₀) := by
            rw [Mer.algebraMap_eq, mk_eq_mk]
            exact Eventually.of_forall fun z ↦ fv_xFree ov₀ s hxf z z₀
          rw [hconst]
          exact (DS S₀_set).algebraMap_mem _
        · -- `s ∈ e.core.nodes = u.core.nodes`
          rw [← hcore_eq] at hs
          have hs0 : s ∈ (eT [βU] e₀).nodes := shadow_sub _ (List.mem_append_right _ hs)
          exact subset_DS S₀_set (Set.mem_insert_of_mem _ ⟨s, hs0, rfl⟩)
      · -- `s ∈ (UTN.sumL (bs.map UT.tau)).nodes`
        obtain ⟨t', ht', hst⟩ := UTN.sumL_nodes _ s hs
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht'
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        rw [← arg_eq hj] at hst
        simp only [UT.tau, UT.kap, UE.nodes, List.nil_append, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hst
        rcases hst with (rfl | hst) | rfl
        · -- `UT.kap`
          have hkap : ρM z₀ ov₀ UT.kap = algebraMap ℂ (Mer z₀) Complex.I := by
            rw [ρM_eq (mer _ (good_of_node _ hg _ (kap_mem hj))), Mer.algebraMap_eq, mk_eq_mk]
            exact Eventually.of_forall fv_kap
          rw [show UE.root 2 (.cst (-1)) = UT.kap from rfl, hkap]
          exact (DS S₀_set).algebraMap_mem _
        · -- `s ∈ (UTN.arg bs j).nodes`
          have hsm : s ∈ (UTN.sumL bs).nodes := sumL_mem_nodes _ _ (arg_mem hj) _ hst
          have hxf := hbs_xfree s hsm
          have hgs := good_of_node _ hg s (shadow_sub _ (List.mem_append_left _ hsm))
          rw [ρM_eq (mer _ hgs)]
          have hconst : mk (fv ov₀ s) (mer _ hgs) = algebraMap ℂ (Mer z₀) (fv ov₀ s z₀) := by
            rw [Mer.algebraMap_eq, mk_eq_mk]
            exact Eventually.of_forall fun z ↦ fv_xFree ov₀ s hxf z z₀
          rw [hconst]
          exact (DS S₀_set).algebraMap_mem _
        · -- `s = UT.tau (UTN.arg bs j)`
          have hj_ks : j < ks.length := by rwa [hlen]
          set k : ℤ := (ks[j]'hj_ks).1
          set n : ℤ := (ks[j]'hj_ks).2
          have hkn : ks[j]? = some (k, n) := by simp [hj_ks, k, n]
          have hgs := good_of_node _ hg _ (tau_mem hj)
          have hτj : ρM z₀ ov₀ (UT.tau (UTN.arg bs j)) =
              algebraMap ℂ (Mer z₀) (Complex.exp (Complex.I * ((n : ℂ) * hC))) *
                (ρM z₀ ov₀ (UT.tau βU)) ^ k := by
            rw [ρM_eq (mer _ hgs), ρM_eq (mer _ (good_tau_ueOfPoly z₀ β)),
              Mer.algebraMap_eq, mk_zpow_eq, mk_mul, mk_eq_mk]
            refine Eventually.of_forall fun z ↦ ?_
            simp only [Pi.mul_apply, Pi.pow_apply, UT.tau, fv, Option.getD_none, fv_kap]
            rw [harg j k n hkn z, show fv ov₀ (ueOfPoly β) z = fv ov₀ βU z from rfl,
              ← Complex.exp_int_mul, ← Complex.exp_add]
            congr 1; ring
          change ρM z₀ ov₀ (UT.tau (UTN.arg bs j)) ∈ DS S₀_set
          rw [hτj]
          refine (DS S₀_set).mul_mem ((DS S₀_set).algebraMap_mem _) (zpow_mem ?_ k)
          have hτ0_mem : UT.tau βU ∈ (eT [βU] e₀).nodes := by
            simpa [harg0] using tau_mem (bs := [βU]) (e := e₀) (j := 0) (by simp)
          exact subset_DS S₀_set (Set.mem_insert_of_mem _ ⟨_, hτ0_mem, rfl⟩)
  have hps : ∀ p ∈ [pβ], expPolyM z₀ p ∈ DS S₀_set := by
    intro p hp
    rw [List.mem_singleton.mp hp, ← hτ₀_eq]
    have hτ0_mem : UT.tau βU ∈ (eT [βU] e₀).nodes := by
      simpa [harg0] using tau_mem (bs := [βU]) (e := e₀) (j := 0) (by simp)
    exact subset_DS S₀_set (Set.mem_insert_of_mem _ ⟨_, hτ0_mem, rfl⟩)
  have h₀₁ : ∀ t ∈ S₀_set, t ∈ IntermediateField.adjoin ℂ
      ((DS S₁ : Set (Mer z₀)) ∪ {w | ∃ p ∈ [pβ], w = expPolyM z₀ p}) := by
    set U : Set (Mer z₀) := (DS S₁ : Set (Mer z₀)) ∪ {w | ∃ p ∈ [pβ], w = expPolyM z₀ p}
    rintro t (rfl | ⟨s, hs, rfl⟩)
    · exact IntermediateField.subset_adjoin ℂ U (Or.inl hx₁)
    · simp only [eT, e₀, βU, UTN.shadow, UTN.core, UTN.sumL, List.map, UE.nodes,
        nodes_ueOfPoly, List.nil_append, List.append_nil] at hs
      rcases List.mem_append.mp hs with hs | hs
      · rw [hcore_eq] at hs
        have hs1 : s ∈ (eT bs e).nodes := shadow_sub _ (List.mem_append_right _ hs)
        exact IntermediateField.subset_adjoin ℂ U
          (Or.inl (subset_DS S₁ (Set.mem_insert_of_mem _ ⟨s, hs1, rfl⟩)))
      · simp only [UT.tau, UT.kap, UE.nodes, nodes_ueOfPoly, List.nil_append,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · have hgkap : Good z₀ ov₀ UT.kap := ⟨trivial, two_ne_zero, Or.inr ⟨-1, rfl⟩⟩
          have hkap : ρM z₀ ov₀ UT.kap = algebraMap ℂ (Mer z₀) Complex.I := by
            rw [ρM_eq (mer UT.kap hgkap), Mer.algebraMap_eq, mk_eq_mk]
            exact Eventually.of_forall fv_kap
          rw [show UE.root 2 (.cst (-1)) = UT.kap from rfl, hkap]
          exact IntermediateField.subset_adjoin ℂ U (Or.inl ((DS S₁).algebraMap_mem _))
        · change ρM z₀ ov₀ (UT.tau βU) ∈ IntermediateField.adjoin ℂ U
          rw [hτ₀_eq]
          exact IntermediateField.subset_adjoin ℂ U (Or.inr ⟨pβ, List.mem_singleton_self _, rfl⟩)
  have hhei := hei_DS_of_expPolySteps [pβ] hx₁ h₁₀ hps h₀₁ f₁ f₀ hf_eq
  exact hspec₀.trans hhei.symm

/-! ### Rational offsets: `tDecideSN_real` -/

private lemma P_zero_drop1 (z : ℂ) :
    ∀ p : CPoly ℚ, P z p = P z (trim (0 :: p.drop 1)) + (p.getD 0 0 : ℂ)
  | [] => by rw [P_trim']; simp [P]
  | c :: r => by
    rw [P_trim']
    simp [P, CPoly.toPoly_cons, add_comm]

private lemma polyRatioS_spec (z : ℂ) {b p : CPoly ℚ} {k : ℚ}
    (h : polyRatioS b p = some k) : P z p = (k : ℂ) * P z b := by
  dsimp only [polyRatioS] at h
  split_ifs at h with hz
  obtain rfl := Option.some.inj h
  have h0 : P z (CPoly.sub p (CPoly.smul (CPoly.lead (trim p) / CPoly.lead (trim b)) b)) = 0 := by
    rw [← P_trim', hz]; simp [P]
  rw [P_sub, P_smul] at h0
  linear_combination h0

private lemma foldl_lcm_dvd :
    ∀ (l : List ℚ) (acc : ℕ), acc ≠ 0 →
      List.foldl (fun m (r : ℚ) ↦ Nat.lcm m r.den) acc l ≠ 0 ∧
      (acc ∣ List.foldl (fun m (r : ℚ) ↦ Nat.lcm m r.den) acc l) ∧
      ∀ r ∈ l, r.den ∣ List.foldl (fun m (r : ℚ) ↦ Nat.lcm m r.den) acc l
  | [], acc, h0 => ⟨h0, dvd_rfl, fun _ h ↦ by cases h⟩
  | r :: l, acc, h0 => by
    have hacc' : Nat.lcm acc r.den ≠ 0 := Nat.lcm_ne_zero h0 r.den_nz
    obtain ⟨hnz, hd_acc, hd_l⟩ := foldl_lcm_dvd l (Nat.lcm acc r.den) hacc'
    refine ⟨hnz, (Nat.dvd_lcm_left _ _).trans hd_acc, ?_⟩
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact (Nat.dvd_lcm_right _ _).trans hd_acc
    · exact hd_l r' hr'

private lemma rat_mul_nat_num {r : ℚ} {d : ℕ} (hd : r.den ∣ d) :
    (((r * (d : ℚ)).num : ℤ) : ℚ) = r * (d : ℚ) := by
  obtain ⟨q, hq⟩ := hd
  have hr : r * (d : ℚ) = ((r.num * (q : ℤ) : ℤ) : ℚ) := by
    rw [hq, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
    push_cast; ring
  rw [hr, Rat.num_intCast]

private lemma rat_num_of_den_one {r : ℚ} (h : r.den = 1) : ((r.num : ℤ) : ℚ) = r := by
  have := Rat.mul_den_eq_num r
  rw [h, Nat.cast_one, mul_one] at this
  exact this.symm

private lemma mapM_length_get {α β : Type*} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∃ (hl : ys.length = xs.length), ∀ (j : ℕ) (hj : j < xs.length),
        f xs[j] = some (ys[j]'(by omega))
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst ys
    exact ⟨rfl, fun _ hj ↦ by simp at hj⟩
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys', hys', h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hl, hg⟩ := mapM_length_get hys'
    refine ⟨by simp [hl], fun j hj ↦ ?_⟩
    cases j with
    | zero => simpa using hy
    | succ j => exact hg j (Nat.lt_of_succ_lt_succ hj)

private lemma bind_if_none {α : Type*} {cond : Prop} [Decidable cond] {k : PUnit → Option α}
    {v : α} (h : (if cond then ((none : Option PUnit) >>= k) else k PUnit.unit) = some v) :
    ¬ cond ∧ k PUnit.unit = some v := by
  split_ifs at h with hc
  · simp at h
  · exact ⟨hc, h⟩

lemma shiftRead_spec {bs : List UE} {β : CPoly ℚ} {η : ℚ} {ks : List (ℤ × ℤ)}
    (h : shiftRead bs = some (β, η, ks)) :
    η ≠ 0 ∧ ks.length = bs.length ∧ (∀ p ∈ ks, p.1 ≠ 0) ∧
    (∀ s ∈ (UTN.sumL bs).nodes, xFree s = true) ∧
    ∀ j (k n : ℤ), ks[j]? = some (k, n) →
      ∀ z : ℂ, fv ov₀ (UTN.arg bs j) z = (k : ℂ) * fv ov₀ (ueOfPoly β) z + (n : ℂ) * (η : ℂ) := by
  unfold shiftRead at h
  obtain ⟨ps0, hps0, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  set ps := ps0.map trim
  set cs := ps.map fun p ↦ p.getD 0 0
  set qs := ps.map fun p ↦ trim (0 :: p.drop 1)
  obtain ⟨hq_len, h⟩ := bind_if_none h
  set η₀ := qgcdList cs
  obtain ⟨hη0, h⟩ := bind_if_none h
  obtain ⟨b0, hb0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
  set d : ℕ := rs.foldl (fun m r ↦ Nat.lcm m r.den) 1
  set ksL : List ℤ := rs.map fun r ↦ (r * (d : ℚ)).num
  set nsL : List ℚ := cs.map fun c ↦ c / η₀
  obtain ⟨hns_den, h⟩ := bind_if_none h
  obtain ⟨hks_zero, h⟩ := bind_if_none h
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hβ, hη_eq, hks⟩ := h
  subst η
  obtain ⟨hl_ps0, hg_ps0⟩ := mapM_length_get hps0
  obtain ⟨hl_rs, hg_rs⟩ := mapM_length_get hrs
  have hl_ks : ks.length = bs.length := by
    rw [← hks]; simp [ksL, nsL, cs, ps, qs, hl_rs, hl_ps0]
  have hd_spec := foldl_lcm_dvd rs 1 one_ne_zero
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_spec.1
  refine ⟨hη0, hl_ks, ?_, ?_, ?_⟩
  · intro p hp
    rw [← hks] at hp
    have hp1 : p.1 ∈ ksL := (List.of_mem_zip hp).1
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at hks_zero
    exact hks_zero p.1 hp1
  · intro s hs
    obtain ⟨b, hb, hsb⟩ := UTN.sumL_nodes bs s hs
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hbn : bs[j].nodes = [] := polyOf_nodes _ _ (hg_ps0 j hj)
    rw [hbn] at hsb; cases hsb
  · intro j k n hkn z
    have hj_ks : j < ks.length := (List.getElem?_eq_some_iff.mp hkn).1
    have hj : j < bs.length := by rwa [← hl_ks]
    have hkn' : ks[j] = (k, n) := by
      rw [List.getElem?_eq_getElem hj_ks] at hkn; exact Option.some.inj hkn
    have hkj : k = (rs[j]'(by simp [hl_rs, qs, ps, hl_ps0, hj]) * (d : ℚ)).num := by
      have := congrArg Prod.fst hkn'
      simpa [← hks, ksL] using this.symm
    have hnj : n = (cs[j]'(by simp [cs, ps, hl_ps0, hj]) / η₀).num := by
      have := congrArg Prod.snd hkn'
      simpa [← hks, nsL] using this.symm
    have hfv_b : fv ov₀ (UTN.arg bs j) z = P z (ps0[j]'(by omega)) := by
      rw [arg_eq hj, fv_eq_val]
      exact UE.polyOf_val z _ _ _ (hg_ps0 j hj)
    rw [hfv_b, ← P_trim', P_zero_drop1]
    have hqj_len : j < qs.length := by simp [qs, ps, hl_ps0, hj]
    have hrj := polyRatioS_spec z (hg_rs j hqj_len)
    have hrj_mem : rs[j]'(by omega) ∈ rs := List.getElem_mem _
    have hk_rat : (k : ℚ) = rs[j]'(by omega) * (d : ℚ) := by
      rw [hkj]; exact rat_mul_nat_num (hd_spec.2.2 _ hrj_mem)
    have hns_mem : (cs[j]'(by simp [cs, ps, hl_ps0, hj]) / η₀) ∈ nsL :=
      List.mem_map_of_mem (List.getElem_mem _)
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at hns_den
    have hden1 : (cs[j]'(by simp [cs, ps, hl_ps0, hj]) / η₀).den = 1 :=
      Decidable.of_not_not (hns_den _ hns_mem)
    have hn_rat : (n : ℚ) * η₀ = cs[j]'(by simp [cs, ps, hl_ps0, hj]) := by
      rw [hnj, rat_num_of_den_one hden1, div_mul_cancel₀ _ hη0]
    rw [fv_ueOfPoly, ← hβ, P_smul]
    have h1 : (k : ℂ) * (((1 : ℚ) / (d : ℚ) : ℚ) * P z b0) = P z (qs[j]'hqj_len) := by
      rw [hrj]
      have hkC : (k : ℂ) = (rs[j]'(by omega) : ℂ) * (d : ℂ) := by exact_mod_cast hk_rat
      rw [hkC]; push_cast; field_simp
    have h2 : (n : ℂ) * (η₀ : ℂ) = ((ps0[j]'(by omega)).trim.getD 0 0 : ℂ) := by
      simp only [cs, ps, List.getElem_map] at hn_rat
      exact_mod_cast hn_rat
    simpa [qs, ps, cs] using congrArg₂ (· + ·) h1.symm h2.symm

/-- **`tDecideSN` decides the functions in the germ field, `cos η` transcendental discharged**
(Hermite–Lindemann, from Schanuel's theorem). -/
theorem tDecideSN_real (z₀ : ℂ) (bs : List UE) (e : UTN) (β : CPoly ℚ) (η : ℚ) (u : US)
    (ans : Bool) (hd : tDecideSN bs e = some (β, η, u, ans))
    (hg : Good z₀ ov₀ (eT bs e)) :
    ans = true ↔ HasElementaryIntegral (UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (sinG z₀ bs e) (cosG z₀ bs e) e) := by
  unfold tDecideSN at hd
  obtain ⟨⟨β', η', ks⟩, hsr, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨u', hus, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨a, htd, hd⟩ := Option.bind_eq_some_iff.mp hd
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨h1, h2, h3, h4⟩ := hd
  subst β' η' u' a
  obtain ⟨hη0, hlen, hknz, hxfree, harg⟩ := shiftRead_spec hsr
  have hPt : Transcendental ℚ (Complex.cos (η : ℂ)) :=
    (Uni.mu_transc_of_algebraic (RingHom.id ℂ)
      (isAlgebraic_algebraMap (η : ℚ)) (by simpa using hη0)).2.2
  exact tDecideShift_real z₀ bs e β η ks u ans (η : ℂ) hPt hus htd hlen hknz harg hxfree hg

/-! ### Algebraic offsets `a + b √m`: `tDecideSA_real` -/

/-- A polynomial over `ℚ(√m)` read from a `UE` expression (the mirror of `PE.qdPoly`). -/
def qdPolyU (m : ℚ) : UE → Option (CPoly ℚ × CPoly ℚ)
  | .x => some ([0, 1], [])
  | .cst c => some ([c], [])
  | .add a b => do
    let (p₁, q₁) ← qdPolyU m a
    let (p₂, q₂) ← qdPolyU m b
    pure (CPoly.add p₁ p₂, CPoly.add q₁ q₂)
  | .mul a b => do
    let (p₁, q₁) ← qdPolyU m a
    let (p₂, q₂) ← qdPolyU m b
    pure (CPoly.add (CPoly.mul p₁ p₂) (CPoly.smul m (CPoly.mul q₁ q₂)),
      CPoly.add (CPoly.mul p₁ q₂) (CPoly.mul q₁ p₂))
  | .neg a => do
    let (p₁, q₁) ← qdPolyU m a
    pure (CPoly.neg p₁, CPoly.neg q₁)
  | .inv a => do
    let (p₁, q₁) ← qdPolyU m a
    let p₁ := CPoly.trim p₁
    let q₁ := CPoly.trim q₁
    if p₁.length > 1 || q₁.length > 1 then none
    else
      let c := p₁.getD 0 0
      let d := q₁.getD 0 0
      let n := c * c - m * d * d
      if n = 0 then none
      else pure ([c / n], [-d / n])
  | .root 2 (.cst c) => if c = m then some ([], [1]) else none
  | _ => none

/-- `q(x) + a + b √m` read from a `UE` argument (the mirror of `PE.qdArg`). -/
def qdArgU (m : ℚ) (e : UE) : Option (CPoly ℚ × ℚ × ℚ) := do
  let (p, q) ← qdPolyU m e
  let p := CPoly.trim p
  let q := CPoly.trim q
  if q.length > 1 then none
  else pure (CPoly.trim (0 :: p.drop 1), p.getD 0 0, q.getD 0 0)

private lemma P_len_le_one (z : ℂ) {p : CPoly ℚ} (h : p.length ≤ 1) :
    P z p = (p.getD 0 0 : ℂ) := by
  cases p with
  | nil => simp [P]
  | cons c r =>
    cases r with
    | nil => simp [P, CPoly.toPoly_cons]
    | cons _ _ => simp at h

lemma qdPolyU_spec {m : ℚ} (hm : 0 ≤ m) :
    ∀ (e : UE) (p q : CPoly ℚ), qdPolyU m e = some (p, q) →
      (∀ s ∈ e.nodes, xFree s = true) ∧
      ∀ z : ℂ, fv ov₀ e z = P z p + P z q * (Real.sqrt m : ℂ)
  | .x, p, q, h => by
    simp only [qdPolyU, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hp, hq⟩ := h; subst p q
    exact ⟨fun _ hs ↦ by simp [UE.nodes] at hs, fun z ↦ by simp [fv, P]⟩
  | .cst c, p, q, h => by
    simp only [qdPolyU, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hp, hq⟩ := h; subst p q
    exact ⟨fun _ hs ↦ by simp [UE.nodes] at hs, fun z ↦ by simp [fv, P]⟩
  | .add a b, p, q, h => by
    dsimp only [qdPolyU] at h
    obtain ⟨⟨p₁, q₁⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨p₂, q₂⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hp, hq⟩ := h; subst p q
    obtain ⟨n₁, f₁⟩ := qdPolyU_spec hm a p₁ q₁ h₁
    obtain ⟨n₂, f₂⟩ := qdPolyU_spec hm b p₂ q₂ h₂
    refine ⟨fun s hs ↦ ?_, fun z ↦ ?_⟩
    · rcases List.mem_append.mp hs with hs | hs
      · exact n₁ s hs
      · exact n₂ s hs
    · simp only [fv, Pi.add_apply, f₁, f₂, P_add]; ring
  | .mul a b, p, q, h => by
    dsimp only [qdPolyU] at h
    obtain ⟨⟨p₁, q₁⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨p₂, q₂⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hp, hq⟩ := h; subst p q
    obtain ⟨n₁, f₁⟩ := qdPolyU_spec hm a p₁ q₁ h₁
    obtain ⟨n₂, f₂⟩ := qdPolyU_spec hm b p₂ q₂ h₂
    refine ⟨fun s hs ↦ ?_, fun z ↦ ?_⟩
    · rcases List.mem_append.mp hs with hs | hs
      · exact n₁ s hs
      · exact n₂ s hs
    · simp only [fv, Pi.mul_apply, f₁, f₂, P_add, P_mul, P_smul]
      have hsq : (Real.sqrt m : ℂ) * (Real.sqrt m : ℂ) = (m : ℂ) := by
        have := Real.mul_self_sqrt (by exact_mod_cast hm : (0 : ℝ) ≤ m)
        exact_mod_cast this
      linear_combination P z q₁ * P z q₂ * hsq
  | .neg a, p, q, h => by
    dsimp only [qdPolyU] at h
    obtain ⟨⟨p₁, q₁⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hp, hq⟩ := h; subst p q
    obtain ⟨n₁, f₁⟩ := qdPolyU_spec hm a p₁ q₁ h₁
    exact ⟨n₁, fun z ↦ by simp only [fv, Pi.neg_apply, f₁, P_neg]; ring⟩
  | .inv a, p, q, h => by
    dsimp only [qdPolyU] at h
    obtain ⟨⟨p₁, q₁⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split_ifs at h with hlen hn0
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hp, hq⟩ := h; subst p q
    obtain ⟨n₁, f₁⟩ := qdPolyU_spec hm a p₁ q₁ h₁
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hlen
    set c := (CPoly.trim p₁).getD 0 0
    set d := (CPoly.trim q₁).getD 0 0
    set n := c * c - m * d * d
    refine ⟨n₁, fun z ↦ ?_⟩
    have hpv : P z p₁ = (c : ℂ) := by rw [← P_trim']; exact P_len_le_one z hlen.1
    have hqv : P z q₁ = (d : ℂ) := by rw [← P_trim']; exact P_len_le_one z hlen.2
    simp only [fv, Pi.inv_apply, f₁, hpv, hqv, P_cst]
    have hsq : (Real.sqrt m : ℂ) * (Real.sqrt m : ℂ) = (m : ℂ) := by
      have := Real.mul_self_sqrt (by exact_mod_cast hm : (0 : ℝ) ≤ m)
      exact_mod_cast this
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hprod : ((c : ℂ) + (d : ℂ) * (Real.sqrt m : ℂ)) *
        ((c : ℂ) - (d : ℂ) * (Real.sqrt m : ℂ)) = (n : ℂ) := by
      have : (n : ℂ) = (c : ℂ) * c - (m : ℂ) * d * d := by simp [n]
      rw [this]
      linear_combination -(d : ℂ) ^ 2 * hsq
    have hden_ne : (c : ℂ) + (d : ℂ) * (Real.sqrt m : ℂ) ≠ 0 :=
      fun h0 ↦ hnC (by rw [← hprod, h0, zero_mul])
    push_cast
    field_simp
    linear_combination -hprod
  | .root 2 (.cst c), p, q, h => by
    simp only [qdPolyU] at h
    split_ifs at h with hcm
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hp, hq⟩ := h; subst p q c
    refine ⟨fun s hs ↦ ?_, fun z ↦ ?_⟩
    · simp only [UE.nodes, List.nil_append, List.mem_singleton] at hs
      rw [hs]; rfl
    · have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hpow : ((m : ℚ) : ℂ) ^ (2 : ℂ)⁻¹ = (Real.sqrt m : ℂ) := by
        rw [show ((m : ℚ) : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl,
          show ((2 : ℂ)⁻¹) = (((2⁻¹ : ℝ) : ℂ)) by push_cast; norm_num,
          ← Complex.ofReal_cpow hmR, Real.sqrt_eq_rpow]
        norm_num
      simp [fv, P, hpow]
  | .root 0 _, _, _, h => by simp [qdPolyU] at h
  | .root 1 _, _, _, h => by simp [qdPolyU] at h
  | .root (_ + 3) _, _, _, h => by simp [qdPolyU] at h
  | .root 2 .x, _, _, h => by simp [qdPolyU] at h
  | .root 2 (.add _ _), _, _, h => by simp [qdPolyU] at h
  | .root 2 (.mul _ _), _, _, h => by simp [qdPolyU] at h
  | .root 2 (.neg _), _, _, h => by simp [qdPolyU] at h
  | .root 2 (.inv _), _, _, h => by simp [qdPolyU] at h
  | .root 2 (.root _ _), _, _, h => by simp [qdPolyU] at h
  | .root 2 (.exp _), _, _, h => by simp [qdPolyU] at h
  | .root 2 (.log _), _, _, h => by simp [qdPolyU] at h
  | .root 2 (.atan _), _, _, h => by simp [qdPolyU] at h
  | .exp _, _, _, h => by simp [qdPolyU] at h
  | .log _, _, _, h => by simp [qdPolyU] at h
  | .atan _, _, _, h => by simp [qdPolyU] at h

private lemma pairRatio_spec {g c : ℚ × ℚ} {r : ℚ} (h : pairRatio g c = some r) :
    c.1 = r * g.1 ∧ c.2 = r * g.2 := by
  unfold pairRatio at h
  set r₀ : ℚ := if g.1 ≠ 0 then c.1 / g.1 else c.2 / g.2
  change (if c.1 = r₀ * g.1 ∧ c.2 = r₀ * g.2 then some r₀ else none) = some r at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  exact hc

lemma shiftReadA_spec {m : ℚ} (hm : 0 ≤ m) {bs : List UE}
    {args : List (CPoly ℚ × ℚ × ℚ)} (hbs : bs.mapM (qdArgU m) = some args)
    {β : CPoly ℚ} {h : ℚ × ℚ} {ks : List (ℤ × ℤ)}
    (hsr : shiftReadA args = some (β, h, ks)) :
    (h.1 ≠ 0 ∨ h.2 ≠ 0) ∧ ks.length = bs.length ∧ (∀ p ∈ ks, p.1 ≠ 0) ∧
    (∀ s ∈ (UTN.sumL bs).nodes, xFree s = true) ∧
    ∀ j (k n : ℤ), ks[j]? = some (k, n) →
      ∀ z : ℂ, fv ov₀ (UTN.arg bs j) z =
        (k : ℂ) * fv ov₀ (ueOfPoly β) z +
          (n : ℂ) * ((h.1 : ℂ) + (h.2 : ℂ) * (Real.sqrt m : ℂ)) := by
  obtain ⟨hl_args, hg_args⟩ := mapM_length_get hbs
  unfold shiftReadA at hsr
  dsimp only at hsr
  set qs := args.map fun a ↦ trim a.1
  obtain ⟨hqs_bad, hsr⟩ := bind_if_none hsr
  obtain ⟨g0, hg0, hsr⟩ := Option.bind_eq_some_iff.mp hsr
  obtain ⟨rs, hrs, hsr⟩ := Option.bind_eq_some_iff.mp hsr
  set η := qgcdList rs
  obtain ⟨hη0, hsr⟩ := bind_if_none hsr
  obtain ⟨b0, hb0, hsr⟩ := Option.bind_eq_some_iff.mp hsr
  obtain ⟨rk, hrk, hsr⟩ := Option.bind_eq_some_iff.mp hsr
  set d : ℕ := rk.foldl (fun m r ↦ Nat.lcm m r.den) 1
  set ksL : List ℤ := rk.map fun r ↦ (r * (d : ℚ)).num
  set nsL : List ℚ := rs.map fun c ↦ c / η
  obtain ⟨hns_den, hsr⟩ := bind_if_none hsr
  obtain ⟨hks_zero, hsr⟩ := bind_if_none hsr
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at hsr
  obtain ⟨hβ, hh, hks⟩ := hsr
  have hg0_ne : g0 ≠ (0, 0) := by
    have := List.find?_some hg0
    simpa using this
  have hh_ne : h.1 ≠ 0 ∨ h.2 ≠ 0 := by
    rw [← hh]
    by_cases h1 : g0.1 = 0
    · right
      have h2 : g0.2 ≠ 0 := fun h2 ↦ hg0_ne (Prod.ext h1 h2)
      exact mul_ne_zero hη0 h2
    · left; exact mul_ne_zero hη0 h1
  obtain ⟨hl_rs, hg_rs⟩ := mapM_length_get hrs
  obtain ⟨hl_rk, hg_rk⟩ := mapM_length_get hrk
  have hl_ks : ks.length = bs.length := by
    rw [← hks]; simp [ksL, nsL, hl_rk, qs, hl_rs, hl_args]
  have hd_spec := foldl_lcm_dvd rk 1 one_ne_zero
  refine ⟨hh_ne, hl_ks, ?_, ?_, ?_⟩
  · intro p hp
    rw [← hks] at hp
    have hp1 : p.1 ∈ ksL := (List.of_mem_zip hp).1
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at hks_zero
    exact hks_zero p.1 hp1
  · intro s hs
    obtain ⟨b, hb, hsb⟩ := UTN.sumL_nodes bs s hs
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hqd := hg_args j hj
    unfold qdArgU at hqd
    obtain ⟨⟨p, q⟩, hpq, -⟩ := Option.bind_eq_some_iff.mp hqd
    exact (qdPolyU_spec hm bs[j] p q hpq).1 s hsb
  · intro j k n hkn z
    have hj_ks : j < ks.length := (List.getElem?_eq_some_iff.mp hkn).1
    have hj : j < bs.length := by rwa [← hl_ks]
    have hkn' : ks[j] = (k, n) := by
      rw [List.getElem?_eq_getElem hj_ks] at hkn; exact Option.some.inj hkn
    have hkj : k = (rk[j]'(by simp [hl_rk, qs, hl_args, hj]) * (d : ℚ)).num := by
      have := congrArg Prod.fst hkn'
      simpa [← hks, ksL] using this.symm
    have hnj : n = (rs[j]'(by simp [hl_rs, hl_args, hj]) / η).num := by
      have := congrArg Prod.snd hkn'
      simpa [← hks, nsL] using this.symm
    -- unpack `qdArgU m bs[j] = some args[j]`
    have hqd := hg_args j hj
    unfold qdArgU at hqd
    obtain ⟨⟨pj, qj⟩, hpq, hqd⟩ := Option.bind_eq_some_iff.mp hqd
    dsimp only at hqd
    split_ifs at hqd with hq_len
    simp only [pure, Option.some.injEq] at hqd
    obtain ⟨_, hfv_b⟩ := qdPolyU_spec hm bs[j] pj qj hpq
    rw [arg_eq hj, hfv_b z, ← P_trim' z pj, P_zero_drop1 z (trim pj),
      ← P_trim' z qj, P_len_le_one z (not_lt.mp hq_len)]
    have ha1 : (args[j]'(by omega)).1 = trim (0 :: (trim pj).drop 1) := by
      rw [← hqd]
    have ha2 : (args[j]'(by omega)).2 = ((trim pj).getD 0 0, (trim qj).getD 0 0) := by
      rw [← hqd]
    -- `k * β` part
    have hqj_len : j < qs.length := by simp [qs, hl_args, hj]
    have hrk_j := polyRatioS_spec z (hg_rk j hqj_len)
    have hrk_mem : rk[j]'(by omega) ∈ rk := List.getElem_mem _
    have hk_rat : (k : ℚ) = rk[j]'(by omega) * (d : ℚ) := by
      rw [hkj]; exact rat_mul_nat_num (hd_spec.2.2 _ hrk_mem)
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_spec.1
    have h1 : (k : ℂ) * fv ov₀ (ueOfPoly β) z = P z (trim (0 :: (trim pj).drop 1)) := by
      rw [fv_ueOfPoly, ← hβ, P_smul]
      have hrk' : P z (trim (0 :: (trim pj).drop 1)) = (rk[j]'(by omega) : ℂ) * P z b0 := by
        rw [← hrk_j]; simp only [qs, List.getElem_map, ha1, P_trim']
      rw [hrk']
      have hkC : (k : ℂ) = (rk[j]'(by omega) : ℂ) * (d : ℂ) := by exact_mod_cast hk_rat
      rw [hkC]; push_cast; field_simp
    -- `n * h` part
    have hpr := pairRatio_spec (hg_rs j (by omega))
    have hns_mem : (rs[j]'(by omega) / η) ∈ nsL := List.mem_map_of_mem (List.getElem_mem _)
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at hns_den
    have hden1 : (rs[j]'(by omega) / η).den = 1 := Decidable.of_not_not (hns_den _ hns_mem)
    have hn_rat : (n : ℚ) * η = rs[j]'(by omega) := by
      rw [hnj, rat_num_of_den_one hden1, div_mul_cancel₀ _ hη0]
    have hc1 : ((trim pj).getD 0 0 : ℚ) = n * h.1 := by
      have : (args[j]'(by omega)).2.1 = (trim pj).getD 0 0 := by rw [ha2]
      rw [← this, hpr.1, ← hh, ← hn_rat]; ring
    have hc2 : ((trim qj).getD 0 0 : ℚ) = n * h.2 := by
      have : (args[j]'(by omega)).2.2 = (trim qj).getD 0 0 := by rw [ha2]
      rw [← this, hpr.2, ← hh, ← hn_rat]; ring
    rw [h1, show ((trim pj).getD 0 0 : ℂ) = (n : ℂ) * (h.1 : ℂ) by exact_mod_cast hc1,
      show ((trim qj).getD 0 0 : ℂ) = (n : ℂ) * (h.2 : ℂ) by exact_mod_cast hc2]
    ring

/-- **`tDecideSA` decides the functions in the germ field, `cos h` transcendental discharged**
(Hermite–Lindemann, from Schanuel's theorem, for `h = h₁ + h₂ √m ≠ 0`, `m ≥ 0` rational and not a
square). -/
theorem tDecideSA_real (z₀ : ℂ) (m : ℚ) (hm0 : 0 ≤ m)
    (hsq : Nat.sqrt m.num.natAbs * Nat.sqrt m.num.natAbs ≠ m.num.natAbs ∨
      Nat.sqrt m.den * Nat.sqrt m.den ≠ m.den)
    (bs : List UE) (args : List (CPoly ℚ × ℚ × ℚ)) (e : UTN)
    (hbs : bs.mapM (qdArgU m) = some args)
    (β : CPoly ℚ) (h : ℚ × ℚ) (u : US) (ans : Bool)
    (hd : tDecideSA args e = some (β, h, u, ans))
    (hg : Good z₀ ov₀ (eT bs e)) :
    ans = true ↔ HasElementaryIntegral (UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (sinG z₀ bs e) (cosG z₀ bs e) e) := by
  unfold tDecideSA at hd
  obtain ⟨⟨β', h', ks⟩, hsr, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨u', hus, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨a, htd, hd⟩ := Option.bind_eq_some_iff.mp hd
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨h1, h2, h3, h4⟩ := hd
  subst β' h' u' a
  obtain ⟨hh_ne, hlen, hknz, hxfree, harg⟩ := shiftReadA_spec hm0 hbs hsr
  set hC : ℂ := (h.1 : ℂ) + (h.2 : ℂ) * (Real.sqrt m : ℂ)
  have hPt : Transcendental ℚ (Complex.cos hC) :=
    (Uni.mu_transc_of_algebraic (RingHom.id ℂ) (RM.isAlgebraic_add_sqrt h.1 h.2 m)
      (RM.add_sqrt_ne (RM.not_isSquare_rat hsq hm0) hm0 hh_ne)).2.2
  exact tDecideShift_real z₀ bs e β 1 ks u ans hC hPt hus htd hlen hknz harg hxfree hg

end Uni.LW
