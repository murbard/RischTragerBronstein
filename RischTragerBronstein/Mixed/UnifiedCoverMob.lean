import RischTragerBronstein.Mixed.UnifiedCover

/-!
# A radical with two rational branch points: the cover `(x − r₁)/(x − r₂) = vᵏ`

`UnifiedCover` reads a radical on the cover `x = r + vᵏ`, branched at `r` and at infinity. When
two finite branch points `r₁`, `r₂` have multiplicities that no unit makes `1`
(`∛((x² − 1)² (x² + 2))`: `2, 2` at `±1`, `1, 1` at `±i√2`), the cover branched at `r₁` and `r₂`
is the Möbius image `x = (α + β vᵏ)/(γ + δ vᵏ)` (`αδ − βγ ≠ 0`; for `r₁`, `r₂`:
`x = (r₁ − r₂ vᵏ)/(1 − vᵏ)`), with `vᵏ = (γ x − α)/(β − δ x)`. With the derivation
`dx/dv · d/dx`, `dx/dv = k vᵏ⁻¹ (βγ − αδ)/(γ + δ vᵏ)²`, the integrand is
`dx/dv · e((α + β vᵏ)/(γ + δ vᵏ))` (`covME`).

* `uDecideCovMG_spec`: for any decision function `D` with the correctness statement of
  `uDecideS_spec`.
* `uDecideCovM`, `uDecideCovM_spec`: with the normalization of the radical (`uDecideRN`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- **The substitution `x ↦ xU`.** -/
def covSigX (xU : UE) : UE → UE
  | .x => xU
  | .cst q => .cst q
  | .add a b => .add (covSigX xU a) (covSigX xU b)
  | .mul a b => .mul (covSigX xU a) (covSigX xU b)
  | .neg a => .neg (covSigX xU a)
  | .inv a => .inv (covSigX xU a)
  | .root n a => .root n (covSigX xU a)
  | .exp a => .exp (covSigX xU a)
  | .log a => .log (covSigX xU a)
  | .atan a => .atan (covSigX xU a)

lemma covSigX_nodes (xU : UE) (hxU : xU.nodes = []) :
    ∀ m : UE, (covSigX xU m).nodes = m.nodes.map (covSigX xU)
  | .x => by simp [covSigX, UE.nodes, hxU]
  | .cst _ => rfl
  | .add a b => by simp [covSigX, UE.nodes, covSigX_nodes xU hxU a, covSigX_nodes xU hxU b]
  | .mul a b => by simp [covSigX, UE.nodes, covSigX_nodes xU hxU a, covSigX_nodes xU hxU b]
  | .neg a => by simp [covSigX, UE.nodes, covSigX_nodes xU hxU a]
  | .inv a => by simp [covSigX, UE.nodes, covSigX_nodes xU hxU a]
  | .root n a => by simp [covSigX, UE.nodes, covSigX_nodes xU hxU a]
  | .exp a => by simp [covSigX, UE.nodes, covSigX_nodes xU hxU a]
  | .log a => by simp [covSigX, UE.nodes, covSigX_nodes xU hxU a]
  | .atan a => by simp [covSigX, UE.nodes, covSigX_nodes xU hxU a]

section Val

variable {E F : Type*} [Field E] [Field F] [CharZero E] [CharZero F]

/-- The value after the substitution, when all the nodes are `y`. -/
lemma covSigX_val (ι : E →+* F) (xU : UE) (x : E) (s : F) (ρ : UE → E) (ρ' : UE → F)
    (hxs : UE.val s ρ' xU = ι x) (y : UE) (hy : ρ' (covSigX xU y) = ι (ρ y)) :
    ∀ m : UE, (∀ t ∈ m.nodes, t = y) → UE.val s ρ' (covSigX xU m) = ι (UE.val x ρ m)
  | .x, _ => hxs
  | .cst q, _ => by simp [covSigX, UE.val]
  | .add a b, hm => by
    simp only [covSigX, UE.val, map_add,
      covSigX_val ι xU x s ρ ρ' hxs y hy a fun t ht ↦ hm t (List.mem_append_left _ ht),
      covSigX_val ι xU x s ρ ρ' hxs y hy b fun t ht ↦ hm t (List.mem_append_right _ ht)]
  | .mul a b, hm => by
    simp only [covSigX, UE.val, map_mul,
      covSigX_val ι xU x s ρ ρ' hxs y hy a fun t ht ↦ hm t (List.mem_append_left _ ht),
      covSigX_val ι xU x s ρ ρ' hxs y hy b fun t ht ↦ hm t (List.mem_append_right _ ht)]
  | .neg a, hm => by
    simp only [covSigX, UE.val, map_neg, covSigX_val ι xU x s ρ ρ' hxs y hy a hm]
  | .inv a, hm => by
    simp only [covSigX, UE.val, map_inv₀, covSigX_val ι xU x s ρ ρ' hxs y hy a hm]
  | .root n a, hm => by
    have h := hm (.root n a) (by simp [UE.nodes])
    show ρ' (covSigX xU (.root n a)) = ι (ρ (.root n a))
    rw [h, hy]
  | .exp a, hm => by
    have h := hm (.exp a) (by simp [UE.nodes])
    show ρ' (covSigX xU (.exp a)) = ι (ρ (.exp a))
    rw [h, hy]
  | .log a, hm => by
    have h := hm (.log a) (by simp [UE.nodes])
    show ρ' (covSigX xU (.log a)) = ι (ρ (.log a))
    rw [h, hy]
  | .atan a, hm => by
    have h := hm (.atan a) (by simp [UE.nodes])
    show ρ' (covSigX xU (.atan a)) = ι (ρ (.atan a))
    rw [h, hy]

end Val

/-- `γ + δ xᵏ`. -/
def mobDen (γ δ : ℚ) (k : ℕ) : UE := .add (.cst γ) (.mul (.cst δ) (powU k))

/-- `x ↦ (α + β xᵏ)/(γ + δ xᵏ)`. -/
def mobU (α β γ δ : ℚ) (k : ℕ) : UE :=
  .mul (.add (.cst α) (.mul (.cst β) (powU k))) (.inv (mobDen γ δ k))

/-- `dx/dv = k vᵏ⁻¹ (βγ − αδ)/(γ + δ vᵏ)²`. -/
def mobD (α β γ δ : ℚ) (k : ℕ) : UE :=
  .mul (.mul (.cst (k * (β * γ - α * δ))) (powU (k - 1)))
    (.inv (.mul (mobDen γ δ k) (mobDen γ δ k)))

/-- **The integrand on the cover** `x = (α + β vᵏ)/(γ + δ vᵏ)`. -/
def covME (α β γ δ : ℚ) (k : ℕ) (e : UE) : UE :=
  .mul (mobD α β γ δ k) (covSigX (mobU α β γ δ k) e)

lemma mobU_nodes (α β γ δ : ℚ) (k : ℕ) : (mobU α β γ δ k).nodes = [] := by
  simp [mobU, mobDen, UE.nodes, powU_nodes]

lemma covME_nodes (α β γ δ : ℚ) (k : ℕ) (e : UE) :
    (covME α β γ δ k e).nodes = e.nodes.map (covSigX (mobU α β γ δ k)) := by
  simp [covME, mobD, mobDen, UE.nodes, powU_nodes, covSigX_nodes _ (mobU_nodes α β γ δ k)]

/-- The checks: `k ≥ 1`, `βγ − αδ ≠ 0`, `β − δx ≠ 0`, `γx − α ≠ 0`, the only node of `e` is
`root(a, n)`, and `a` has no node. -/
def covMOK (α β γ δ : ℚ) (k n : ℕ) (a e : UE) : Bool :=
  decide (0 < k) && decide (β * γ - α * δ ≠ 0) && !isZero [β, -δ] && !isZero [-α, γ] &&
    e.nodes.all (fun m ↦ decide (m = UE.root n a)) && decide (UE.root n a ∈ e.nodes) &&
    decide (a.nodes = [])

/-- **The decision on the cover `x = (α + β vᵏ)/(γ + δ vᵏ)`** by a decision function `D`. -/
def uDecideCovMG (D : UE → Option Bool) (α β γ δ : ℚ) (k n : ℕ) (a e : UE) : Option Bool :=
  if covMOK α β γ δ k n a e then D (covME α β γ δ k e) else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 12800000 in
-- the cover, its constants, the rescaled derivation
/-- **`uDecideCovMG` is correct** for a correct decision function `D`. -/
theorem uDecideCovMG_spec (D : UE → Option Bool)
    (hDs : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (α β γ δ : ℚ) (k n : ℕ) (a e : UE) (ans : Bool)
    (h : uDecideCovMG D α β γ δ k n a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold uDecideCovMG at h
  split_ifs at h with hok
  simp only [covMOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
    at hok
  obtain ⟨⟨⟨⟨⟨⟨hk, hdet⟩, hbz⟩, haz⟩, hen⟩, hye⟩, ha0⟩ := hok
  -- `β − δ x ≠ 0`, `γ x − α ≠ 0`
  have hb0 : (β : E) - δ * x ≠ 0 := by
    have := P_ne_zero hC x hx [β, -δ] hbz
    have e1 : P x [β, -δ] = (β : E) - δ * x := by
      simp [P, toPoly_cons]
      ring
    rwa [e1] at this
  have ha0' : (γ : E) * x - α ≠ 0 := by
    have := P_ne_zero hC x hx [-α, γ] haz
    have e1 : P x [-α, γ] = (γ : E) * x - α := by
      simp [P, toPoly_cons]
      ring
    rwa [e1] at this
  have hdetE : ((β * γ - α * δ : ℚ) : E) ≠ 0 := by exact_mod_cast hdet
  obtain ⟨w, hw⟩ : ∃ w : E, w = ((γ : E) * x - α) / ((β : E) - δ * x) := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by rw [hw]; exact div_ne_zero ha0' hb0
  have hw' : w′ = ((β * γ - α * δ : ℚ) : E) / ((β : E) - δ * x) ^ 2 := by
    rw [hw, Derivation.leibniz_div]
    simp only [map_sub, Derivation.leibniz, hx, Differential.deriv_ratCast_L, smul_eq_mul,
      mul_zero, add_zero, mul_one, sub_zero, zero_sub]
    push_cast
    field_simp
    ring
  -- the cover `vᵏ = w`
  set Q : E[X] := X ^ k - C w with hQ
  have hQdeg : 0 < Q.degree := by
    rw [hQ, degree_X_pow_sub_C hk]; exact_mod_cast hk
  obtain ⟨g0, hg0irr, hg0dvd⟩ := exists_irreducible_of_degree_pos hQdeg
  have hlc : g0.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0irr.ne_zero
  set q := g0 * C (g0.leadingCoeff)⁻¹ with hq
  have hqmon : q.Monic := monic_mul_leadingCoeff_inv hg0irr.ne_zero
  have hqirr : Irreducible q :=
    (irreducible_mul_isUnit (isUnit_C.mpr (inv_ne_zero hlc).isUnit)).mpr hg0irr
  have hqdvd : q ∣ Q := dvd_trans ⟨C g0.leadingCoeff, by
    rw [hq, mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, mul_one]⟩ hg0dvd
  haveI : Fact (Irreducible q) := ⟨hqirr⟩
  haveI : Fact q.Monic := ⟨hqmon⟩
  haveI : FiniteDimensional E (AdjoinRoot q) := (AdjoinRoot.powerBasis hqirr.ne_zero).finite
  haveI : CharZero (AdjoinRoot q) :=
    charZero_of_injective_algebraMap (algebraMap E (AdjoinRoot q)).injective
  set s : AdjoinRoot q := AdjoinRoot.root q with hsdef
  set ι : E →+* AdjoinRoot q := algebraMap E (AdjoinRoot q) with hι
  have hs : s ^ k = ι w := by
    have h0 : aeval s Q = 0 := by
      obtain ⟨t, ht⟩ := hqdvd
      rw [ht, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    rw [hQ] at h0
    simp only [map_sub, map_pow, aeval_X, aeval_C] at h0
    exact sub_eq_zero.mp h0
  have hs0 : s ≠ 0 := by
    intro h0
    have : s ^ k = 0 := by rw [h0, zero_pow hk.ne']
    rw [hs] at this
    exact hw0 (ι.injective (by rw [this, map_zero]))
  set u : AdjoinRoot q := ι x with hu
  have hbu : (β : AdjoinRoot q) - δ * u ≠ 0 := by
    intro h0
    apply hb0
    apply ι.injective
    rw [map_sub, map_mul, map_ratCast, map_ratCast, map_zero, ← hu]
    exact h0
  have hιw : ι w = ((γ : AdjoinRoot q) * u - α) / ((β : AdjoinRoot q) - δ * u) := by
    rw [hw, map_div₀, map_sub, map_sub, map_mul, map_mul, map_ratCast, map_ratCast,
      map_ratCast, map_ratCast]
  have hprod : ((γ : AdjoinRoot q) + δ * s ^ k) * ((β : AdjoinRoot q) - δ * u) =
      ((β * γ - α * δ : ℚ) : AdjoinRoot q) := by
    rw [hs, hιw]
    field_simp
    push_cast
    ring
  have hdetL : ((β * γ - α * δ : ℚ) : AdjoinRoot q) ≠ 0 := by exact_mod_cast hdet
  have hden : (γ : AdjoinRoot q) + δ * s ^ k ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hprod; exact hdetL hprod.symm
  have hnum : ((α : AdjoinRoot q) + β * s ^ k) * ((β : AdjoinRoot q) - δ * u) =
      u * ((β * γ - α * δ : ℚ) : AdjoinRoot q) := by
    have h3 : (β : AdjoinRoot q) * (((γ : AdjoinRoot q) * u - α) / ((β : AdjoinRoot q) - δ * u)) *
        ((β : AdjoinRoot q) - δ * u) = β * ((γ : AdjoinRoot q) * u - α) := by
      rw [mul_assoc, div_mul_cancel₀ _ hbu]
    rw [hs, hιw, add_mul, h3]
    push_cast
    ring
  have hxs : ((α : AdjoinRoot q) + β * s ^ k) * ((γ : AdjoinRoot q) + δ * s ^ k)⁻¹ = u := by
    have h2 : (α : AdjoinRoot q) + β * s ^ k = u * ((γ : AdjoinRoot q) + δ * s ^ k) :=
      mul_right_cancel₀ hbu (by rw [hnum, mul_assoc, hprod])
    rw [h2, mul_assoc, mul_inv_cancel₀ hden, mul_one]
  -- the derivation: `dx/dv · v′ = 1`
  have hks : ((k : AdjoinRoot q) * s ^ (k - 1)) * s′ =
      ((β * γ - α * δ : ℚ) : AdjoinRoot q) / ((β : AdjoinRoot q) - δ * u) ^ 2 := by
    have h1 := congrArg (fun z : AdjoinRoot q ↦ z′) hs
    simp only [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h1
    rw [hι, deriv_algebraMap, hw', map_div₀, map_pow, map_sub, map_mul, map_ratCast,
      map_ratCast, map_ratCast] at h1
    rw [← h1]; ring
  set φ : AdjoinRoot q := (k : AdjoinRoot q) * s ^ (k - 1) *
      ((β * γ - α * δ : ℚ) : AdjoinRoot q) /
      (((γ : AdjoinRoot q) + δ * s ^ k) * ((γ : AdjoinRoot q) + δ * s ^ k)) with hφ
  have hφ0 : φ ≠ 0 := by
    rw [hφ]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast hk.ne') (pow_ne_zero _ hs0))
      hdetL) (mul_ne_zero hden hden)
  have hsd : φ * s′ = 1 := by
    calc φ * s′ = ((β * γ - α * δ : ℚ) : AdjoinRoot q) /
          (((γ : AdjoinRoot q) + δ * s ^ k) * ((γ : AdjoinRoot q) + δ * s ^ k)) *
          (((k : AdjoinRoot q) * s ^ (k - 1)) * s′) := by rw [hφ]; ring
      _ = ((β * γ - α * δ : ℚ) : AdjoinRoot q) /
          (((γ : AdjoinRoot q) + δ * s ^ k) * ((γ : AdjoinRoot q) + δ * s ^ k)) *
          (((β * γ - α * δ : ℚ) : AdjoinRoot q) / ((β : AdjoinRoot q) - δ * u) ^ 2) := by
        rw [hks]
      _ = 1 := by
        rw [← hprod]
        field_simp
  let d0 : Derivation ℤ (AdjoinRoot q) (AdjoinRoot q) := Differential.deriv
  -- the constants of the cover
  letI : Differential (constants (AdjoinRoot q)) := ⟨0⟩
  have hCc : ∀ c : constants (AdjoinRoot q), c′ = 0 := fun _ ↦ rfl
  haveI : CharZero (constants (AdjoinRoot q)) := ⟨fun a b hab ↦ by
    have := congrArg (fun z : constants (AdjoinRoot q) ↦ (z : AdjoinRoot q)) hab
    simpa using this⟩
  have hDA' : @DifferentialAlgebra (constants (AdjoinRoot q)) (AdjoinRoot q) _ _ _ _
      (rescale ⟨d0⟩ φ) :=
    @DifferentialAlgebra.mk (constants (AdjoinRoot q)) (AdjoinRoot q) _ _ _ _ (rescale ⟨d0⟩ φ)
      (fun c ↦ by
        show φ * d0 (algebraMap (constants (AdjoinRoot q)) (AdjoinRoot q) c) =
          algebraMap (constants (AdjoinRoot q)) (AdjoinRoot q) (c′)
        have hc : d0 (algebraMap (constants (AdjoinRoot q)) (AdjoinRoot q) c) = 0 := c.2
        rw [hc, hCc c, map_zero, mul_zero])
  have hconst' : ∀ z : AdjoinRoot q, (rescale ⟨d0⟩ φ).deriv z = 0 →
      z ∈ Set.range (algebraMap (constants (AdjoinRoot q)) (AdjoinRoot q)) := fun z hz ↦ by
    have hz' : z′ = 0 := (mul_eq_zero.mp hz).resolve_left hφ0
    exact ⟨⟨z, hz'⟩, rfl⟩
  have hs1 : (rescale ⟨d0⟩ φ).deriv s = 1 := hsd
  -- the value of the node on the cover
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → AdjoinRoot q, ρ' = fun _ ↦ ι (ρ (.root n a)) := ⟨_, rfl⟩
  have hmobv : ∀ ρ'' : UE → AdjoinRoot q, UE.val s ρ'' (mobU α β γ δ k) = u := by
    intro ρ''
    simp only [mobU, mobDen, UE.val, powU_val]
    exact hxs
  have hval0 : ∀ m : UE, (∀ t ∈ m.nodes, t = UE.root n a) →
      UE.val s ρ' (covSigX (mobU α β γ δ k) m) = ι (UE.val x ρ m) :=
    covSigX_val ι (mobU α β γ δ k) x s ρ ρ' (hmobv ρ') (UE.root n a) (by rw [hρ'])
  have hval : UE.val s ρ' (covME α β γ δ k e) = φ * ι (UE.val x ρ e) := by
    show UE.val s ρ' (mobD α β γ δ k) * UE.val s ρ' (covSigX (mobU α β γ δ k) e) = _
    rw [hval0 e hen, hφ]
    simp only [mobD, mobDen, UE.val, powU_val]
    push_cast
    ring
  have hn' : ∀ t ∈ (covME α β γ δ k e).nodes,
      t = UE.root n (covSigX (mobU α β γ δ k) a) := by
    intro t ht
    rw [covME_nodes] at ht
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    rw [hen m hm]
    rfl
  have hmem' : UE.root n (covSigX (mobU α β γ δ k) a) ∈ (covME α β γ δ k e).nodes := by
    rw [covME_nodes]
    exact List.mem_map.mpr ⟨_, hye, rfl⟩
  -- the realization on the cover
  have hR' : @UE.Realizes (AdjoinRoot q) _ _ (rescale ⟨d0⟩ φ) s ρ' (covME α β γ δ k e) := by
    refine ⟨fun k' b hn ↦ ?_, fun b hn ↦ ?_, fun b hn ↦ ?_, fun b hn ↦ ?_,
      fun c hn ↦ ?_⟩
    · have hkb := hn' _ hn
      injection hkb with h1 h2
      subst h1 h2
      have hva := hval0 a (by rw [ha0]; intro t ht; cases ht)
      rw [hva, hρ']
      show ι (ρ (UE.root k' a)) ^ k' = _
      rw [← map_pow, hR.1 k' a hye]
    · cases hn' _ hn
    · cases hn' _ hn
    · cases hn' _ hn
    · cases hn' _ hn
  -- the cover is generated by `v` and the node over its constants
  have hG' : Gen (constants (AdjoinRoot q)) s ρ' (covME α β γ δ k e) := by
    set M := adjoin (constants (AdjoinRoot q))
      (insert s (ρ' '' {t | t ∈ (covME α β γ δ k e).nodes})) with hM
    have hsM : s ∈ M := subset_adjoin _ _ (Or.inl rfl)
    have hyM : ι (ρ (.root n a)) ∈ M :=
      subset_adjoin _ _ (Or.inr ⟨_, hmem', by rw [hρ']⟩)
    have hEM : ∀ z : E, ι z ∈ M := by
      intro z
      have hle : (adjoin Kc (insert x (ρ '' {t | t ∈ e.nodes}))).toSubfield ≤
          M.toSubfield.comap ι := by
        rw [IntermediateField.adjoin_toSubfield]
        refine Subfield.closure_le.mpr ?_
        rintro w' (⟨c, rfl⟩ | hw | ⟨t, ht, rfl⟩)
        · show ι (algebraMap Kc E c) ∈ M
          have hc0 : (ι (algebraMap Kc E c))′ = 0 := by
            rw [hι, deriv_algebraMap, deriv_algebraMap, hC, map_zero, map_zero]
          exact IntermediateField.algebraMap_mem M
            (⟨ι (algebraMap Kc E c), hc0⟩ : constants (AdjoinRoot q))
        · show ι w' ∈ M
          rw [hw, ← hu, ← hmobv ρ']
          exact UE.val_mem_of_nodes s ρ' M hsM _ (by rw [mobU_nodes]; intro t ht; cases ht)
        · show ι (ρ t) ∈ M
          rw [hen t ht]
          exact hyM
      exact hle (hG z)
    intro z
    obtain ⟨P0, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
    refine sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def]
    exact mul_mem (hEM _) (pow_mem hsM _)
  have key := @hDs (covME α β γ δ k e) ans h (constants (AdjoinRoot q)) (AdjoinRoot q) _ _ _ _
    (rescale ⟨d0⟩ φ) hDA' _ _ hCc hconst' s ρ' hs1 hR' hG'
  rw [hval] at key
  exact key.trans ((hasElementaryIntegral_rescale_iff ⟨d0⟩ φ _ hφ0).trans
    (hasElementaryIntegral_finite_iff (UE.val x ρ e)))

/-- **The decision on the cover `x = (α + β vᵏ)/(γ + δ vᵏ)`, the radical normalized**
(`uDecideRN` with the certificate `r₀, sn, sd`, then `uDecideS`). -/
def uDecideCovM (search : UE → (α : Type) → (UCert → Option α) → Option α) (α β γ δ : ℚ)
    (k n : ℕ) (r₀ sn sd : CPoly ℚ) (a e : UE) : Option Bool :=
  uDecideCovMG (uDecideRN search n r₀ sn sd (covSigX (mobU α β γ δ k) a)) α β γ δ k n a e

/-- **`uDecideCovM` is correct**, for every search and every certificate. -/
theorem uDecideCovM_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (α β γ δ : ℚ) (k n : ℕ) (r₀ sn sd : CPoly ℚ) (a e : UE) (ans : Bool)
    (h : uDecideCovM search α β γ δ k n r₀ sn sd a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideCovMG_spec _
    (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideRN_spec search n r₀ sn sd (covSigX (mobU α β γ δ k) a) e₀ ans h hC' hc' x' ρ' hx'
        hR' hG')
    α β γ δ k n a e ans h hC hconst x ρ hx hR hG

end Uni
