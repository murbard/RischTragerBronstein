import RischTragerBronstein.Mixed.UnifiedRadNorm
import RischTragerBronstein.Elementary.FiniteBase
import RischTragerBronstein.Differential.Constants

/-!
# A radical with a rational branch point, read on the cover `x = r + vᵏ`

`y = root(a, n)` with `a ∈ ℚ(x)` whose factors have different multiplicities: `∛(x²(x² + 1))`
(the multiplicities `2, 1, 1` and `2` at infinity) has no model `wⁿ = p(x)` with `p` squarefree,
since the multiplicities are not all equal up to a unit modulo `n`. Over the cover `x = r + vᵏ`
(`r` a rational branch point) the multiplicity `e` at `r` becomes `k e`: with `x = v²`,
`∛(x²(x² + 1)) = v ∛(v (v⁴ + 1))`, a radical of a squarefree polynomial of degree `5`, prime
to `3`, where the residue-free decider answers at once.

The cover is a finite extension `E' = E[v]/(q)` of the field `E` of the integrand (`q` an
irreducible factor of `Vᵏ − (x − r)`), with the unique extension of the derivation; its
constants may be larger than those of `E`, and are taken as they are (`constants E'`). With the
derivation `k vᵏ⁻¹ d/dx` (so that `v′ = 1`) the integrand is `k vᵏ⁻¹ e(r + vᵏ)`, an expression
in `v` (`covE`). Elementary integrability does not change under the rescaling
(`hasElementaryIntegral_rescale_iff`) nor under the finite extension
(`hasElementaryIntegral_finite_iff`).

* `uDecideCovG_spec`: for **any** decision function `D` of unified expressions with the
  correctness statement of `uDecideS_spec`, `D (covE r k e)` is the decision for `e`.
* `uDecideCov`, `uDecideCov_spec`: with `D` the normalization of the radical (`uDecideRN`,
  `y = w sn/sd`, `wⁿ = r₀`) followed by `uDecideS`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- `xᵏ`. -/
def powU : ℕ → UE
  | 0 => .cst 1
  | k + 1 => .mul .x (powU k)

/-- **The substitution `x ↦ r + xᵏ`** (the new variable is again called `x`). -/
def covSig (r : ℚ) (k : ℕ) : UE → UE
  | .x => .add (.cst r) (powU k)
  | .cst q => .cst q
  | .add a b => .add (covSig r k a) (covSig r k b)
  | .mul a b => .mul (covSig r k a) (covSig r k b)
  | .neg a => .neg (covSig r k a)
  | .inv a => .inv (covSig r k a)
  | .root n a => .root n (covSig r k a)
  | .exp a => .exp (covSig r k a)
  | .log a => .log (covSig r k a)
  | .atan a => .atan (covSig r k a)

/-- **The integrand on the cover**: `k xᵏ⁻¹ · e(r + xᵏ)`. -/
def covE (r : ℚ) (k : ℕ) (e : UE) : UE :=
  .mul (.mul (.cst k) (powU (k - 1))) (covSig r k e)

lemma powU_nodes : ∀ k : ℕ, (powU k).nodes = []
  | 0 => rfl
  | k + 1 => by simp [powU, UE.nodes, powU_nodes k]

lemma covSig_nodes (r : ℚ) (k : ℕ) : ∀ m : UE, (covSig r k m).nodes = m.nodes.map (covSig r k)
  | .x => by simp [covSig, UE.nodes, powU_nodes]
  | .cst _ => rfl
  | .add a b => by simp [covSig, UE.nodes, covSig_nodes r k a, covSig_nodes r k b]
  | .mul a b => by simp [covSig, UE.nodes, covSig_nodes r k a, covSig_nodes r k b]
  | .neg a => by simp [covSig, UE.nodes, covSig_nodes r k a]
  | .inv a => by simp [covSig, UE.nodes, covSig_nodes r k a]
  | .root n a => by simp [covSig, UE.nodes, covSig_nodes r k a]
  | .exp a => by simp [covSig, UE.nodes, covSig_nodes r k a]
  | .log a => by simp [covSig, UE.nodes, covSig_nodes r k a]
  | .atan a => by simp [covSig, UE.nodes, covSig_nodes r k a]

lemma covE_nodes (r : ℚ) (k : ℕ) (e : UE) : (covE r k e).nodes = e.nodes.map (covSig r k) := by
  simp [covE, UE.nodes, powU_nodes, covSig_nodes]

section Val

variable {E F : Type*} [Field E] [Field F] [CharZero E] [CharZero F]

lemma powU_val (x : E) (ρ : UE → E) : ∀ k : ℕ, UE.val x ρ (powU k) = x ^ k
  | 0 => by simp [powU, UE.val]
  | k + 1 => by rw [powU, UE.val, powU_val x ρ k, pow_succ, mul_comm]; rfl

/-- The value after the substitution: the image of the value, when all the nodes are `y`. -/
lemma covSig_val (ι : E →+* F) (r : ℚ) (k : ℕ) (x : E) (s : F) (ρ : UE → E) (ρ' : UE → F)
    (hxs : (r : F) + s ^ k = ι x) (y : UE) (hy : ρ' (covSig r k y) = ι (ρ y)) :
    ∀ m : UE, (∀ t ∈ m.nodes, t = y) → UE.val s ρ' (covSig r k m) = ι (UE.val x ρ m)
  | .x, _ => by
    simp only [covSig, UE.val, powU_val]
    exact hxs
  | .cst q, _ => by simp [covSig, UE.val]
  | .add a b, hm => by
    simp only [covSig, UE.val, map_add,
      covSig_val ι r k x s ρ ρ' hxs y hy a fun t ht ↦ hm t (List.mem_append_left _ ht),
      covSig_val ι r k x s ρ ρ' hxs y hy b fun t ht ↦ hm t (List.mem_append_right _ ht)]
  | .mul a b, hm => by
    simp only [covSig, UE.val, map_mul,
      covSig_val ι r k x s ρ ρ' hxs y hy a fun t ht ↦ hm t (List.mem_append_left _ ht),
      covSig_val ι r k x s ρ ρ' hxs y hy b fun t ht ↦ hm t (List.mem_append_right _ ht)]
  | .neg a, hm => by
    simp only [covSig, UE.val, map_neg, covSig_val ι r k x s ρ ρ' hxs y hy a hm]
  | .inv a, hm => by
    simp only [covSig, UE.val, map_inv₀, covSig_val ι r k x s ρ ρ' hxs y hy a hm]
  | .root n a, hm => by
    have h := hm (.root n a) (by simp [UE.nodes])
    show ρ' (covSig r k (.root n a)) = ι (ρ (.root n a))
    rw [h, hy]
  | .exp a, hm => by
    have h := hm (.exp a) (by simp [UE.nodes])
    show ρ' (covSig r k (.exp a)) = ι (ρ (.exp a))
    rw [h, hy]
  | .log a, hm => by
    have h := hm (.log a) (by simp [UE.nodes])
    show ρ' (covSig r k (.log a)) = ι (ρ (.log a))
    rw [h, hy]
  | .atan a, hm => by
    have h := hm (.atan a) (by simp [UE.nodes])
    show ρ' (covSig r k (.atan a)) = ι (ρ (.atan a))
    rw [h, hy]

end Val

/-- The checks: `k ≥ 1`, the only node of `e` is `root(a, n)`, and `a` has no node. -/
def covOK (k n : ℕ) (a e : UE) : Bool :=
  decide (0 < k) && e.nodes.all (fun m ↦ decide (m = UE.root n a)) &&
    decide (UE.root n a ∈ e.nodes) && decide (a.nodes = [])

/-- **The decision on the cover `x = r + vᵏ`** by a decision function `D` of unified
expressions. -/
def uDecideCovG (D : UE → Option Bool) (r : ℚ) (k n : ℕ) (a e : UE) : Option Bool :=
  if covOK k n a e then D (covE r k e) else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the cover, its constants, the rescaled derivation
/-- **`uDecideCovG` is correct** for a correct decision function `D`. -/
theorem uDecideCovG_spec (D : UE → Option Bool)
    (hDs : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (r : ℚ) (k n : ℕ) (a e : UE) (ans : Bool) (h : uDecideCovG D r k n a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold uDecideCovG at h
  split_ifs at h with hok
  simp only [covOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨hk, hen⟩, hye⟩, ha0⟩ := hok
  -- `x − r ≠ 0`
  have hxr : x - (r : E) ≠ 0 := by
    have := P_ne_zero hC x hx [-r, 1] (by simp [isZero])
    have e1 : P x [-r, 1] = x - (r : E) := by
      simp [P, toPoly_cons]
      ring
    rwa [e1] at this
  -- the cover `vᵏ = x − r`
  set Q : E[X] := X ^ k - C (x - (r : E)) with hQ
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
  have hs : s ^ k = ι (x - (r : E)) := by
    have h0 : aeval s Q = 0 := by
      obtain ⟨t, ht⟩ := hqdvd
      rw [ht, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    rw [hQ] at h0
    simp only [map_sub, map_pow, aeval_X, aeval_C] at h0
    rw [hι, map_sub]
    exact sub_eq_zero.mp h0
  have hxs : (r : AdjoinRoot q) + s ^ k = ι x := by
    rw [hs, map_sub, map_ratCast]
    ring
  have hs0 : s ≠ 0 := by
    intro h0
    have : s ^ k = 0 := by rw [h0, zero_pow hk.ne']
    rw [hs] at this
    exact hxr (ι.injective (by rw [this, map_zero]))
  -- the derivation: `k vᵏ⁻¹ v′ = 1`
  have hsd : ((k : AdjoinRoot q) * s ^ (k - 1)) * s′ = 1 := by
    have h1 := congrArg (fun z : AdjoinRoot q ↦ z′) hs
    simp only [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h1
    rw [hι, deriv_algebraMap, map_sub, hx, Differential.deriv_ratCast_L, sub_zero, map_one] at h1
    rw [← h1]; ring
  set φ : AdjoinRoot q := (k : AdjoinRoot q) * s ^ (k - 1) with hφ
  have hφ0 : φ ≠ 0 := mul_ne_zero (by exact_mod_cast hk.ne') (pow_ne_zero _ hs0)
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
  have hval0 : ∀ m : UE, (∀ t ∈ m.nodes, t = UE.root n a) →
      UE.val s ρ' (covSig r k m) = ι (UE.val x ρ m) :=
    covSig_val ι r k x s ρ ρ' hxs (UE.root n a) (by rw [hρ'])
  have hval : UE.val s ρ' (covE r k e) = φ * ι (UE.val x ρ e) := by
    show UE.val s ρ' (.cst (k : ℚ)) * UE.val s ρ' (powU (k - 1)) *
      UE.val s ρ' (covSig r k e) = _
    rw [hval0 e hen, powU_val, hφ]
    simp [UE.val]
  have hn' : ∀ t ∈ (covE r k e).nodes, t = UE.root n (covSig r k a) := by
    intro t ht
    rw [covE_nodes] at ht
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    rw [hen m hm]
    rfl
  have hmem' : UE.root n (covSig r k a) ∈ (covE r k e).nodes := by
    rw [covE_nodes]
    exact List.mem_map.mpr ⟨_, hye, rfl⟩
  -- the realization on the cover
  have hR' : @UE.Realizes (AdjoinRoot q) _ _ (rescale ⟨d0⟩ φ) s ρ' (covE r k e) := by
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
  have hG' : Gen (constants (AdjoinRoot q)) s ρ' (covE r k e) := by
    set M := adjoin (constants (AdjoinRoot q)) (insert s (ρ' '' {t | t ∈ (covE r k e).nodes}))
      with hM
    have hsM : s ∈ M := subset_adjoin _ _ (Or.inl rfl)
    have hyM : ι (ρ (.root n a)) ∈ M :=
      subset_adjoin _ _ (Or.inr ⟨_, hmem', by rw [hρ']⟩)
    have hEM : ∀ z : E, ι z ∈ M := by
      intro z
      have hle : (adjoin Kc (insert x (ρ '' {t | t ∈ e.nodes}))).toSubfield ≤
          M.toSubfield.comap ι := by
        rw [IntermediateField.adjoin_toSubfield]
        refine Subfield.closure_le.mpr ?_
        rintro w (⟨c, rfl⟩ | hw | ⟨t, ht, rfl⟩)
        · show ι (algebraMap Kc E c) ∈ M
          have hc0 : (ι (algebraMap Kc E c))′ = 0 := by
            rw [hι, deriv_algebraMap, deriv_algebraMap, hC, map_zero, map_zero]
          exact IntermediateField.algebraMap_mem M
            (⟨ι (algebraMap Kc E c), hc0⟩ : constants (AdjoinRoot q))
        · show ι w ∈ M
          rw [hw, ← hxs]
          refine add_mem ?_ (pow_mem hsM k)
          have hr0 : ((r : AdjoinRoot q))′ = 0 := Differential.deriv_ratCast_L r
          exact IntermediateField.algebraMap_mem M
            (⟨(r : AdjoinRoot q), hr0⟩ : constants (AdjoinRoot q))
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
  have key := @hDs (covE r k e) ans h (constants (AdjoinRoot q)) (AdjoinRoot q) _ _ _ _
    (rescale ⟨d0⟩ φ) hDA' _ _ hCc hconst' s ρ' hs1 hR' hG'
  rw [hval] at key
  exact key.trans ((hasElementaryIntegral_rescale_iff ⟨d0⟩ φ _ hφ0).trans
    (hasElementaryIntegral_finite_iff (UE.val x ρ e)))

/-- **The decision on the cover `x = r + vᵏ`, the radical normalized**: on the cover the radical
`root(a(r + vᵏ), n)` is `w sn/sd` with `wⁿ = r₀` (the certificate `r₀, sn, sd`, checked by
`uDecideRN`), and `uDecideS` decides the expression in `v`, `w`. -/
def uDecideCov (search : UE → (α : Type) → (UCert → Option α) → Option α) (r : ℚ) (k n : ℕ)
    (r₀ sn sd : CPoly ℚ) (a e : UE) : Option Bool :=
  uDecideCovG (uDecideRN search n r₀ sn sd (covSig r k a)) r k n a e

/-- **`uDecideCov` is correct**, for every search and every certificate. -/
theorem uDecideCov_spec (search : UE → (α : Type) → (UCert → Option α) → Option α) (r : ℚ)
    (k n : ℕ) (r₀ sn sd : CPoly ℚ) (a e : UE) (ans : Bool)
    (h : uDecideCov search r k n r₀ sn sd a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideCovG_spec _
    (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideRN_spec search n r₀ sn sd (covSig r k a) e₀ ans h hC' hc' x' ρ' hx' hR' hG')
    r k n a e ans h hC hconst x ρ hx hR hG

end Uni
