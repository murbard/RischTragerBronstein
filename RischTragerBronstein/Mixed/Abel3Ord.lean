import RischTragerBronstein.Mixed.AbelSum

/-!
# Orders of the chord functions on `y³ = p(x)` (Abel bridge for cube roots, step 1)

On the superelliptic curve `y³ = p(x)`:

* the "line" `ℓ = x − κ − μ y` satisfies `ℓ · ℓ̄ = (x − κ)³ − μ³ p(x)` with
  `ℓ̄ = (x − κ)² + (x − κ) μ y + μ² y²` (`lineT_mul`); at a point `(α, β)` off the line
  (`α ≠ κ + μβ`) its order is `0` (`ordAt_lineT_off`); at a non-branch point on the line it is
  `mult_α ((X − κ)³ − μ³ p)` (`ordAt_lineT_nb`, `μ ≠ 0`); at a branch point on the line it is `1`
  (`ordAt_lineT_br`, `μ ≠ 0`);
* the "vertical" `v = y − b₀` satisfies `v · v̄ = p(x) − b₀³` (`vertT_mul`) and has order
  `mult_α (p − b₀³)` at `(α, b₀)` and `0` at the other points (`ordAt_vertT`);
* `no_simple_pole_gen`: for `n ≥ 2`, `deg p ≥ 2` coprime to `n`, no function has divisor
  `(R) − (∞)` (generalizing `no_simple_pole`).
-/

open Polynomial IntermediateField HahnSeries

namespace Differential

namespace SuperData

section Pole

variable {C L K : Type*} [Field C] [PerfectField C] [Field L] [Algebra C L] [Field K] [Algebra C K]
  [IsAlgClosed K]
variable (S : SuperData C L)

open Classical in
/-- **No function has divisor `(R) − (∞)`** when `n ≥ 2` and `deg p ≥ 2` (coprime to `n`). -/
theorem no_simple_pole_gen (hn2 : 2 ≤ S.n) (hd2 : 2 ≤ S.p.natDegree) (hcop : Nat.Coprime S.n S.p.natDegree)
    (w : C⟮S.x⟯⟮S.y⟯) (hw : w ≠ 0)
    (α₀ β₀ : K) (hR : β₀ ^ S.n = (S.p.map (algebraMap C K)).eval α₀)
    (hdiv : ∀ α β : K, β ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K w α β = if α = α₀ ∧ β = β₀ then 1 else 0) : False := by
  classical
  letI := algebraAdjoinSimple (F := C) S.x
  haveI := isFractionRing_adjoin_simple S.x S.htr
  have hint : S.IsIntegralS K w := fun α β hv ↦ by rw [hdiv α β hv]; split_ifs <;> norm_num
  have hdeg := S.degree_eq' (K := K) hcop w hw hint {(α₀, β₀)} (by simpa using hR)
    (fun α β hv hn ↦ by
      rw [hdiv α β hv, if_neg]; rintro ⟨rfl, rfl⟩; exact hn (Finset.mem_singleton_self _))
  rw [Finset.sum_singleton, hdiv α₀ β₀ hR, if_pos ⟨rfl, rfl⟩] at hdeg
  obtain ⟨a, ha, hpoly⟩ := S.integral_of_regular' (K := K) w hint
  obtain ⟨lam, hlam, hlp⟩ := S.exists_lam (K := K)
  have hinf : S.ordInf K w = -1 := by linarith
  rw [S.ordInf_eq hcop w lam hlam hlp] at hinf
  have hne : S.embI lam hlam hlp w ≠ 0 := (map_ne_zero_iff _ (RingHom.injective _)).mpr hw
  have hc : ((-1 : ℤ) : WithTop ℤ) ≤ (S.embI lam hlam hlp (∑ i, algebraMap C⟮S.x⟯ C⟮S.x⟯⟮S.y⟯ (a i) *
      AdjoinSimple.gen C⟮S.x⟯ S.y ^ (i : ℕ))).orderTop := by
    rw [← ha, orderTop_eq_order hne, hinf]
  have hb := S.inf_bound hcop lam hlam hlp a (-1) hc
  have hP : ∀ i, ∃ P : C[X], a i = algebraMap C[X] C⟮S.x⟯ P := fun i ↦ by
    obtain ⟨P, hP⟩ := hpoly i
    exact ⟨P, Subtype.ext (by rw [hP, algebraMap_adjoinSimple])⟩
  have hi0 : (0 : ℕ) < S.n := S.hn
  set i0 : Fin S.n := ⟨0, hi0⟩
  have hai : ∀ i : Fin S.n, i ≠ i0 → a i = 0 := by
    intro i hi
    by_contra h
    have hbi := hb i h
    obtain ⟨P, hPe⟩ := hP i
    have hP0 : P ≠ 0 := fun h0 ↦ h (by rw [hPe, h0, map_zero])
    rw [hPe, S.embXG_inf_poly P hP0] at hbi
    have hi1 : 1 ≤ (i : ℕ) := by
      have : (i : ℕ) ≠ 0 := fun h' ↦ hi (Fin.ext h')
      omega
    have h2 : 2 ≤ S.p.natDegree * (i : ℕ) := le_trans hd2 (Nat.le_mul_of_pos_right _ hi1)
    have h2' : (2 : ℤ) ≤ (S.p.natDegree : ℤ) * ((i : ℕ) : ℤ) := by exact_mod_cast h2
    have h3 : (0 : ℤ) ≤ (S.n : ℤ) * (P.natDegree : ℤ) := by positivity
    push_cast at hbi
    linarith
  obtain ⟨P0, hP0e⟩ := hP i0
  have hdeg0 : P0.natDegree = 0 := by
    by_cases hz : P0 = 0
    · rw [hz, natDegree_zero]
    have h0 : a i0 ≠ 0 := fun h ↦ hz (by
      rw [hP0e] at h; exact (map_eq_zero_iff _ (IsFractionRing.injective C[X] C⟮S.x⟯)).mp h)
    have := hb i0 h0
    rw [hP0e, S.embXG_inf_poly P0 hz] at this
    simp only [i0] at this
    have hn2' : (2 : ℤ) ≤ S.n := by exact_mod_cast hn2
    push_cast at this
    by_contra hne0
    have h1 : (1 : ℤ) ≤ P0.natDegree := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne0
    nlinarith
  have hw0 : w = S.polyX P0 := by
    rw [ha, Finset.sum_eq_single i0]
    · rw [hP0e]; simp [i0, polyX]
    · intro i _ hi
      rw [hai i hi, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP00 : P0 ≠ 0 := fun h0 ↦ hw (by rw [hw0, h0]; simp [polyX])
  have hord := hdiv α₀ β₀ hR
  rw [if_pos ⟨rfl, rfl⟩, hw0, S.ordAt_polyX P0 hP00 α₀ β₀ hR] at hord
  have hm : (P0.map (algebraMap C K)).rootMultiplicity α₀ = 0 := by
    rw [rootMultiplicity_eq_zero_iff]
    intro hr
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.map_C, IsRoot, eval_C] at hr
    exact absurd hr (by
      have hc : P0.coeff 0 ≠ 0 := by
        intro hc; apply hP00
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero]
      exact (map_ne_zero_iff _ (algebraMap C K).injective).mpr hc)
  rw [hm] at hord
  simp at hord

end Pole

variable {C L : Type*} [Field C] [CharZero C] [IsAlgClosed C] [Field L] [Algebra C L]
variable (S : SuperData C L)

lemma yG_cube (hn3 : S.n = 3) : S.yG ^ 3 = S.polyX S.p := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, polyX_val, yG, AdjoinSimple.coe_gen, ← hn3, S.hy]

/-- The chord function `x − κ − μ y`. -/
noncomputable def lineT (mu ka : C) : C⟮S.x⟯⟮S.y⟯ :=
  S.polyX (X - Polynomial.C ka) - S.polyX (Polynomial.C mu) * S.yG

/-- Its cofactor `(x − κ)² + (x − κ) μ y + μ² y²`. -/
noncomputable def lineTB (mu ka : C) : C⟮S.x⟯⟮S.y⟯ :=
  S.polyX (X - Polynomial.C ka) ^ 2 + S.polyX (X - Polynomial.C ka) * (S.polyX (Polynomial.C mu) * S.yG) +
    (S.polyX (Polynomial.C mu) * S.yG) ^ 2

/-- The vertical `y − b₀`. -/
noncomputable def vertT (b0 : C) : C⟮S.x⟯⟮S.y⟯ := S.yG - S.polyX (Polynomial.C b0)

/-- Its cofactor `y² + b₀ y + b₀²`. -/
noncomputable def vertTB (b0 : C) : C⟮S.x⟯⟮S.y⟯ :=
  S.yG ^ 2 + S.polyX (Polynomial.C b0) * S.yG + S.polyX (Polynomial.C b0) ^ 2

lemma lineT_mul (hn3 : S.n = 3) (mu ka : C) :
    S.lineT mu ka * S.lineTB mu ka =
      S.polyX ((X - Polynomial.C ka) ^ 3 - Polynomial.C (mu ^ 3) * S.p) := by
  have h1 : S.polyX ((X - Polynomial.C ka) ^ 3 - Polynomial.C (mu ^ 3) * S.p) =
      S.polyX (X - Polynomial.C ka) ^ 3 - S.polyX (Polynomial.C mu) ^ 3 * S.polyX S.p := by
    simp [polyX]
  rw [h1, ← S.yG_cube hn3, lineT, lineTB]; ring

lemma vertT_mul (hn3 : S.n = 3) (b0 : C) :
    S.vertT b0 * S.vertTB b0 = S.polyX (S.p - Polynomial.C (b0 ^ 3)) := by
  have h1 : S.polyX (S.p - Polynomial.C (b0 ^ 3)) = S.polyX S.p - S.polyX (Polynomial.C b0) ^ 3 := by
    simp [polyX]
  rw [h1, ← S.yG_cube hn3, vertT, vertTB]; ring

lemma lineT_zero (ka : C) : S.lineT 0 ka = S.polyX (X - Polynomial.C ka) := by
  simp [lineT, polyX]

/-! ### Expansions at non-branch points -/

section NB

variable (α β : C) (hβ : β ≠ 0) (hv : β ^ S.n = (S.p.map (algebraMap C C)).eval α)

lemma embXY_lineT (mu ka : C) : S.embXY α β hβ hv (S.lineT mu ka) = ofPowerSeries ℤ C
    (pShift (X - Polynomial.C ka) α - pShift (Polynomial.C mu) α *
      branchY S.n S.hn (S.hnK C) S.p α β hβ hv) := by
  rw [lineT, map_sub, map_mul, yG, S.embXY_gen, S.embXY_polyXL, S.embXY_polyXL, map_sub, map_mul]

lemma embXY_lineTB (mu ka : C) : S.embXY α β hβ hv (S.lineTB mu ka) = ofPowerSeries ℤ C
    (pShift (X - Polynomial.C ka) α ^ 2 + pShift (X - Polynomial.C ka) α * (pShift (Polynomial.C mu) α *
      branchY S.n S.hn (S.hnK C) S.p α β hβ hv) + (pShift (Polynomial.C mu) α *
      branchY S.n S.hn (S.hnK C) S.p α β hβ hv) ^ 2) := by
  rw [lineTB, map_add, map_add, map_mul, map_pow, map_pow, map_mul, yG, S.embXY_gen,
    S.embXY_polyXL, S.embXY_polyXL]
  simp only [map_add, map_mul, map_pow]

lemma embXY_vertT (b0 : C) : S.embXY α β hβ hv (S.vertT b0) = ofPowerSeries ℤ C
    (branchY S.n S.hn (S.hnK C) S.p α β hβ hv - pShift (Polynomial.C b0) α) := by
  rw [vertT, map_sub, yG, S.embXY_gen, S.embXY_polyXL, map_sub]

lemma embXY_vertTB (b0 : C) : S.embXY α β hβ hv (S.vertTB b0) = ofPowerSeries ℤ C
    (branchY S.n S.hn (S.hnK C) S.p α β hβ hv ^ 2 + pShift (Polynomial.C b0) α *
      branchY S.n S.hn (S.hnK C) S.p α β hβ hv + pShift (Polynomial.C b0) α ^ 2) := by
  rw [vertTB, map_add, map_add, map_mul, map_pow, map_pow, yG, S.embXY_gen, S.embXY_polyXL]
  simp only [map_add, map_mul, map_pow]

end NB

lemma ne_zero_of_mul_eq_polyX {f g : C⟮S.x⟯⟮S.y⟯} {P : C[X]} (hP : P ≠ 0) (h : f * g = S.polyX P) :
    f ≠ 0 ∧ g ≠ 0 := by
  constructor
  · intro h0; rw [h0, zero_mul] at h; exact S.polyX_ne_zero hP h.symm
  · intro h0; rw [h0, mul_zero] at h; exact S.polyX_ne_zero hP h.symm

lemma lineT_poly_ne (ka mu a2 a1 a0 : C)
    (hpE : S.p = Polynomial.C a2 * X ^ 2 + Polynomial.C a1 * X + Polynomial.C a0) :
    (X - Polynomial.C ka) ^ 3 - Polynomial.C (mu ^ 3) * S.p ≠ 0 := by
  rw [hpE]
  intro h
  have := congrArg (fun P : C[X] ↦ P.coeff 3) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_zero, Polynomial.coeff_C_mul,
    Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C] at this
  have e : ((X - Polynomial.C ka) ^ 3 : C[X]).coeff 3 = 1 := by
    have hm : ((X - Polynomial.C ka) ^ 3 : C[X]).Monic := (monic_X_sub_C ka).pow 3
    have hd : ((X - Polynomial.C ka) ^ 3 : C[X]).natDegree = 3 := by
      rw [natDegree_pow, natDegree_X_sub_C]
    have := hm.coeff_natDegree; rwa [hd] at this
  rw [e] at this
  simp [Polynomial.coeff_X] at this

open Classical in
/-- **Off the line, the chord function has order `0`.** -/
theorem ordAt_lineT_off (hn3 : S.n = 3) (mu ka : C) (α β : C)
    (hv : β ^ S.n = (S.p.map (algebraMap C C)).eval α) (hoff : α ≠ ka + mu * β) :
    S.ordAt C (S.lineT mu ka) α β = 0 := by
  by_cases hβ : β = 0
  · subst hβ
    have he : (S.p.map (algebraMap C C)).eval α = 0 := by rw [← hv, zero_pow S.hn.ne']
    have hα : α ≠ ka := by simpa using hoff
    by_cases hmu : mu = 0
    · subst hmu
      rw [lineT_zero, S.ordAt_polyX _ (X_sub_C_ne_zero ka) α 0 hv]
      simp [rootMultiplicity_X_sub_C, hα]
    obtain ⟨γ, hγ, hγp⟩ := S.exists_gamma α he
    rw [S.ordAt_br _ α γ he hγ hγp]
    have hE : S.embB α γ he hγ hγp (S.lineT mu ka) = branchSub S.n α (X - Polynomial.C ka) +
        -(branchSub S.n α (Polynomial.C mu) * S.branchYe α γ hγ hγp) := by
      unfold embB
      rw [lineT, map_sub, map_mul, yG, S.embG_gen, polyX, polyX, S.embG_algebraMap,
        S.embG_algebraMap, S.embXG_algebraMap, S.embXG_algebraMap, sub_eq_add_neg]
    rw [hE]
    have hb1 : branchSub S.n α (X - Polynomial.C ka) ≠ 0 :=
      (map_ne_zero_iff _ (branchSub_injective S.n S.hn α)).mpr (X_sub_C_ne_zero ka)
    have hm0 : ((X - Polynomial.C ka).map (algebraMap C C)).rootMultiplicity α = 0 := by
      rw [Polynomial.map_sub, map_X, Polynomial.map_C, rootMultiplicity_X_sub_C]
      simp [hα]
    have ho1 : (branchSub S.n α (X - Polynomial.C ka)).orderTop = 0 := by
      rw [orderTop_eq_order hb1, order_branchSub S.n S.hn α _ (X_sub_C_ne_zero ka), hm0]; rfl
    have hbmu : branchSub S.n α (Polynomial.C mu) ≠ 0 :=
      (map_ne_zero_iff _ (branchSub_injective S.n S.hn α)).mpr (by simpa using hmu)
    have ho2 : (branchSub S.n α (Polynomial.C mu)).orderTop = 0 := by
      rw [orderTop_eq_order hbmu, order_branchSub S.n S.hn α _ (by simpa using hmu)]
      rw [Polynomial.map_C, rootMultiplicity_C]; rfl
    have ho3 : (S.branchYe α γ hγ hγp).orderTop = 1 := by
      rw [orderTop_eq_order (S.branchYe_ne_zero α γ hγ hγp), S.order_branchYe]; rfl
    have ho4 : (-(branchSub S.n α (Polynomial.C mu) * S.branchYe α γ hγ hγp)).orderTop = 1 := by
      rw [HahnSeries.orderTop_neg, HahnSeries.orderTop_mul, ho2, ho3, zero_add]
    have hsum := HahnSeries.orderTop_add_eq_left (x := branchSub S.n α (X - Polynomial.C ka))
      (y := -(branchSub S.n α (Polynomial.C mu) * S.branchYe α γ hγ hγp))
      (by rw [ho1, ho4]; exact WithTop.coe_lt_coe.mpr one_pos)
    rw [ho1] at hsum
    have hne : branchSub S.n α (X - Polynomial.C ka) +
        -(branchSub S.n α (Polynomial.C mu) * S.branchYe α γ hγ hγp) ≠ 0 := by
      intro h0; rw [h0, HahnSeries.orderTop_zero] at hsum; exact WithTop.top_ne_coe hsum
    rw [orderTop_eq_order hne] at hsum
    exact_mod_cast hsum
  · rw [S.ordAt_nb _ α β hβ hv, embXY_lineT]
    refine order_ofPS_eq_zero _ ?_
    simp only [map_sub, map_mul, constantCoeff_pShift, branchY_const]
    simp only [Algebra.algebraMap_self, Polynomial.map_id, eval_sub, eval_X, eval_C]
    intro h; apply hoff; linear_combination h

open Classical in
/-- **On the line, at a non-branch point**: the order is the multiplicity of `α` in
`(X − κ)³ − μ³ p` (for `μ ≠ 0`). -/
theorem ordAt_lineT_nb (hn3 : S.n = 3) (mu ka : C) (hmu : mu ≠ 0) (a2 a1 a0 : C)
    (hpE : S.p = Polynomial.C a2 * X ^ 2 + Polynomial.C a1 * X + Polynomial.C a0)
    (α β : C) (hβ : β ≠ 0) (hv : β ^ S.n = (S.p.map (algebraMap C C)).eval α)
    (hon : α = ka + mu * β) :
    S.ordAt C (S.lineT mu ka) α β =
      (((X - Polynomial.C ka) ^ 3 - Polynomial.C (mu ^ 3) * S.p).rootMultiplicity α : ℤ) := by
  have hq := S.lineT_poly_ne ka mu a2 a1 a0 hpE
  obtain ⟨hF0, hB0⟩ := S.ne_zero_of_mul_eq_polyX hq (S.lineT_mul hn3 mu ka)
  have hB : S.ordAt C (S.lineTB mu ka) α β = 0 := by
    rw [S.ordAt_nb _ α β hβ hv, embXY_lineTB]
    refine order_ofPS_eq_zero _ ?_
    simp only [map_add, map_mul, map_pow, constantCoeff_pShift, branchY_const]
    simp only [Algebra.algebraMap_self, Polynomial.map_id, eval_sub, eval_X, eval_C]
    rw [hon]
    have : (ka + mu * β - ka) ^ 2 + (ka + mu * β - ka) * (mu * β) + (mu * β) ^ 2 =
        3 * (mu * β) ^ 2 := by ring
    rw [this]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero hmu hβ))
  have hm := S.ordAt_mul (K := C) (α := α) (β := β) hv hF0 hB0
  rw [S.lineT_mul hn3, S.ordAt_polyX _ hq α β hv, if_neg hβ, one_mul, hB, add_zero] at hm
  rw [← hm]
  simp

open Classical in
/-- **On the line, at a branch point**: order `1` (for `μ ≠ 0`). -/
theorem ordAt_lineT_br (hn3 : S.n = 3) (mu ka : C) (hmu : mu ≠ 0)
    (he : (S.p.map (algebraMap C C)).eval ka = 0) :
    S.ordAt C (S.lineT mu ka) ka 0 = 1 := by
  obtain ⟨γ, hγ, hγp⟩ := S.exists_gamma ka he
  rw [S.ordAt_br _ ka γ he hγ hγp]
  have hE : S.embB ka γ he hγ hγp (S.lineT mu ka) =
      -(branchSub S.n ka (Polynomial.C mu) * S.branchYe ka γ hγ hγp) +
        branchSub S.n ka (X - Polynomial.C ka) := by
    unfold embB
    rw [lineT, map_sub, map_mul, yG, S.embG_gen, polyX, polyX, S.embG_algebraMap,
      S.embG_algebraMap, S.embXG_algebraMap, S.embXG_algebraMap, sub_eq_add_neg, add_comm]
  rw [hE]
  have hb1 : branchSub S.n ka (X - Polynomial.C ka) ≠ 0 :=
    (map_ne_zero_iff _ (branchSub_injective S.n S.hn ka)).mpr (X_sub_C_ne_zero ka)
  have hm1 : ((X - Polynomial.C ka).map (algebraMap C C)).rootMultiplicity ka = 1 := by
    rw [Polynomial.map_sub, map_X, Polynomial.map_C, rootMultiplicity_X_sub_C]
    simp
  have ho1 : (branchSub S.n ka (X - Polynomial.C ka)).orderTop = 3 := by
    rw [orderTop_eq_order hb1, order_branchSub S.n S.hn ka _ (X_sub_C_ne_zero ka), hm1, hn3]; rfl
  have hbmu : branchSub S.n ka (Polynomial.C mu) ≠ 0 :=
    (map_ne_zero_iff _ (branchSub_injective S.n S.hn ka)).mpr (by simpa using hmu)
  have ho2 : (branchSub S.n ka (Polynomial.C mu)).orderTop = 0 := by
    rw [orderTop_eq_order hbmu, order_branchSub S.n S.hn ka _ (by simpa using hmu)]
    rw [Polynomial.map_C, rootMultiplicity_C]; rfl
  have ho3 : (S.branchYe ka γ hγ hγp).orderTop = 1 := by
    rw [orderTop_eq_order (S.branchYe_ne_zero ka γ hγ hγp), S.order_branchYe]; rfl
  have ho4 : (-(branchSub S.n ka (Polynomial.C mu) * S.branchYe ka γ hγ hγp)).orderTop = 1 := by
    rw [HahnSeries.orderTop_neg, HahnSeries.orderTop_mul, ho2, ho3, zero_add]
  have hsum := HahnSeries.orderTop_add_eq_left
    (x := -(branchSub S.n ka (Polynomial.C mu) * S.branchYe ka γ hγ hγp))
    (y := branchSub S.n ka (X - Polynomial.C ka))
    (by rw [ho1, ho4]; exact WithTop.coe_lt_coe.mpr (by norm_num))
  rw [ho4] at hsum
  have hne : -(branchSub S.n ka (Polynomial.C mu) * S.branchYe ka γ hγ hγp) +
      branchSub S.n ka (X - Polynomial.C ka) ≠ 0 := by
    intro h0; rw [h0, HahnSeries.orderTop_zero] at hsum; exact WithTop.top_ne_coe hsum
  rw [orderTop_eq_order hne] at hsum
  exact_mod_cast hsum

open Classical in
/-- **Orders of the vertical `y − b₀`**: `mult_α (p − b₀³)` at `(α, b₀)`, `0` elsewhere. -/
theorem ordAt_vertT (hn3 : S.n = 3) (b0 : C) (α β : C)
    (hv : β ^ S.n = (S.p.map (algebraMap C C)).eval α) :
    S.ordAt C (S.vertT b0) α β =
      if β = b0 then ((S.p - Polynomial.C (b0 ^ 3)).rootMultiplicity α : ℤ) else 0 := by
  by_cases hβ : β = 0
  · subst hβ
    have he : (S.p.map (algebraMap C C)).eval α = 0 := by rw [← hv, zero_pow S.hn.ne']
    obtain ⟨γ, hγ, hγp⟩ := S.exists_gamma α he
    rw [S.ordAt_br _ α γ he hγ hγp]
    have hE : S.embB α γ he hγ hγp (S.vertT b0) =
        S.branchYe α γ hγ hγp + -branchSub S.n α (Polynomial.C b0) := by
      unfold embB
      rw [vertT, map_sub, yG, S.embG_gen, polyX, S.embG_algebraMap, S.embXG_algebraMap,
        sub_eq_add_neg]
    rw [hE]
    by_cases hb0 : b0 = 0
    · subst hb0
      rw [if_pos rfl]
      simp only [map_zero, neg_zero, add_zero, S.order_branchYe]
      -- the multiplicity of a simple root of `p`
      have hsep : S.p.Separable := PerfectField.separable_iff_squarefree.mpr S.hsq
      have hp0 : S.p - Polynomial.C ((0 : C) ^ 3) = S.p := by simp
      rw [hp0]
      have hpne : S.p ≠ 0 := S.hsq.ne_zero
      have he' : S.p.eval α = 0 := by simpa using he
      have hpos : 0 < S.p.rootMultiplicity α := (rootMultiplicity_pos hpne).mpr he'
      have hle : ¬ 1 < S.p.rootMultiplicity α := by
        rw [one_lt_rootMultiplicity_iff_isRoot hpne]
        intro h
        have h1 := hsep.aeval_derivative_ne_zero (x := α) (by rw [coe_aeval_eq_eval]; exact he')
        rw [coe_aeval_eq_eval] at h1
        exact h1 h.2
      have : S.p.rootMultiplicity α = 1 := by omega
      rw [this]; rfl
    · rw [if_neg (Ne.symm hb0)]
      have hbs : branchSub S.n α (Polynomial.C b0) ≠ 0 :=
        (map_ne_zero_iff _ (branchSub_injective S.n S.hn α)).mpr (by simpa using hb0)
      have ho2 : (-branchSub S.n α (Polynomial.C b0)).orderTop = 0 := by
        rw [HahnSeries.orderTop_neg, orderTop_eq_order hbs,
          order_branchSub S.n S.hn α _ (by simpa using hb0), Polynomial.map_C, rootMultiplicity_C]
        rfl
      have ho3 : (S.branchYe α γ hγ hγp).orderTop = 1 := by
        rw [orderTop_eq_order (S.branchYe_ne_zero α γ hγ hγp), S.order_branchYe]; rfl
      rw [add_comm]
      have hsum := HahnSeries.orderTop_add_eq_left (x := -branchSub S.n α (Polynomial.C b0))
        (y := S.branchYe α γ hγ hγp) (by rw [ho2, ho3]; exact WithTop.coe_lt_coe.mpr one_pos)
      rw [ho2] at hsum
      have hne : -branchSub S.n α (Polynomial.C b0) + S.branchYe α γ hγ hγp ≠ 0 := by
        intro h0; rw [h0, HahnSeries.orderTop_zero] at hsum; exact WithTop.top_ne_coe hsum
      rw [orderTop_eq_order hne] at hsum
      exact_mod_cast hsum
  · by_cases hb : β = b0
    · rw [if_pos hb]
      subst hb
      have hq : S.p - Polynomial.C (β ^ 3) ≠ 0 := by
        intro h
        have := congrArg Polynomial.natDegree h
        rw [natDegree_zero] at this
        have h2 : (S.p - Polynomial.C (β ^ 3)).natDegree = S.p.natDegree :=
          natDegree_sub_C
        rw [h2] at this
        exact absurd this (Nat.pos_iff_ne_zero.mp S.hp)
      obtain ⟨hF0, hB0⟩ := S.ne_zero_of_mul_eq_polyX hq (S.vertT_mul hn3 β)
      have hB : S.ordAt C (S.vertTB β) α β = 0 := by
        rw [S.ordAt_nb _ α β hβ hv, embXY_vertTB]
        refine order_ofPS_eq_zero _ ?_
        simp only [map_add, map_mul, map_pow, constantCoeff_pShift, branchY_const]
        simp only [Algebra.algebraMap_self, Polynomial.map_id, eval_C]
        have : β ^ 2 + β * β + β ^ 2 = 3 * β ^ 2 := by ring
        rw [this]
        exact mul_ne_zero (by norm_num) (pow_ne_zero _ hβ)
      have hm := S.ordAt_mul (K := C) (α := α) (β := β) hv hF0 hB0
      rw [S.vertT_mul hn3, S.ordAt_polyX _ hq α β hv, if_neg hβ, one_mul, hB, add_zero] at hm
      rw [← hm]
      simp
    · rw [if_neg hb, S.ordAt_nb _ α β hβ hv, embXY_vertT]
      refine order_ofPS_eq_zero _ ?_
      simp only [map_sub, constantCoeff_pShift, branchY_const]
      simp only [Algebra.algebraMap_self, Polynomial.map_id, eval_C]
      exact sub_ne_zero.mpr hb

end SuperData

end Differential
