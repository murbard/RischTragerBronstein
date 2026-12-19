import RischTragerBronstein.Mixed.EigCurve

/-!
# No residues of `B y / Pᵏ dx` on `yⁿ = G(x)`, and exactness (a181)

Along a branch `x = a + Tᴺ` (or `x = T⁻ᴺ`) the rotation `T ↦ ω T` (`ω` a primitive `N`-th root
of unity, `Curves.lscale`) fixes the expansions of `C⟮x⟯` and maps the expansion `r` of `y` to
another root of `Yⁿ = G`, i.e. to `κ r` with `κⁿ = 1`; `κ ≠ 1` unless `N ∣ ord r`, and
`n · ord r = N · ord_a G`. So when `n ∤ ord_a G` the form `R(x) y dx` is multiplied by `κ ≠ 1`
under the rotation while its residue is fixed: the residue vanishes (`res_twist_zero`). When
`n ∣ ord_a G` the point `a` is not a root of `P` (`Hyp.mult_G`) and `B y/Pᵏ dx` is regular
(`res_regular_zero`). At infinity `n ∤ deg G` (`Hyp.hinf`).

**`eig_second_kind`**: a Liouville form `B y/Pᵏ = v′ + ∑ cᵢ uᵢ′/uᵢ` on `C⟮x⟯⟮y⟯` is exact,
`B y/Pᵏ = v′` (`Curves.CurveData.curve_second_kind`).
-/

set_option linter.unusedSectionVars false

open Polynomial Differential IntermediateField Curves

namespace EigCurve

section Laurent

variable {K : Type*} [Field K]

/-- Two series with the same `n`-th power differ by an `n`-th root of unity. -/
lemma twist_root {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (r ρ : LaurentSeries K) (hr0 : r ≠ 0) (h : ρ ^ n = r ^ n) :
    ∃ κ : K, κ ^ n = 1 ∧ ρ = HahnSeries.C κ * r := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have hζ' : IsPrimitiveRoot ((HahnSeries.C : K →+* LaurentSeries K) ζ) n :=
    hζ.map_of_injective HahnSeries.C_injective
  have hξ : (ρ / r) ^ n = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hr0)]
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one hξ
  refine ⟨ζ ^ i, by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow], ?_⟩
  rw [map_pow, hi, div_mul_cancel₀ _ hr0]

/-- **A form multiplied by `κ ≠ 1` under the rotation has no residue.** -/
lemma res_twist_zero {ω : K} (hω0 : ω ≠ 0) {N : ℕ} (hω : IsPrimitiveRoot ω N) {n : ℕ}
    (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (r A Xd : LaurentSeries K) (hr0 : r ≠ 0)
    (hrn : (lscale ω hω0 r) ^ n = r ^ n) (hA : lscale ω hω0 A = A)
    (hXd : lscale ω hω0 Xd = HahnSeries.C ω⁻¹ * Xd) (hord : ¬ (N : ℤ) ∣ r.order) :
    LaurentSeries.res (A * r * Xd) = 0 := by
  obtain ⟨κ, -, hκ⟩ := twist_root hn hζ r (lscale ω hω0 r) hr0 hrn
  have hκ1 : κ ≠ 1 := by
    rintro rfl
    rw [map_one, one_mul] at hκ
    have hc := congrArg (fun z : LaurentSeries K ↦ z.coeff r.order) hκ
    simp only [lscale_coeff] at hc
    have hne : r.coeff r.order ≠ 0 := (not_congr HahnSeries.coeff_order_eq_zero).mpr hr0
    have h1 : ω ^ r.order = 1 := by
      have : (ω ^ r.order - 1) * r.coeff r.order = 0 := by rw [sub_mul, hc, one_mul, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
    exact hord ((hω.zpow_eq_one_iff_dvd _).mp h1)
  have hψ : lscale ω hω0 (A * r * Xd) = HahnSeries.C (κ * ω⁻¹) * (A * r * Xd) := by
    rw [map_mul, map_mul, hA, hκ, hXd, map_mul]
    ring
  have hc := congrArg (fun z : LaurentSeries K ↦ z.coeff (-1)) hψ
  simp only [lscale_coeff, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul] at hc
  have hω1 : ω ^ (-1 : ℤ) = ω⁻¹ := zpow_neg_one ω
  rw [hω1] at hc
  have h2 : ω⁻¹ * (1 - κ) * (A * r * Xd).coeff (-1) = 0 := by linear_combination hc
  have h3 : ω⁻¹ * (1 - κ) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hω0) (sub_ne_zero.mpr (Ne.symm hκ1))
  exact (mul_eq_zero.mp h2).resolve_left h3

/-- **A regular form has no residue**: `h (gP)ᵏ = gB · r · Xd` with all orders nonnegative and
`ord gP = 0`. -/
lemma res_regular_zero (gB gP r Xd : LaurentSeries K) (k : ℕ) (hgP : gP ≠ 0)
    (hoP : gP.order = 0) (hoB : gB ≠ 0 → 0 ≤ gB.order) (hor : 0 ≤ r.order)
    (hoX : 0 ≤ Xd.order) : LaurentSeries.res (gB * (gP ^ k)⁻¹ * r * Xd) = 0 := by
  by_cases hm : gB * r * Xd = 0
  · have : gB * (gP ^ k)⁻¹ * r * Xd = 0 := by
      rw [show gB * (gP ^ k)⁻¹ * r * Xd = (gB * r * Xd) * (gP ^ k)⁻¹ by ring, hm, zero_mul]
    rw [this]; rfl
  have hB0 : gB ≠ 0 := fun h0 ↦ hm (by rw [h0, zero_mul, zero_mul])
  have hr0 : r ≠ 0 := fun h0 ↦ hm (by rw [h0, mul_zero, zero_mul])
  have hX0 : Xd ≠ 0 := fun h0 ↦ hm (by rw [h0, mul_zero])
  have hPk : gP ^ k ≠ 0 := pow_ne_zero _ hgP
  set hh := gB * (gP ^ k)⁻¹ * r * Xd with hhdef
  have hh0 : hh ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hB0 (inv_ne_zero hPk)) hr0) hX0
  have e : hh * gP ^ k = gB * r * Xd := by
    rw [hhdef]; field_simp
  have ho := congrArg HahnSeries.order e
  rw [HahnSeries.order_mul hh0 hPk, HahnSeries.order_pow, hoP, smul_zero, add_zero,
    HahnSeries.order_mul (mul_ne_zero hB0 hr0) hX0, HahnSeries.order_mul hB0 hr0] at ho
  have := hoB hB0
  show hh.coeff (-1) = 0
  exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; omega)

end Laurent

section Fix

variable {Cc K : Type*} [Field Cc] [Field K] [Algebra Cc K]

lemma lscale_comp_branchSub' {ζ : K} (hζ : ζ ≠ 0) (N : ℕ) (hN : ζ ^ N = 1) (a : K) :
    (lscale ζ hζ).comp (branchSub (C := Cc) N a) = branchSub N a := by
  refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
  · rw [RingHom.comp_apply, bs_C, lscale_C]
  · rw [RingHom.comp_apply, bs_X, map_add, lscale_C, lscale_single, zpow_natCast, hN, one_mul]

lemma lscale_branchXd {ζ : K} (hζ : ζ ≠ 0) (N : ℕ) (hN : ζ ^ N = 1) (c : K) :
    lscale ζ hζ (HahnSeries.single ((N : ℤ) - 1) c) =
      HahnSeries.C ζ⁻¹ * HahnSeries.single ((N : ℤ) - 1) c := by
  rw [lscale_single, zpow_sub_one₀ hζ, zpow_natCast, hN, one_mul, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add]

lemma lscale_infXd {ζ : K} (hζ : ζ ≠ 0) (N : ℕ) (hN : ζ ^ N = 1) (c : K) :
    lscale ζ hζ (HahnSeries.single (-(N : ℤ) - 1) c) =
      HahnSeries.C ζ⁻¹ * HahnSeries.single (-(N : ℤ) - 1) c := by
  rw [lscale_single, zpow_sub_one₀ hζ, zpow_neg, zpow_natCast, hN, inv_one, one_mul,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]

end Fix

section Main

variable {Cc L : Type*} [Field Cc] [CharZero Cc] [Field L] [CharZero L] [Algebra Cc L]
variable [Differential Cc] [Differential L] [DifferentialAlgebra Cc L]
variable {n : ℕ} {G P Θ : Cc[X]} {fs : List (Cc[X] × ℕ)}
variable {K : Type*} [Field K] [CharZero K] [Algebra Cc K] [IsAlgClosed K]

lemma polyX_coe' (x y : L) (Q : Cc[X]) :
    letI := algebraAdjoinSimple (F := Cc) x
    ((algebraMap Cc⟮x⟯ Cc⟮x⟯⟮y⟯ (algebraMap Cc[X] Cc⟮x⟯ Q) : Cc⟮x⟯⟮y⟯) : L) = aeval x Q := by
  letI := algebraAdjoinSimple (F := Cc) x
  show ((algebraMap Cc[X] Cc⟮x⟯ Q : Cc⟮x⟯) : L) = _
  exact algebraMap_adjoinSimple x Q

/-- The expansion of the integrand `B y / Pᵏ` on any curve. -/
lemma emb_integrand_S (S : CurveData Cc L) (B P : Cc[X]) (k : ℕ)
    (hf : aeval S.x B * S.y / aeval S.x P ^ k ∈ Cc⟮S.x⟯⟮S.y⟯)
    (g : Cc[X] →+* LaurentSeries K) (hg : Function.Injective g) (r : LaurentSeries K)
    (hr : (S.F.map g).eval r = 0) :
    S.embG g hg r hr ⟨aeval S.x B * S.y / aeval S.x P ^ k, hf⟩ = g B * (g P ^ k)⁻¹ * r := by
  letI := algebraAdjoinSimple (F := Cc) S.x
  have e : (⟨aeval S.x B * S.y / aeval S.x P ^ k, hf⟩ : Cc⟮S.x⟯⟮S.y⟯) =
      algebraMap Cc⟮S.x⟯ Cc⟮S.x⟯⟮S.y⟯ (algebraMap Cc[X] Cc⟮S.x⟯ B) *
        (algebraMap Cc⟮S.x⟯ Cc⟮S.x⟯⟮S.y⟯ (algebraMap Cc[X] Cc⟮S.x⟯ P) ^ k)⁻¹ *
        AdjoinSimple.gen Cc⟮S.x⟯ S.y := by
    refine Subtype.ext ?_
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, IntermediateField.coe_inv,
      AdjoinSimple.coe_gen]
    rw [polyX_coe' S.x S.y B, polyX_coe' S.x S.y P]
    ring
  have e1 : S.embG g hg r hr (algebraMap Cc⟮S.x⟯ Cc⟮S.x⟯⟮S.y⟯ (algebraMap Cc[X] Cc⟮S.x⟯ B)) =
      g B := by
    rw [S.embG_algebraMap]; exact S.embXG_algebraMap g hg B
  have e2 : S.embG g hg r hr (algebraMap Cc⟮S.x⟯ Cc⟮S.x⟯⟮S.y⟯ (algebraMap Cc[X] Cc⟮S.x⟯ P)) =
      g P := by
    rw [S.embG_algebraMap]; exact S.embXG_algebraMap g hg P
  have e3 : S.embG g hg r hr (AdjoinSimple.gen Cc⟮S.x⟯ S.y) = r := S.embG_gen g hg r hr
  rw [e, map_mul, map_mul, map_inv₀, map_pow, e1, e2, e3]

/-- The expansion of the integrand `B y / Pᵏ`. -/
lemma emb_integrand (h : Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) (x y : L) (hx : x′ = 1)
    (hy : y ^ n = aeval x G) (B : Cc[X]) (k : ℕ)
    (hf : aeval x B * y / aeval x P ^ k ∈ Cc⟮x⟯⟮y⟯)
    (g : Cc[X] →+* LaurentSeries K) (hg : Function.Injective g) (r : LaurentSeries K)
    (hr : ((curve h hC x y hx hy).F.map g).eval r = 0) :
    (curve h hC x y hx hy).embG g hg r hr ⟨aeval x B * y / aeval x P ^ k, hf⟩ =
      g B * (g P ^ k)⁻¹ * r :=
  emb_integrand_S (curve h hC x y hx hy) B P k hf g hg r hr

lemma root_pow (h : Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) (x y : L) (hx : x′ = 1)
    (hy : y ^ n = aeval x G) (g : Cc[X] →+* LaurentSeries K) (r : LaurentSeries K)
    (hr : ((curve h hC x y hx hy).F.map g).eval r = 0) : r ^ n = g G := by
  have : ((X ^ n - Polynomial.C G : Cc[X][X]).map g).eval r = 0 := hr
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    eval_sub, eval_pow, eval_X, eval_C] at this
  exact sub_eq_zero.mp this

/-- **The residues at the finite branches vanish.** -/
theorem res_finite (h : Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) (x y : L) (hx : x′ = 1)
    (hy : y ^ n = aeval x G) (B : Cc[X]) (k : ℕ)
    (hf : aeval x B * y / aeval x P ^ k ∈ Cc⟮x⟯⟮y⟯)
    (a : K) (N : ℕ) (hN : N ≠ 0) (r : LaurentSeries K)
    (hr : ((curve h hC x y hx hy).F.map (branchSub N a)).eval r = 0) :
    LaurentSeries.res ((curve h hC x y hx hy).embG (branchSub N a)
      (branchSub_injective N (Nat.pos_of_ne_zero hN) a) r hr
        ⟨aeval x B * y / aeval x P ^ k, hf⟩ *
          LaurentSeries.derivation (HahnSeries.C a + HahnSeries.single (N : ℤ) (1 : K))) = 0 := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero hN
  have hn0 : 0 < n := by have := h.hn; omega
  have hinj := branchSub_injective (C := Cc) N hN0 a
  rw [emb_integrand h hC x y hx hy B k hf, SuperData.derivation_branchX N hN0 a]
  have hrn := root_pow h hC x y hx hy (branchSub N a) r hr
  have hgG : branchSub N a G ≠ 0 := (map_ne_zero_iff _ hinj).mpr h.hG0
  have hr0 : r ≠ 0 := fun h0 ↦ hgG (by rw [← hrn, h0, zero_pow hn0.ne'])
  have hK := h.map (algebraMap Cc K)
  set e := (G.map (algebraMap Cc K)).rootMultiplicity a with he
  have hord : (n : ℤ) * r.order = (N * e : ℕ) := by
    have := congrArg HahnSeries.order hrn
    rw [HahnSeries.order_pow, order_branchSub N hN0 a G h.hG0, nsmul_eq_mul] at this
    exact this
  obtain ⟨ω, hω⟩ := SuperData.exists_primitive (K := K) N hN0 (by exact_mod_cast hN)
  have hω0 : ω ≠ 0 := hω.ne_zero hN
  have hfix := lscale_comp_branchSub' (Cc := Cc) hω0 N hω.pow_eq_one a
  have hfixP : ∀ Q : Cc[X], lscale ω hω0 (branchSub N a Q) = branchSub N a Q := fun Q ↦
    congrArg (fun φ : Cc[X] →+* LaurentSeries K ↦ φ Q) hfix
  by_cases hdvd : n ∣ e
  · -- regular
    have hPa : (P.map (algebraMap Cc K)).eval a ≠ 0 := by
      intro h0
      obtain ⟨pa, hpa, hpa0⟩ := hK.root_fs h0
      have hm := hK.mult_G hpa hpa0
      obtain ⟨qa, hqa, rfl⟩ := List.mem_map.mp hpa
      obtain ⟨-, -, -, h1, h2⟩ := h.hfs qa hqa
      rw [← he] at hm
      simp only at hm
      rw [hm] at hdvd
      exact absurd (Nat.le_of_dvd h1 hdvd) (by omega)
    have hgP : branchSub N a P ≠ 0 := (map_ne_zero_iff _ hinj).mpr h.hsq.ne_zero
    refine res_regular_zero _ _ _ _ k hgP ?_ (fun hB0 ↦ ?_) ?_ ?_
    · rw [order_branchSub N hN0 a P h.hsq.ne_zero, rootMultiplicity_eq_zero hPa]; simp
    · have hB : B ≠ 0 := fun h0 ↦ hB0 (by rw [h0, map_zero])
      rw [order_branchSub N hN0 a B hB]; positivity
    · have : (0 : ℤ) ≤ (n : ℤ) * r.order := by rw [hord]; positivity
      exact nonneg_of_mul_nonneg_right this (by exact_mod_cast hn0)
    · rw [HahnSeries.order_single (by exact_mod_cast hN)]
      omega
  · -- twisted
    obtain ⟨ζ, hζ⟩ := SuperData.exists_primitive (K := K) n hn0 (by exact_mod_cast hn0.ne')
    refine res_twist_zero hω0 hω hn0 hζ r _ _ hr0 ?_ ?_ (lscale_branchXd hω0 N hω.pow_eq_one _) ?_
    · rw [← map_pow, hrn, hfixP]
    · rw [map_mul, map_inv₀, map_pow, hfixP, hfixP]
    · rintro ⟨t, ht⟩
      rw [ht] at hord
      apply hdvd
      have h1 : (N : ℤ) * ((n : ℤ) * t - e) = 0 := by push_cast at hord; linear_combination hord
      have h2 : (n : ℤ) * t - e = 0 :=
        (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hN)
      exact Int.natCast_dvd_natCast.mp ⟨t, by linarith⟩

/-- **The residues at the infinite branches vanish.** -/
theorem res_infinite (h : Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) (x y : L) (hx : x′ = 1)
    (hy : y ^ n = aeval x G) (B : Cc[X]) (k : ℕ)
    (hf : aeval x B * y / aeval x P ^ k ∈ Cc⟮x⟯⟮y⟯)
    (N : ℕ) (hN : N ≠ 0) (r : LaurentSeries K)
    (hr : ((curve h hC x y hx hy).F.map (infSub N)).eval r = 0) :
    LaurentSeries.res ((curve h hC x y hx hy).embG (infSub N)
      (infSub_injective N (Nat.pos_of_ne_zero hN)) r hr
        ⟨aeval x B * y / aeval x P ^ k, hf⟩ *
          LaurentSeries.derivation (HahnSeries.single (-(N : ℤ)) (1 : K))) = 0 := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero hN
  have hn0 : 0 < n := by have := h.hn; omega
  have hinj := infSub_injective (C := Cc) (K := K) N hN0
  rw [emb_integrand h hC x y hx hy B k hf, SuperData.derivation_infX N]
  have hrn := root_pow h hC x y hx hy (infSub N) r hr
  have hgG : infSub (K := K) N G ≠ 0 := (map_ne_zero_iff _ hinj).mpr h.hG0
  have hr0 : r ≠ 0 := fun h0 ↦ hgG (by rw [← hrn, h0, zero_pow hn0.ne'])
  have hord : (n : ℤ) * r.order = -(N * G.natDegree : ℤ) := by
    have := congrArg HahnSeries.order hrn
    rw [HahnSeries.order_pow, order_infSub N hN0 G h.hG0, nsmul_eq_mul] at this
    exact this
  obtain ⟨ω, hω⟩ := SuperData.exists_primitive (K := K) N hN0 (by exact_mod_cast hN)
  have hω0 : ω ≠ 0 := hω.ne_zero hN
  have hfix := lscale_comp_infSub (C := Cc) hω0 N hω.pow_eq_one
  have hfixP : ∀ Q : Cc[X], lscale ω hω0 (infSub N Q) = infSub N Q := fun Q ↦
    congrArg (fun φ : Cc[X] →+* LaurentSeries K ↦ φ Q) hfix
  obtain ⟨ζ, hζ⟩ := SuperData.exists_primitive (K := K) n hn0 (by exact_mod_cast hn0.ne')
  refine res_twist_zero hω0 hω hn0 hζ r _ _ hr0 ?_ ?_ (lscale_infXd hω0 N hω.pow_eq_one _) ?_
  · rw [← map_pow, hrn, hfixP]
  · rw [map_mul, map_inv₀, map_pow, hfixP, hfixP]
  · rintro ⟨t, ht⟩
    rw [ht] at hord
    apply h.hinf
    have h1 : (N : ℤ) * ((n : ℤ) * t + G.natDegree) = 0 := by linear_combination hord
    have h2 : (n : ℤ) * t + G.natDegree = 0 :=
      (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hN)
    exact Int.natCast_dvd_natCast.mp ⟨-t, by linarith⟩

/-- **A Liouville form of `B y / Pᵏ` is exact.** -/
theorem eig_second_kind (h : Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) (x y : L) (hx : x′ = 1)
    (hy : y ^ n = aeval x G)
    (hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L)) (B : Cc[X]) (k : ℕ) (v : L)
    (hv : v ∈ Cc⟮x⟯⟮y⟯) {ι : Type*} [DecidableEq ι] (s : Finset ι) (c u : ι → L)
    (hc : ∀ i ∈ s, (c i)′ = 0) (hu : ∀ i ∈ s, u i ≠ 0 ∧ u i ∈ Cc⟮x⟯⟮y⟯)
    (heq : aeval x B * y / aeval x P ^ k = v′ + ∑ i ∈ s, c i * logDeriv (u i)) :
    aeval x B * y / aeval x P ^ k = v′ := by
  have hf : aeval x B * y / aeval x P ^ k ∈ Cc⟮x⟯⟮y⟯ := by
    have hxm : ∀ Q : Cc[X], aeval x Q ∈ Cc⟮x⟯⟮y⟯ := fun Q ↦ by
      have := IntermediateField.algebraMap_mem Cc⟮x⟯⟮y⟯ (⟨aeval x Q, aeval_mem_adj x Q⟩ : Cc⟮x⟯)
      exact this
    exact div_mem (mul_mem (hxm B) (mem_adjoin_simple_self _ y)) (pow_mem (hxm P) k)
  exact (curve h hC x y hx hy).curve_second_kind (K := AlgebraicClosure Cc) hC hx hconst _ v hf hv
    s c u hc hu heq
    (fun a N hN l hl r hr ↦ res_finite h hC x y hx hy B k hf a N hN r _)
    (fun N hN l hl r hr ↦ res_infinite h hC x y hx hy B k hf N hN r _)

end Main

end EigCurve
