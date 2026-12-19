import RischTragerBronstein.Mixed.EigUni

/-!
# Sums of eigen-terms on `yⁿ = G(x)` (a189)

On `yⁿ = G(x)` with the data `EigCurve.Hyp`, a181 decides one eigen-term `B y/Pᵏ`. Here a sum
`R₀(x) + ∑_{j ∈ J} Bⱼ yʲ/P^{kⱼ}` of terms in several eigenspaces, with a rational part.

The condition on a character `j` (`EigCurve.HJ`): `0 < j < n`, `n ∤ j aᵢ` for every multiplicity
`aᵢ` of `G`, and `n ∤ j deg G` — the rotation of a branch at a zero of `G` or at infinity
multiplies `yʲ` by a root of unity `≠ 1`, so `Bⱼ yʲ/P^{kⱼ} dx` has no residue anywhere
(`res_finite_pow`, `res_infinite_pow`).

* `eig_second_kind_sum`: a Liouville form of `∑_{j ∈ J} Bⱼ yʲ/P^{kⱼ}` is exact;
* `exists_Q_sum`: the coordinates of an antiderivative on `1, y, …, yⁿ⁻¹` (`EigCurve.li`) solve
  the Risch equations `Q′ + j (Θ/P) Q = Bⱼ/P^{kⱼ}`, one for each `j`: the sum is exact iff each
  term is;
* `exists_poly_sol_gen`: a rational solution gives a polynomial solution (for any `Θ′` that is
  not an integer multiple of `P′` at the roots of `P`; here `Θ′ = j Θ`);
* **`eig_sum_decides`**: for `Hyp` over `ℚ`, in every differential field `E = Kc⟮x⟯⟮y⟯`,
  `yⁿ = G(x)`: `R₀ + ∑_{j ∈ J} Bⱼ yʲ/P^{kⱼ}` has an elementary integral iff every remainder
  `Remⱼ` of `Bⱼ = P Sⱼ′ + (j Θ − (kⱼ − 1) P′) Sⱼ + Remⱼ` is zero — iff every term has one.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Polynomial Differential IntermediateField Curves

namespace EigCurve

/-- **The condition on the character `j`**: no residue of `yʲ`-terms at the zeros of `G` and at
infinity. -/
structure HJ {Cc : Type*} [Field Cc] (n : ℕ) (G : Cc[X]) (fs : List (Cc[X] × ℕ)) (j : ℕ) :
    Prop where
  pos : 0 < j
  lt : j < n
  mult : ∀ pa ∈ fs, ¬ n ∣ j * pa.2
  inf : ¬ n ∣ j * G.natDegree

lemma HJ.map {Cc C' : Type*} [Field Cc] [Field C'] {n : ℕ} {G : Cc[X]}
    {fs : List (Cc[X] × ℕ)} {j : ℕ} (φ : Cc →+* C') (h : HJ n G fs j) :
    HJ n (G.map φ) (fs.map fun pa ↦ (pa.1.map φ, pa.2)) j where
  pos := h.pos
  lt := h.lt
  mult := by
    intro pa hpa
    obtain ⟨qa, hqa, rfl⟩ := List.mem_map.mp hpa
    exact h.mult qa hqa
  inf := by rw [natDegree_map_eq_of_injective φ.injective]; exact h.inf

section Main

variable {Cc L : Type*} [Field Cc] [CharZero Cc] [Field L] [CharZero L] [Algebra Cc L]
variable [Differential Cc] [Differential L] [DifferentialAlgebra Cc L]
variable {n : ℕ} {G P Θ : Cc[X]} {fs : List (Cc[X] × ℕ)}
variable {K : Type*} [Field K] [CharZero K] [Algebra Cc K] [IsAlgClosed K]

/-- The expansion of a term `B yʲ / Pᵏ` on any curve. -/
lemma emb_pow_S (S : CurveData Cc L) (B P : Cc[X]) (k j : ℕ)
    (hf : aeval S.x B * S.y ^ j / aeval S.x P ^ k ∈ Cc⟮S.x⟯⟮S.y⟯)
    (g : Cc[X] →+* LaurentSeries K) (hg : Function.Injective g) (r : LaurentSeries K)
    (hr : (S.F.map g).eval r = 0) :
    S.embG g hg r hr ⟨aeval S.x B * S.y ^ j / aeval S.x P ^ k, hf⟩ =
      g B * (g P ^ k)⁻¹ * r ^ j := by
  letI := algebraAdjoinSimple (F := Cc) S.x
  have e : (⟨aeval S.x B * S.y ^ j / aeval S.x P ^ k, hf⟩ : Cc⟮S.x⟯⟮S.y⟯) =
      algebraMap Cc⟮S.x⟯ Cc⟮S.x⟯⟮S.y⟯ (algebraMap Cc[X] Cc⟮S.x⟯ B) *
        (algebraMap Cc⟮S.x⟯ Cc⟮S.x⟯⟮S.y⟯ (algebraMap Cc[X] Cc⟮S.x⟯ P) ^ k)⁻¹ *
        AdjoinSimple.gen Cc⟮S.x⟯ S.y ^ j := by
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
  rw [e, map_mul, map_mul, map_inv₀, map_pow, map_pow, e1, e2, e3]

/-- **The residues of `B yʲ/Pᵏ dx` at the finite branches vanish.** -/
theorem res_finite_pow (h : Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) (x y : L) (hx : x′ = 1)
    (hy : y ^ n = aeval x G) {j : ℕ} (hj : HJ n G fs j) (B : Cc[X]) (k : ℕ)
    (a : K) (N : ℕ) (hN : N ≠ 0) (r : LaurentSeries K)
    (hr : ((curve h hC x y hx hy).F.map (branchSub N a)).eval r = 0) :
    LaurentSeries.res (branchSub N a B * (branchSub N a P ^ k)⁻¹ * r ^ j *
      LaurentSeries.derivation (HahnSeries.C a + HahnSeries.single (N : ℤ) (1 : K))) = 0 := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero hN
  have hn0 : 0 < n := by have := h.hn; omega
  have hinj := branchSub_injective (C := Cc) N hN0 a
  rw [SuperData.derivation_branchX N hN0 a]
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
  by_cases hPa : (P.map (algebraMap Cc K)).eval a = 0
  · -- twisted
    obtain ⟨pa, hpa, hpa0⟩ := hK.root_fs hPa
    have hm := hK.mult_G hpa hpa0
    obtain ⟨qa, hqa, rfl⟩ := List.mem_map.mp hpa
    rw [← he] at hm
    simp only at hm
    obtain ⟨ζ, hζ⟩ := SuperData.exists_primitive (K := K) n hn0 (by exact_mod_cast hn0.ne')
    refine res_twist_zero hω0 hω hn0 hζ (r ^ j) _ _ (pow_ne_zero _ hr0) ?_ ?_
      (lscale_branchXd hω0 N hω.pow_eq_one _) ?_
    · rw [map_pow, ← pow_mul, mul_comm j n, pow_mul, ← map_pow, hrn, hfixP, ← hrn, ← pow_mul,
        ← pow_mul, mul_comm]
    · rw [map_mul, map_inv₀, map_pow, hfixP, hfixP]
    · rintro ⟨t, ht⟩
      rw [HahnSeries.order_pow, nsmul_eq_mul] at ht
      apply hj.mult qa hqa
      have h1 : (N : ℤ) * ((n : ℤ) * t - (j : ℤ) * e) = 0 := by
        push_cast at hord
        linear_combination (j : ℤ) * hord - (n : ℤ) * ht
      have h2 : (n : ℤ) * t - (j : ℤ) * e = 0 :=
        (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hN)
      rw [← hm]
      exact Int.natCast_dvd_natCast.mp ⟨t, by push_cast; linarith⟩
  · -- regular
    have hgP : branchSub N a P ≠ 0 := (map_ne_zero_iff _ hinj).mpr h.hsq.ne_zero
    refine res_regular_zero _ _ _ _ k hgP ?_ (fun hB0 ↦ ?_) ?_ ?_
    · rw [order_branchSub N hN0 a P h.hsq.ne_zero, rootMultiplicity_eq_zero hPa]; simp
    · have hB : B ≠ 0 := fun h0 ↦ hB0 (by rw [h0, map_zero])
      rw [order_branchSub N hN0 a B hB]; positivity
    · have h1 : (0 : ℤ) ≤ (n : ℤ) * r.order := by rw [hord]; positivity
      have h2 : 0 ≤ r.order := nonneg_of_mul_nonneg_right h1 (by exact_mod_cast hn0)
      rw [HahnSeries.order_pow, nsmul_eq_mul]
      positivity
    · rw [HahnSeries.order_single (by exact_mod_cast hN)]
      omega

/-- **The residues of `B yʲ/Pᵏ dx` at the infinite branches vanish.** -/
theorem res_infinite_pow (h : Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) (x y : L) (hx : x′ = 1)
    (hy : y ^ n = aeval x G) {j : ℕ} (hj : HJ n G fs j) (B : Cc[X]) (k : ℕ)
    (N : ℕ) (hN : N ≠ 0) (r : LaurentSeries K)
    (hr : ((curve h hC x y hx hy).F.map (infSub N)).eval r = 0) :
    LaurentSeries.res (infSub (K := K) N B * (infSub N P ^ k)⁻¹ * r ^ j *
      LaurentSeries.derivation (HahnSeries.single (-(N : ℤ)) (1 : K))) = 0 := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero hN
  have hn0 : 0 < n := by have := h.hn; omega
  have hinj := infSub_injective (C := Cc) (K := K) N hN0
  rw [SuperData.derivation_infX N]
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
  refine res_twist_zero hω0 hω hn0 hζ (r ^ j) _ _ (pow_ne_zero _ hr0) ?_ ?_
    (lscale_infXd hω0 N hω.pow_eq_one _) ?_
  · rw [map_pow, ← pow_mul, mul_comm j n, pow_mul, ← map_pow, hrn, hfixP, ← hrn, ← pow_mul,
      ← pow_mul, mul_comm]
  · rw [map_mul, map_inv₀, map_pow, hfixP, hfixP]
  · rintro ⟨t, ht⟩
    rw [HahnSeries.order_pow, nsmul_eq_mul] at ht
    apply hj.inf
    have h1 : (N : ℤ) * ((n : ℤ) * t + (j : ℤ) * G.natDegree) = 0 := by
      linear_combination (j : ℤ) * hord - (n : ℤ) * ht
    have h2 : (n : ℤ) * t + (j : ℤ) * G.natDegree = 0 :=
      (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hN)
    exact Int.natCast_dvd_natCast.mp ⟨-t, by push_cast; linarith⟩

end Main

/-- The residue of a finite sum. -/
lemma res_sum' {K : Type*} [Field K] {ι : Type*} (J : Finset ι) (f : ι → LaurentSeries K) :
    LaurentSeries.res (∑ j ∈ J, f j) = ∑ j ∈ J, LaurentSeries.res (f j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [LaurentSeries.res]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [LaurentSeries.res]

/-- At a root of `P`, `j Θ` is not an integer multiple of `P′`. -/
lemma nonint_pow {K : Type*} [Field K] [CharZero K] {n : ℕ} {G P Θ : K[X]}
    {fs : List (K[X] × ℕ)} (h : Hyp n G P Θ fs) {j : ℕ} (hj : HJ n G fs j) {a : K}
    (ha : P.eval a = 0) (z : ℤ) :
    (C (j : K) * Θ).eval a ≠ z * (derivative P).eval a := by
  intro hz
  obtain ⟨pa, hpa, hpa0⟩ := h.root_fs ha
  obtain ⟨-, hΘa⟩ := h.at_root hpa hpa0
  have hd := h.deriv_ne ha
  rw [eval_mul, eval_C] at hz
  have h1 : (((j * pa.2 : ℕ) : ℤ) : K) = (((n : ℤ) * z : ℤ) : K) := by
    apply mul_right_cancel₀ hd
    push_cast
    linear_combination (-(j : K)) * hΘa + (n : K) * hz
  have h2 : ((j * pa.2 : ℕ) : ℤ) = (n : ℤ) * z := Int.cast_injective h1
  exact hj.mult pa hpa (Int.natCast_dvd_natCast.mp ⟨z, h2⟩)

section Sum

variable {Cc L : Type*} [Field Cc] [CharZero Cc] [Field L] [CharZero L] [Algebra Cc L]
variable [Differential Cc] [Differential L] [DifferentialAlgebra Cc L]
variable {n : ℕ} {G P Θ : Cc[X]} {fs : List (Cc[X] × ℕ)}

/-- **A Liouville form of a sum of eigen-terms `∑ Bⱼ yʲ/P^{kⱼ}` is exact.** -/
theorem eig_second_kind_sum (h : Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) (x y : L) (hx : x′ = 1)
    (hy : y ^ n = aeval x G)
    (hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L)) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, HJ n G fs j) (B : ℕ → Cc[X]) (k : ℕ → ℕ) (v : L)
    (hv : v ∈ Cc⟮x⟯⟮y⟯) {ι : Type*} [DecidableEq ι] (s : Finset ι) (c u : ι → L)
    (hc : ∀ i ∈ s, (c i)′ = 0) (hu : ∀ i ∈ s, u i ≠ 0 ∧ u i ∈ Cc⟮x⟯⟮y⟯)
    (heq : ∑ j ∈ J, aeval x (B j) * y ^ j / aeval x P ^ k j =
      v′ + ∑ i ∈ s, c i * logDeriv (u i)) :
    ∑ j ∈ J, aeval x (B j) * y ^ j / aeval x P ^ k j = v′ := by
  classical
  have hxm : ∀ Q : Cc[X], aeval x Q ∈ Cc⟮x⟯⟮y⟯ := fun Q ↦ by
    have := IntermediateField.algebraMap_mem Cc⟮x⟯⟮y⟯ (⟨aeval x Q, aeval_mem_adj x Q⟩ : Cc⟮x⟯)
    exact this
  have hfj : ∀ j, aeval x (B j) * y ^ j / aeval x P ^ k j ∈ Cc⟮x⟯⟮y⟯ := fun j ↦
    div_mem (mul_mem (hxm _) (pow_mem (mem_adjoin_simple_self _ y) j)) (pow_mem (hxm P) _)
  have hf : ∑ j ∈ J, aeval x (B j) * y ^ j / aeval x P ^ k j ∈ Cc⟮x⟯⟮y⟯ :=
    sum_mem fun j _ ↦ hfj j
  have hsub : (⟨∑ j ∈ J, aeval x (B j) * y ^ j / aeval x P ^ k j, hf⟩ : Cc⟮x⟯⟮y⟯) =
      ∑ j ∈ J, (⟨aeval x (B j) * y ^ j / aeval x P ^ k j, hfj j⟩ : Cc⟮x⟯⟮y⟯) := by
    refine Subtype.ext ?_
    simp only [AddSubmonoidClass.coe_finsetSum]
  have hres : ∀ (g : Cc[X] →+* LaurentSeries (AlgebraicClosure Cc)) (hg : Function.Injective g)
      (r : LaurentSeries (AlgebraicClosure Cc))
      (hr : ((curve h hC x y hx hy).F.map g).eval r = 0)
      (Xd : LaurentSeries (AlgebraicClosure Cc)),
      (∀ j ∈ J, LaurentSeries.res (g (B j) * (g P ^ k j)⁻¹ * r ^ j * Xd) = 0) →
      LaurentSeries.res ((curve h hC x y hx hy).embG g hg r hr
        ⟨∑ j ∈ J, aeval x (B j) * y ^ j / aeval x P ^ k j, hf⟩ * Xd) = 0 := by
    intro g hg r hr Xd hz
    have e : (curve h hC x y hx hy).embG g hg r hr
        ⟨∑ j ∈ J, aeval x (B j) * y ^ j / aeval x P ^ k j, hf⟩ =
        ∑ j ∈ J, (curve h hC x y hx hy).embG g hg r hr
          ⟨aeval x (B j) * y ^ j / aeval x P ^ k j, hfj j⟩ :=
      (congrArg _ hsub).trans (map_sum _ _ _)
    refine (congrArg (fun z ↦ LaurentSeries.res (z * Xd)) e).trans ?_
    beta_reduce
    rw [Finset.sum_mul, res_sum']
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have e3 := emb_pow_S (curve h hC x y hx hy) (B j) P (k j) j (hfj j) g hg r hr
    exact (congrArg (fun z ↦ LaurentSeries.res (z * Xd)) e3).trans (hz j hj)
  exact (curve h hC x y hx hy).curve_second_kind (K := AlgebraicClosure Cc) hC hx hconst _ v hf hv
    s c u hc hu heq
    (fun a N hN l hl r hr ↦ hres _ _ r ((curve h hC x y hx hy).root_of_mem hl hr) _ fun j hj ↦
      res_finite_pow h hC x y hx hy (hJ j hj) (B j) (k j) a N hN r ((curve h hC x y hx hy).root_of_mem hl hr))
    (fun N hN l hl r hr ↦ hres _ _ r ((curve h hC x y hx hy).root_of_mem hl hr) _ fun j hj ↦
      res_infinite_pow h hC x y hx hy (hJ j hj) (B j) (k j) N hN r ((curve h hC x y hx hy).root_of_mem hl hr))

/-- **The coordinates of an antiderivative of a sum of eigen-terms** solve the Risch equations
`Q′ + j (Θ/P) Q = Bⱼ/P^{kⱼ}` in `C⟮x⟯`, one for each `j`. -/
theorem exists_Q_sum (h : Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) (x y : L) (hx : x′ = 1)
    (hy : y ^ n = aeval x G) (J : Finset ℕ) (hJ : ∀ j ∈ J, j < n) (B : ℕ → Cc[X]) (k : ℕ → ℕ)
    (v : L) (hv : v ∈ Cc⟮x⟯⟮y⟯)
    (hex : ∑ j ∈ J, aeval x (B j) * y ^ j / aeval x P ^ k j = v′) :
    ∀ j ∈ J, ∃ Q ∈ Cc⟮x⟯,
      Q′ + (j : L) * (aeval x Θ / aeval x P) * Q = aeval x (B j) / aeval x P ^ k j := by
  classical
  set S := curve h hC x y hx hy with hS
  have hN : S.F.natDegree = n := natDegree_X_pow_sub_C
  have hcl : DerivClosed Cc⟮x⟯ := derivClosed_adjoin_simple x 1 (by rw [hx, map_one])
  set η : L := aeval x Θ / aeval x P with hη
  have hηm : η ∈ Cc⟮x⟯ := div_mem (aeval_mem_adj x Θ) (aeval_mem_adj x P)
  set R : ℕ → L := fun i ↦ if i ∈ J then aeval x (B i) / aeval x P ^ k i else 0 with hR
  have hRm : ∀ i, R i ∈ Cc⟮x⟯ := fun i ↦ by
    simp only [hR]
    split_ifs
    · exact div_mem (aeval_mem_adj x _) (pow_mem (aeval_mem_adj x P) _)
    · exact zero_mem _
  -- the coordinates of `v`
  set a : ℕ → L := fun i ↦ if hi : i < S.F.natDegree then ((S.coords ⟨v, hv⟩ ⟨i, hi⟩ : Cc⟮x⟯) : L)
    else 0 with ha
  have ham : ∀ i, a i ∈ Cc⟮x⟯ := fun i ↦ by
    simp only [ha]
    split_ifs
    · exact SetLike.coe_mem _
    · exact zero_mem _
  have hvsum : v = ∑ i ∈ Finset.range n, a i * y ^ i := by
    have h1 := congrArg (fun z : Cc⟮S.x⟯⟮S.y⟯ ↦ (z : L)) (S.coords_spec ⟨v, hv⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      AdjoinSimple.coe_gen] at h1
    rw [← hN, ← Fin.sum_univ_eq_sum_range (fun i ↦ a i * y ^ i)]
    refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [ha, dif_pos i.2]
    rfl
  have hv' : v′ = ∑ i ∈ Finset.range n, ((a i)′ + (i : L) * η * a i) * y ^ i := by
    rw [hvsum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ deriv_term h hC hx hy (a i) i
  have hRy : ∑ j ∈ J, aeval x (B j) * y ^ j / aeval x P ^ k j =
      ∑ i ∈ Finset.range n, R i * y ^ i := by
    rw [← Finset.sum_subset (s₁ := J) (fun j hj ↦ Finset.mem_range.mpr (hJ j hj))
      (fun i _ hi ↦ by simp only [hR, if_neg hi, zero_mul])]
    exact Finset.sum_congr rfl fun j hj ↦ by simp only [hR, if_pos hj]; ring
  have hsum : ∑ i ∈ Finset.range n, ((a i)′ + (i : L) * η * a i - R i) * y ^ i = 0 := by
    have hex' : ∑ i ∈ Finset.range n, ((a i)′ + (i : L) * η * a i) * y ^ i -
        ∑ i ∈ Finset.range n, R i * y ^ i = 0 := by
      rw [← hv', ← hRy, hex, sub_self]
    rw [← Finset.sum_sub_distrib] at hex'
    exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans hex'
  have hz := li h hC hx hy (Finset.range n)
    (fun i ↦ (a i)′ + (i : L) * η * a i - R i)
    (fun i hi ↦ Finset.mem_range.mp hi)
    (fun i ↦ sub_mem (add_mem (hcl _ (ham i))
      (mul_mem (mul_mem (IntermediateField.natCast_mem _ _) hηm) (ham i))) (hRm i)) hsum
  intro j hj
  refine ⟨a j, ham j, ?_⟩
  have h1 := hz j (Finset.mem_range.mpr (hJ j hj))
  simp only [hR, if_pos hj] at h1
  linear_combination h1

/-- **A rational solution gives a polynomial solution** of the reduced equation, for any `Θ′`
that is not an integer multiple of `P′` at the roots of the squarefree `P`
(`exists_poly_sol` with `Θ′` in place of `Θ`). -/
theorem exists_poly_sol_gen (P Θ' : Cc[X]) (hsq : Squarefree P)
    (hni : ∀ a : AlgebraicClosure Cc,
      (P.map (algebraMap Cc (AlgebraicClosure Cc))).eval a = 0 → ∀ z : ℤ,
        (Θ'.map (algebraMap Cc (AlgebraicClosure Cc))).eval a ≠
          z * (derivative (P.map (algebraMap Cc (AlgebraicClosure Cc)))).eval a)
    (hC : ∀ c : Cc, c′ = 0) (x : L) (hx : x′ = 1)
    (B : Cc[X]) (k : ℕ) (hk : 1 ≤ k) (Q : L) (hQm : Q ∈ Cc⟮x⟯)
    (hQ : Q′ + aeval x Θ' / aeval x P * Q = aeval x B / aeval x P ^ k) :
    ∃ S₁ : (AlgebraicClosure Cc)[X],
      P.map (algebraMap Cc (AlgebraicClosure Cc)) * derivative S₁ +
        (Θ'.map (algebraMap Cc (AlgebraicClosure Cc)) - C ((k : AlgebraicClosure Cc) - 1) *
          derivative (P.map (algebraMap Cc (AlgebraicClosure Cc)))) * S₁ =
      B.map (algebraMap Cc (AlgebraicClosure Cc)) := by
  have htr : Transcendental Cc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hinj := transcendental_iff_injective.mp htr
  have hPx : aeval x P ≠ 0 := aeval_ne_zero_of_tr x htr hsq.ne_zero
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨U, V, rfl⟩ := (mem_adjoin_simple_iff Cc Q).mp hQm
  set φ := algebraMap Cc (AlgebraicClosure Cc) with hφ
  by_cases hQ0 : aeval x U / aeval x V = 0
  · rw [hQ0, map_zero, mul_zero, add_zero] at hQ
    have hB : aeval x B = 0 := by
      have := hQ.symm
      rwa [div_eq_zero_iff, or_iff_left (pow_ne_zero _ hPx)] at this
    have hB0 : B = 0 := hinj (hB.trans (map_zero _).symm)
    exact ⟨0, by simp [hB0]⟩
  have hVx : aeval x V ≠ 0 := fun h0 ↦ hQ0 (by rw [h0, div_zero])
  have hUx : aeval x U ≠ 0 := fun h0 ↦ hQ0 (by rw [h0, zero_div])
  have hU : U ≠ 0 := fun h0 ↦ hUx (by rw [h0, map_zero])
  have hV : V ≠ 0 := fun h0 ↦ hVx (by rw [h0, map_zero])
  have hwV : aeval x U / aeval x V * aeval x V = aeval x U := div_mul_cancel₀ _ hVx
  have hd := congrArg (fun z : L ↦ z′) hwV
  simp only [Derivation.leibniz, smul_eq_mul, deriv_aeval_x x hC hx] at hd
  have hQ' : (aeval x U / aeval x V)′ =
      aeval x B / aeval x P ^ (k + 1) - aeval x Θ' / aeval x P * (aeval x U / aeval x V) := by
    linear_combination hQ
  have hpoly : aeval x (P ^ (k + 1) * (derivative U * V - U * derivative V) +
      Θ' * U * V * P ^ k - B * V ^ 2) = 0 := by
    simp only [map_sub, map_add, map_mul, map_pow]
    rw [← hd, hQ']
    field_simp
    ring
  have hpoly' := sub_eq_zero.mp (hinj (hpoly.trans (map_zero _).symm))
  have hsqK : Squarefree (P.map φ) :=
    ((PerfectField.separable_iff_squarefree.mpr hsq).map).squarefree
  have hUK : U.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hU
  have hVK : V.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hV
  have hPK : P.map φ ≠ 0 := hsqK.ne_zero
  have hI : (P.map φ) ^ (k + 1) * (derivative (U.map φ) * V.map φ -
      U.map φ * derivative (V.map φ)) + Θ'.map φ * U.map φ * V.map φ * (P.map φ) ^ (k + 1 - 1) =
      B.map φ * (V.map φ) ^ 2 := by
    have := congrArg (Polynomial.map φ) hpoly'
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      ← derivative_map] at this
    rw [Nat.add_sub_cancel]
    exact this
  obtain ⟨S₁, hS₁⟩ := EigPoly.den_dvd (P.map φ) (Θ'.map φ) (B.map φ) (U.map φ) (V.map φ) (k + 1)
    (by omega) hsqK hUK hVK hni hI
  rw [Nat.add_sub_cancel] at hS₁ hI
  refine ⟨S₁, ?_⟩
  have hD1 := congrArg derivative hS₁
  rw [derivative_mul, derivative_mul] at hD1
  have hpp : P.map φ * derivative ((P.map φ) ^ k) =
      C (k : AlgebraicClosure Cc) * (P.map φ) ^ k * derivative (P.map φ) := by
    rw [derivative_pow]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; ring
  have key : (V.map φ) ^ 2 * (P.map φ) ^ k * P.map φ *
      (P.map φ * derivative S₁ + (Θ'.map φ - C (k : AlgebraicClosure Cc) *
        derivative (P.map φ)) * S₁ - B.map φ) = 0 := by
    linear_combination (-(V.map φ * (P.map φ) ^ k * (P.map φ) ^ 2)) * hD1 +
      (-(V.map φ * (P.map φ) ^ k * P.map φ * (Θ'.map φ - C (k : AlgebraicClosure Cc) *
        derivative (P.map φ)) - derivative (V.map φ) * (P.map φ) ^ k * (P.map φ) ^ 2)) * hS₁ +
      (V.map φ * (P.map φ) ^ k * P.map φ * U.map φ) * hpp + ((P.map φ) ^ k * P.map φ) * hI
  have hne : (V.map φ) ^ 2 * (P.map φ) ^ k * P.map φ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hVK) (pow_ne_zero _ hPK)) hPK
  have := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hne)
  rw [← this]
  push_cast
  ring_nf

end Sum

end EigCurve
