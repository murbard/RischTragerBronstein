import RischTragerBronstein.Algebraic.SuperSecondKind

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

/-!
# Superelliptic curves with `gcd(n, deg p) > 1`: the places at infinity

On `yⁿ = p(x)` with `d = deg p` and `g = gcd(n, d)` there are `g` places at infinity, each of
ramification `n/g`. The expansion `x = s⁻ⁿ`, `y = s⁻ᵈ W(sⁿ)` (`Wⁿ = (rev p)(t)`, `W(0) ≠ 0`)
is a ring embedding of the function field into Laurent series in `s` for any `d` (`s` is not a
local parameter when `g > 1`, but orders and residues are those of a place times `g`); twisting
`y ↦ c y` by the `n`-th roots of unity `c` gives the expansions along all the places.

* `dil n`: the substitution `t ↦ sⁿ` (`embDomain`), a ring map; elements of `C(x)` expand into its
  image (`embXG_dil`), so a term `R(x) yʲ / p(x)` expands into `s^{−dj}` times a series in `sⁿ`;
* `res_inf_zero`: hence its residue at infinity (along `dx = −n s^{−n−1} ds`) vanishes when
  `n ∤ d j`;
* `const_of_ord_gen`: an element without zeros and poles at the finite points and of order `≥ 0`
  along every twisted expansion at infinity is a constant (the twists separate the components
  `aᵢ yⁱ`: a discrete Fourier sum over the roots of unity);
* **`super_second_kind_gen`**: a Liouville form `f = v′ + ∑ cᵢ uᵢ′/uᵢ` whose residues vanish at
  every finite point and along every twisted expansion at infinity is exact, `f = v′` — with no
  condition on `gcd(n, d)`.
-/

open Polynomial IntermediateField HahnSeries

namespace Differential

section Dil

variable {K : Type*} [Field K]

lemma dil_inj (n : ℕ) (hn : 0 < n) : Function.Injective (AddMonoidHom.mulLeft (n : ℤ)) :=
  fun a b h ↦ mul_left_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne') h

lemma dil_mono (n : ℕ) (hn : 0 < n) (a b : ℤ) :
    AddMonoidHom.mulLeft (n : ℤ) a ≤ AddMonoidHom.mulLeft (n : ℤ) b ↔ a ≤ b := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  show (n : ℤ) * a ≤ n * b ↔ a ≤ b
  exact ⟨fun h ↦ le_of_mul_le_mul_left h hn', fun h ↦ mul_le_mul_of_nonneg_left h hn'.le⟩

/-- **`t ↦ sⁿ`** on Laurent series. -/
noncomputable def dil (n : ℕ) (hn : 0 < n) : LaurentSeries K →+* LaurentSeries K :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (n : ℤ)) (dil_inj n hn) (dil_mono n hn)

lemma dil_single (n : ℕ) (hn : 0 < n) (k : ℤ) (c : K) :
    dil n hn (single k c) = single ((n : ℤ) * k) c := by
  rw [dil, embDomainRingHom_apply, embDomain_single]
  rfl

lemma dil_C (n : ℕ) (hn : 0 < n) (c : K) : dil n hn (HahnSeries.C c) = HahnSeries.C c := by
  rw [HahnSeries.C_apply, dil_single, mul_zero]

lemma dil_coeff_not (n : ℕ) (hn : 0 < n) (F : LaurentSeries K) (b : ℤ) (hb : ¬ (n : ℤ) ∣ b) :
    (dil n hn F).coeff b = 0 := by
  rw [dil, embDomainRingHom_apply]
  refine embDomain_notin_image_support ?_
  rintro ⟨a, _, ha⟩
  exact hb ⟨a, ha.symm⟩

lemma orderTop_dil (n : ℕ) (hn : 0 < n) (F : LaurentSeries K) :
    (dil n hn F).orderTop = WithTop.map (fun k : ℤ ↦ (n : ℤ) * k) F.orderTop := by
  rw [dil, embDomainRingHom_apply, orderTop_embDomain]
  rfl

end Dil

/-- Finite sums of Laurent series of non-negative order. -/
lemma orderTop_sum_nonneg {K ι : Type*} [Field K] (s : Finset ι) (F : ι → LaurentSeries K)
    (h : ∀ i ∈ s, (0 : WithTop ℤ) ≤ (F i).orderTop) : (0 : WithTop ℤ) ≤ (∑ i ∈ s, F i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))) min_orderTop_le_orderTop_add

/-- The discrete Fourier sum over the `n`-th roots of unity. -/
lemma fourier_sum {K : Type*} [Field K] {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n) (i₀ i : ℕ)
    (hi₀ : i₀ < n) (hi : i < n) :
    ∑ m ∈ Finset.range n, (ζ ^ (n - i₀ + i)) ^ m = if i = i₀ then (n : K) else 0 := by
  split_ifs with h
  · subst h
    rw [show n - i + i = n by omega, hζ.pow_eq_one]
    simp
  · have h1 : ζ ^ (n - i₀ + i) ≠ 1 := by
      intro h1
      obtain ⟨q, hq⟩ := (hζ.pow_eq_one_iff_dvd _).mp h1
      rcases q with _ | _ | q
      · omega
      · omega
      · have : 2 * n ≤ n * (q + 1 + 1) := by nlinarith
        omega
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

namespace SuperData

variable {C L K : Type*} [Field C] [Field L] [Algebra C L] [Field K] [Algebra C K]

variable (S : SuperData C L)

omit [Algebra C L] in
lemma infSub_dil (m : ℕ) (hm : 0 < m) (P : C[X]) :
    infSub (K := K) m P = dil m hm (infSub (K := K) 1 P) := by
  have h : (infSub (C := C) (K := K) m) = (dil m hm).comp (infSub 1) := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
    · rw [RingHom.comp_apply, infSub, infSub, coe_eval₂RingHom, coe_eval₂RingHom, eval₂_C, eval₂_C,
        RingHom.comp_apply, dil_C]
    · rw [RingHom.comp_apply, infSub, infSub, coe_eval₂RingHom, coe_eval₂RingHom, eval₂_X, eval₂_X,
        dil_single]
      congr 1
      push_cast
      ring
  exact congrArg (fun φ : C[X] →+* LaurentSeries K ↦ φ P) h

/-- Elements of `C(x)` expand at infinity into series in `sⁿ`. -/
lemma embXG_dil (a : C⟮S.x⟯) :
    S.embXG (infSub (K := K) S.n) (infSub_injective S.n S.hn) a =
      dil S.n S.hn (S.embXG (infSub (K := K) 1) (infSub_injective 1 one_pos) a) := by
  letI := algebraAdjoinSimple (F := C) S.x
  haveI := isFractionRing_adjoin_simple S.x S.htr
  have h : S.embXG (infSub (K := K) S.n) (infSub_injective S.n S.hn) =
      (dil S.n S.hn).comp (S.embXG (infSub (K := K) 1) (infSub_injective 1 one_pos)) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors C[X]) (RingHom.ext fun P ↦ ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, S.embXG_algebraMap,
      S.embXG_algebraMap, infSub_dil S.n S.hn]
  exact congrArg (fun φ : C⟮S.x⟯ →+* LaurentSeries K ↦ φ a) h

/-- The branch `s⁻ᵈ W(sⁿ)` of `y` at infinity. -/
noncomputable def Yg (W0 : PowerSeries K) : LaurentSeries K :=
  single (-(S.p.natDegree : ℤ)) 1 * dil S.n S.hn (ofPowerSeries ℤ K W0)

/-- The condition on `W`: `Wⁿ = rev p`. -/
def WOK (W0 : PowerSeries K) : Prop :=
  W0 ^ S.n = (((S.p.reverse.map (algebraMap C K)).comp (X ^ 1) : K[X]) : PowerSeries K)

lemma Yg_pow (W0 : PowerSeries K) (hW0 : S.WOK W0) : S.Yg W0 ^ S.n = infSub S.n S.p := by
  rw [Yg, mul_pow, single_pow, one_pow, ← map_pow, ← map_pow, hW0, infSub_dil S.n S.hn,
    infSub_eq 1 S.p, map_mul, dil_single]
  congr 1
  rw [nsmul_eq_mul]
  push_cast
  ring

lemma Yt_pow (c : K) (hc : c ^ S.n = 1) (W0 : PowerSeries K) (hW0 : S.WOK W0) :
    (HahnSeries.C c * S.Yg W0) ^ S.n = infSub S.n S.p := by
  rw [mul_pow, ← map_pow, hc, map_one, one_mul, S.Yg_pow W0 hW0]

/-- **The twisted expansion at infinity**: `x ↦ s⁻ⁿ`, `y ↦ c s⁻ᵈ W(sⁿ)` (`cⁿ = 1`). -/
noncomputable def embT (c : K) (hc : c ^ S.n = 1) (W0 : PowerSeries K) (hW0 : S.WOK W0) :
    C⟮S.x⟯⟮S.y⟯ →+* LaurentSeries K :=
  S.embG (infSub S.n) (infSub_injective S.n S.hn) (HahnSeries.C c * S.Yg W0)
    (S.Yt_pow c hc W0 hW0)

lemma orderTop_Yg (W0 : PowerSeries K) (hW0c : PowerSeries.constantCoeff W0 ≠ 0) :
    (S.Yg W0).orderTop = (-(S.p.natDegree : ℤ) : ℤ) := by
  have hu0 : ofPowerSeries ℤ K W0 ≠ 0 := by
    intro h
    have hc : (ofPowerSeries ℤ K W0).coeff 0 ≠ 0 := by
      rw [LaurentSeries.coeff_ofPS, if_pos le_rfl]; simpa using hW0c
    rw [h] at hc; exact hc rfl
  have ho : (ofPowerSeries ℤ K W0).orderTop = (0 : ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hu0, order_ofPS_unit _ hW0c]
  rw [Yg, orderTop_mul, orderTop_single one_ne_zero, orderTop_dil, ho]
  simp

lemma embT_algebraMap (c : K) (hc : c ^ S.n = 1) (W0 : PowerSeries K) (hW0 : S.WOK W0)
    (a : C⟮S.x⟯) :
    S.embT c hc W0 hW0 (algebraMap C⟮S.x⟯ C⟮S.x⟯⟮S.y⟯ a) =
      S.embXG (infSub (K := K) S.n) (infSub_injective S.n S.hn) a := by
  rw [embT, S.embG_algebraMap]

lemma embT_gen (c : K) (hc : c ^ S.n = 1) (W0 : PowerSeries K) (hW0 : S.WOK W0) :
    S.embT c hc W0 hW0 (AdjoinSimple.gen C⟮S.x⟯ S.y) = HahnSeries.C c * S.Yg W0 := by
  rw [embT, S.embG_gen]

lemma res_aux (A B D : LaurentSeries K) (a b : ℤ) (u r : K) :
    A * (single 0 u * (single a 1 * B)) * D * single b r = A * B * D * single (a + b) (u * r) := by
  have h1 : single a (1 : K) * single b r = single (a + b) r := by rw [single_mul_single, one_mul]
  have h2 : single 0 u * single (a + b) r = single (a + b) (u * r) := by
    rw [single_mul_single, zero_add]
  calc A * (single 0 u * (single a 1 * B)) * D * single b r =
      A * B * D * (single 0 u * (single a 1 * single b r)) := by ring
    _ = _ := by rw [h1, h2]

/-- **The residue at infinity of `R yʲ/p` vanishes when `n ∤ d j`** (along every twist). -/
theorem res_inf_zero (c : K) (hc : c ^ S.n = 1) (W0 : PowerSeries K) (hW0 : S.WOK W0)
    (R : C[X]) (j : ℕ) (hnd : ¬ (S.n : ℤ) ∣ (S.p.natDegree : ℤ) * j) :
    LaurentSeries.res (S.embT c hc W0 hW0 (S.polyX R * AdjoinSimple.gen C⟮S.x⟯ S.y ^ j *
      (S.polyX S.p)⁻¹) * single (-(S.n : ℤ) - 1) (-(S.n : K))) = 0 := by
  letI := algebraAdjoinSimple (F := C) S.x
  set G1 := S.embXG (infSub (K := K) 1) (infSub_injective 1 one_pos)
  have hX : ∀ P : C[X], S.embT c hc W0 hW0 (S.polyX P) =
      dil S.n S.hn (G1 (algebraMap C[X] C⟮S.x⟯ P)) := fun P ↦ by
    rw [polyX, embT_algebraMap, embXG_dil]
  rw [map_mul, map_mul, map_pow, map_inv₀, hX, hX, embT_gen, Yg, mul_pow, mul_pow, single_pow,
    one_pow, ← map_pow (dil S.n S.hn), ← map_pow, HahnSeries.C_apply, res_aux, ← map_inv₀,
    ← map_mul, ← map_mul, LaurentSeries.res]
  rw [show (-1 : ℤ) = ((S.p.natDegree : ℤ) * j + S.n) +
      (j • -(S.p.natDegree : ℤ) + (-(S.n : ℤ) - 1)) by rw [nsmul_eq_mul]; push_cast; ring,
    coeff_mul_single_add, dil_coeff_not, zero_mul]
  intro h
  apply hnd
  obtain ⟨q, hq⟩ := h
  exact ⟨q - 1, by linear_combination hq⟩

end SuperData

end Differential
