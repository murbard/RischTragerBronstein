import RischTragerBronstein.Algebraic.SuperGcdInf

/-!
# Residue-free Liouville forms are exact, for any `gcd(n, deg p)`

`super_second_kind` (`Algebraic/SuperSecondKind.lean`) needs `gcd(n, deg p) = 1`: a single place
at infinity, so that an element without zeros and poles at the finite points is a constant. With
`g = gcd(n, d) > 1` places at infinity there are units (on `y⁶ = x⁴ + 2`, `x² + y³` has no finite
zeros or poles), and the residues at infinity must be used as well.

* `const_of_ord_gen`: an element with order `0` at every finite point and order `≥ 0` along every
  twisted expansion at infinity (`embT (ζᵐ)`, `ζ` a primitive `n`-th root of unity) is a constant:
  the components `aᵢ yⁱ` are recovered by a Fourier sum over the twists, and each has order
  `−n deg aᵢ − d i` there.
* **`super_second_kind_gen`**: if `f = v′ + ∑ cᵢ uᵢ′/uᵢ` on `C⟮x⟯⟮y⟯` and `f dx` has no residue at
  any finite point nor along any twisted expansion at infinity, then `f = v′`.
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField HahnSeries

namespace Differential

namespace SuperData

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Field K] [CharZero K] [Algebra C K] [IsAlgClosed K]

variable (S : SuperData C L)

omit [CharZero K] [IsAlgClosed K] [CharZero C] [CharZero L] in
lemma orderTop_pow' (F : LaurentSeries K) (k : ℕ) : (F ^ k).orderTop = k • F.orderTop := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, orderTop_mul, ih, succ_nsmul]

lemma pow_root_one {ζ : K} (hζ : IsPrimitiveRoot ζ S.n) (m : ℕ) : (ζ ^ m) ^ S.n = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-- **No zeros and poles at the finite points, no pole along the twisted expansions at infinity
⇒ constant.** -/
theorem const_of_ord_gen {ζ : K} (hζ : IsPrimitiveRoot ζ S.n) (W0 : PowerSeries K)
    (hW0 : S.WOK W0) (hW0c : PowerSeries.constantCoeff W0 ≠ 0) (w : C⟮S.x⟯⟮S.y⟯) (hw : w ≠ 0)
    (h0 : ∀ α β : K, β ^ S.n = (S.p.map (algebraMap C K)).eval α → S.ordAt K w α β = 0)
    (hinf : ∀ m < S.n, (0 : WithTop ℤ) ≤
      (S.embT (ζ ^ m) (S.pow_root_one hζ m) W0 hW0 w).orderTop) :
    ∃ c : C, (w : L) = algebraMap C L c := by
  classical
  letI := algebraAdjoinSimple (F := C) S.x
  have hint : S.IsIntegralS K w := fun α β hv ↦ (h0 α β hv).symm ▸ le_rfl
  obtain ⟨a, ha, hpoly⟩ := S.integral_of_regular' K w hint
  set G := S.embXG (infSub (K := K) S.n) (infSub_injective S.n S.hn)
  set Y := S.Yg W0
  -- the twisted expansions of `w`
  have hexp : ∀ m, S.embT (ζ ^ m) (S.pow_root_one hζ m) W0 hW0 w =
      ∑ i : Fin S.n, G (a i) * HahnSeries.C ((ζ ^ m) ^ (i : ℕ)) * Y ^ (i : ℕ) := fun m ↦ by
    rw [ha, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, map_pow, embT_algebraMap, embT_gen, mul_pow]
    rw [show S.Yg W0 = Y from rfl]
    ring
  -- the Fourier sum isolates one component
  have hfour : ∀ i₀ : Fin S.n,
      ∑ m ∈ Finset.range S.n, HahnSeries.C ((ζ ^ (S.n - (i₀ : ℕ))) ^ m) *
        S.embT (ζ ^ m) (S.pow_root_one hζ m) W0 hW0 w =
      HahnSeries.C (S.n : K) * (G (a i₀) * Y ^ (i₀ : ℕ)) := by
    intro i₀
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin S.n, ∑ m ∈ Finset.range S.n,
        HahnSeries.C ((ζ ^ (S.n - (i₀ : ℕ))) ^ m) *
          (G (a i) * HahnSeries.C ((ζ ^ m) ^ (i : ℕ)) * Y ^ (i : ℕ)) =
        HahnSeries.C (if (i : ℕ) = i₀ then (S.n : K) else 0) * (G (a i) * Y ^ (i : ℕ)) := by
      intro i
      rw [← fourier_sum hζ i₀ i i₀.2 i.2, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show (ζ ^ (S.n - (i₀ : ℕ) + i)) ^ m = (ζ ^ (S.n - (i₀ : ℕ))) ^ m * (ζ ^ m) ^ (i : ℕ) by
        rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (i : ℕ) m], map_mul]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_eq_single i₀]
    · rw [if_pos rfl]
    · intro i _ hi
      rw [if_neg (fun h ↦ hi (Fin.ext h)), map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- every component has order `≥ 0`
  have hY0 : Y ≠ 0 := fun h0 ↦ by
    have := S.orderTop_Yg W0 hW0c
    rw [show S.Yg W0 = Y from rfl, h0, HahnSeries.orderTop_zero] at this
    exact WithTop.top_ne_coe this
  have hcomp : ∀ i₀ : Fin S.n, (0 : WithTop ℤ) ≤ (G (a i₀) * Y ^ (i₀ : ℕ)).orderTop := by
    intro i₀
    have h1 := hfour i₀
    have h2 : (0 : WithTop ℤ) ≤ (HahnSeries.C (S.n : K) * (G (a i₀) * Y ^ (i₀ : ℕ))).orderTop := by
      rw [← h1]
      refine orderTop_sum_nonneg _ _ fun m hm ↦ ?_
      rw [orderTop_mul]
      exact add_nonneg (le_trans (le_of_eq (by simp)) HahnSeries.orderTop_single_le)
        (hinf m (Finset.mem_range.mp hm))
    rw [orderTop_mul, HahnSeries.C_apply, orderTop_single (S.hnK K), WithTop.coe_zero, zero_add]
      at h2
    exact h2
  have hai : ∀ i : Fin S.n, a i ≠ 0 → (i : ℕ) = 0 ∧ ∃ c : C, (a i : L) = algebraMap C L c := by
    intro i hi
    obtain ⟨P, hP⟩ := hpoly i
    have haP : a i = algebraMap C[X] C⟮S.x⟯ P := Subtype.ext (by rw [hP, algebraMap_adjoinSimple])
    have hP0 : P ≠ 0 := fun h ↦ hi (by rw [haP, h, map_zero])
    have h3 := hcomp i
    rw [haP, show G (algebraMap C[X] C⟮S.x⟯ P) = infSub S.n P from S.embXG_algebraMap _ _ P,
      orderTop_mul, orderTop_pow', show Y = S.Yg W0 from rfl, S.orderTop_Yg W0 hW0c,
      ← HahnSeries.order_eq_orderTop_of_ne_zero (infSub_ne_zero S.n S.hn P hP0),
      order_infSub S.n S.hn P hP0] at h3
    have h4 : (0 : ℤ) ≤ -(S.n * P.natDegree : ℤ) + (i : ℕ) • (-(S.p.natDegree : ℤ)) := by
      rw [← WithTop.coe_nsmul, ← WithTop.coe_add] at h3
      exact_mod_cast h3
    rw [nsmul_eq_mul] at h4
    have hdp : 0 < S.p.natDegree := S.hp
    have hn := S.hn
    have h1 : (S.n : ℤ) * P.natDegree + S.p.natDegree * (i : ℕ) ≤ 0 := by push_cast at h4; linarith
    have h2 : P.natDegree = 0 := by
      by_contra h
      have : 0 < (S.n : ℤ) * P.natDegree := by positivity
      have : (0 : ℤ) ≤ S.p.natDegree * (i : ℕ) := by positivity
      linarith
    have h3 : (i : ℕ) = 0 := by
      by_contra h
      have : 0 < (S.p.natDegree : ℤ) * (i : ℕ) := by positivity
      have : (0 : ℤ) ≤ S.n * P.natDegree := by positivity
      linarith
    refine ⟨h3, P.coeff 0, ?_⟩
    rw [hP, eq_C_of_natDegree_eq_zero h2, aeval_C, coeff_C_zero]
  refine ⟨if h : a ⟨0, S.hn⟩ = 0 then 0 else Classical.choose (hai _ h).2, ?_⟩
  rw [ha, Finset.sum_eq_single ⟨0, S.hn⟩ (fun i _ hi ↦ by
      by_cases hai0 : a i = 0
      · rw [hai0, map_zero, zero_mul]
      · exact absurd (Fin.ext (hai i hai0).1) hi)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  split_ifs with h
  · simp [h]
  · simp only [pow_zero, mul_one]
    exact Classical.choose_spec (hai _ h).2

variable [Differential C] [Differential L] [DifferentialAlgebra C L]

/-- **Residues of a Liouville form along a twisted expansion at infinity.** -/
theorem res_liouville_embT (hC : ∀ c : C, c′ = 0) (hx : S.x′ = 1) (c : K) (hc : c ^ S.n = 1)
    (W0 : PowerSeries K) (hW0 : S.WOK W0)
    {ι : Type*} (s : Finset ι) (cs : ι → C)
    (u : ι → L) (hu : ∀ i, u i ∈ C⟮S.x⟯⟮S.y⟯) (hu0 : ∀ i, u i ≠ 0)
    (v f : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯) (hf : f ∈ C⟮S.x⟯⟮S.y⟯)
    (heq : f = v′ + ∑ i ∈ s, algebraMap C L (cs i) * ((u i)′ / u i)) :
    LaurentSeries.res (S.embT c hc W0 hW0 ⟨f, hf⟩ * single (-(S.n : ℤ) - 1) (-(S.n : K))) =
      ∑ i ∈ s, algebraMap C K (cs i) * ((S.embT c hc W0 hW0 ⟨u i, hu i⟩).order : K) := by
  have hX : LaurentSeries.derivation (single (-(S.n : ℤ)) (1 : K)) ≠ 0 := by
    rw [derivation_infX]
    exact HahnSeries.single_ne_zero (neg_ne_zero.mpr (by exact_mod_cast S.hn.ne'))
  rw [← derivation_infX]
  exact S.res_liouvilleG _ hX (infSub S.n) (infSub_injective S.n S.hn)
    (fun P ↦ by rw [infSub_eq_subst]) hC hx _ _ s cs u hu hu0 v f hv hf heq

/-- **Residue-free Liouville forms are exact**, for any `gcd(n, deg p)`: the residues at
infinity are taken along the twisted expansions. -/
theorem super_second_kind_gen (hC : ∀ c : C, c′ = 0) (hx : S.x′ = 1)
    (hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L))
    {ζ : K} (hζ : IsPrimitiveRoot ζ S.n) (W0 : PowerSeries K)
    (hW0 : S.WOK W0) (hW0c : PowerSeries.constantCoeff W0 ≠ 0)
    (f v : L) (hf : f ∈ C⟮S.x⟯⟮S.y⟯)
    (hv : v ∈ C⟮S.x⟯⟮S.y⟯) {ι : Type*} [DecidableEq ι] (s : Finset ι) (c u : ι → L)
    (hc : ∀ i ∈ s, (c i)′ = 0) (hu : ∀ i ∈ s, u i ≠ 0 ∧ u i ∈ C⟮S.x⟯⟮S.y⟯)
    (heq : f = v′ + ∑ i ∈ s, c i * logDeriv (u i))
    (hnb : ∀ (α β : K) (hβ : β ≠ 0) (hβp : β ^ S.n = (S.p.map (algebraMap C K)).eval α),
      LaurentSeries.res (S.embXY α β hβ hβp ⟨f, hf⟩) = 0)
    (hbr : ∀ (e γ : K) (he : (S.p.map (algebraMap C K)).eval e = 0) (hγ : γ ≠ 0)
      (hγp : γ ^ S.n = (Polynomial.derivative (S.p.map (algebraMap C K))).eval e),
      LaurentSeries.res (S.embB e γ he hγ hγp ⟨f, hf⟩ * single ((S.n : ℤ) - 1) (S.n : K)) = 0)
    (hinf : ∀ m < S.n, LaurentSeries.res (S.embT (ζ ^ m) (S.pow_root_one hζ m) W0 hW0 ⟨f, hf⟩ *
      single (-(S.n : ℤ) - 1) (-(S.n : K))) = 0) :
    f = v′ := by
  obtain ⟨k, d, w, ⟨hd, hw, hind⟩, hsum⟩ := logSum_qindep (C⟮S.x⟯⟮S.y⟯).toSubfield s c u hc
    (fun i hi ↦ ⟨(hu i hi).1, (hu i hi).2⟩)
  have hdC : ∀ j, ∃ dc : C, j < k → d j = algebraMap C L dc := fun j ↦ by
    by_cases hj : j < k
    · obtain ⟨dc, hdc⟩ := hconst (d j) (hd j hj)
      exact ⟨dc, fun _ ↦ hdc.symm⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose dc hdc using hdC
  set w' : ℕ → L := fun j ↦ if j < k then w j else 1
  have hw' : ∀ j, w' j ≠ 0 ∧ w' j ∈ C⟮S.x⟯⟮S.y⟯ := fun j ↦ by
    by_cases hj : j < k
    · simp only [w', if_pos hj]; exact hw j hj
    · simp only [w', if_neg hj]; exact ⟨one_ne_zero, one_mem _⟩
  have heq' : f = v′ + ∑ j ∈ Finset.range k, algebraMap C L (dc j) * ((w' j)′ / w' j) := by
    rw [heq, hsum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    simp only [w', if_pos hj', hdc j hj']
    rfl
  have key : ∀ (ordj : ℕ → ℤ), ∑ j ∈ Finset.range k, algebraMap C K (dc j) * (ordj j : K) = 0 →
      ∀ j < k, ordj j = 0 := by
    intro ordj h j hj
    have h1 : algebraMap C K (∑ j ∈ Finset.range k, dc j * (ordj j : C)) = 0 := by
      rw [map_sum]; simpa using h
    have h2 : ∑ j ∈ Finset.range k, ((ordj j : ℚ) : L) * d j = 0 := by
      have h3 := congrArg (algebraMap C L)
        ((map_eq_zero_iff _ (algebraMap C K).injective).mp h1)
      rw [map_sum, map_zero] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hdc j (Finset.mem_range.mp hj), map_mul, map_intCast]
      push_cast; ring
    exact_mod_cast hind (fun j ↦ (ordj j : ℚ)) h2 j hj
  -- every `wⱼ` has order `0` at every finite point
  have hzero : ∀ j < k, ∀ α β : K, β ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K ⟨w' j, (hw' j).2⟩ α β = 0 := by
    intro j hj α β hvp
    by_cases hβ : β = 0
    · subst hβ
      have he : (S.p.map (algebraMap C K)).eval α = 0 := by rw [← hvp, zero_pow S.hn.ne']
      obtain ⟨γ, hγ, hγp⟩ := S.exists_gamma α he
      have hr := S.res_liouville_branch hC hx α γ he hγ hγp (Finset.range k) dc w'
        (fun j ↦ (hw' j).2) (fun j ↦ (hw' j).1) v f hv hf heq'
      rw [hbr α γ he hγ hγp, eq_comm] at hr
      rw [S.ordAt_br _ α γ he hγ hγp]
      exact key _ hr j hj
    · have hr := S.res_liouville hC hx α β hβ hvp (Finset.range k) dc w'
        (fun j ↦ (hw' j).2) (fun j ↦ (hw' j).1) v f hv hf heq'
      rw [hnb α β hβ hvp, eq_comm] at hr
      rw [S.ordAt_nb _ α β hβ hvp]
      exact key _ hr j hj
  -- and order `0` along every twisted expansion at infinity
  have hzinf : ∀ j < k, ∀ m < S.n, (0 : WithTop ℤ) ≤
      (S.embT (ζ ^ m) (S.pow_root_one hζ m) W0 hW0 ⟨w' j, (hw' j).2⟩).orderTop := by
    intro j hj m hm
    have hr := S.res_liouville_embT hC hx (ζ ^ m) (S.pow_root_one hζ m) W0 hW0 (Finset.range k) dc
      w' (fun j ↦ (hw' j).2) (fun j ↦ (hw' j).1) v f hv hf heq'
    rw [hinf m hm, eq_comm] at hr
    have h0 := key _ hr j hj
    have hne : S.embT (ζ ^ m) (S.pow_root_one hζ m) W0 hW0 ⟨w' j, (hw' j).2⟩ ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective _)).mpr (fun h ↦ (hw' j).1 (congrArg Subtype.val h))
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne, h0]
    rfl
  -- hence every `wⱼ` is a constant and the logarithmic part vanishes
  rw [heq', add_eq_left]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  obtain ⟨cj, hcj⟩ := S.const_of_ord_gen hζ W0 hW0 hW0c ⟨w' j, (hw' j).2⟩
    (fun h ↦ (hw' j).1 (congrArg Subtype.val h)) (hzero j hj') (hzinf j hj')
  rw [show w' j = algebraMap C L cj from hcj, deriv_algebraMap, hC, map_zero, zero_div, mul_zero]

end SuperData

end Differential
