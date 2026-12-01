import RischTragerBronstein.Mixed.PellEven
import RischTragerBronstein.Mixed.PellMultiLink

/-!
# From a function with a given finite divisor to a Pell equation, with no condition at infinity

On `y² = A(x)` over `C` (`A` squarefree of any degree; `SuperData` with `n = 2`), let `U` be a
function whose orders at the finite points are `2nⱼ` at `Pⱼ = (cⱼ, βⱼ)` (`βⱼ ≠ 0`, distinct
abscissae) and `0` elsewhere. Nothing is asked at infinity: when `deg A` is even the divisor of
`U` is `∑ 2nⱼ (Pⱼ) − (∑ nⱼ − λ) ∞₊ − (∑ nⱼ + λ) ∞₋` for some `λ ∈ ℤ`, and the class of
`∞₊ − ∞₋` is one more possible non-torsion class.

**`pell_of_div`**: `U = p + q y` with `p, q ∈ C[x]` (`integral_of_regular'`), and

  `p² − A q² = κ ∏ (x − cⱼ)^{2nⱼ}`, `κ ≠ 0`, `q(cⱼ) ≠ 0`, `p(cⱼ) + q(cⱼ) βⱼ = 0` where `nⱼ > 0`,

with no bound on `deg p`, `deg q`. The proof compares the root multiplicities of the norm
`U · Ū = p² − A q²` (`Ū = p − q y`) with the orders of `U`: at a point `(α, β)`, `β ≠ 0`,
`ord U ≥ 1` iff `p(α) + q(α) β = 0` (`one_le_ordAt_wOf_iff`), so `ord_{(α, β)} Ū = 0` when
`ord_{(α, −β)} U = 0`; at a branch point `ord U = 0` forces `p(α) ≠ 0`.

**`no_div_multi_gen`**: with a certificate `PellManin.CertD A g (cⱼ)ⱼ c_{j₀}`,
`deg A ≤ 2g + 1`, no `f ≠ 0` has order `nⱼ` at `Pⱼ`, `−nⱼ` at `ιPⱼ` and `0` at the other finite
points when `n_{j₀} > 0` — `no_div_multi` without `Nat.Coprime 2 (deg A)`, the orders at
infinity free (`pell_multi_none_gen`).
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace SuperData

open Sup PellManin

section Bridge

variable {C L K : Type*} [Field C] [PerfectField C] [Field L] [Algebra C L]
variable [Field K] [Algebra C K] [IsAlgClosed K]

variable (S : SuperData C L)

omit [PerfectField C] in
lemma wOf_coeff_ge (p q : C[X]) (i : ℕ) (hi : 2 ≤ i) : (wOf p q).coeff i = 0 := by
  rw [wOf, coeff_add, coeff_C, coeff_C_mul, coeff_X, if_neg (by omega), if_neg (by omega)]
  simp

omit [PerfectField C] [IsAlgClosed K] in
lemma wOf_map (φ : C →+* K) (p q : C[X]) :
    (wOf p q).map (mapRingHom φ) = wOf (p.map φ) (q.map φ) := by
  simp [wOf]

lemma polyX_sub' (a b : C[X]) : S.polyX (a - b) = S.polyX a - S.polyX b := by
  simp [polyX]

lemma polyX_neg' (a : C[X]) : S.polyX (-a) = -S.polyX a := by
  simp [polyX]

lemma polyX_zero' : S.polyX 0 = 0 := by
  simp [polyX]

lemma elemW_wOf (hn2 : S.n = 2) (p q : C[X]) :
    S.elemW (wOf p q) = S.polyX p + S.polyX q * AdjoinSimple.gen C⟮S.x⟯ S.y := by
  have h0 : (wOf p q).coeff 0 = p := by simp [wOf]
  have h1 : (wOf p q).coeff 1 = q := by simp [wOf]
  rw [elemW, hn2, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, pow_zero, mul_one,
    pow_one]

/-- **Order at least one at a point off the branch locus = vanishing of the value.** -/
theorem one_le_ordAt_wOf_iff (hn2 : S.n = 2) (p q : C[X]) (α β : K) (hβ : β ≠ 0)
    (hβp : β ^ S.n = (S.p.map (algebraMap C K)).eval α) (h0 : S.elemW (wOf p q) ≠ 0) :
    1 ≤ S.ordAt K (S.elemW (wOf p q)) α β ↔
      (p.map (algebraMap C K)).eval α + (q.map (algebraMap C K)).eval α * β = 0 := by
  have hW : ∀ i, S.n ≤ i → (wOf p q).coeff i = 0 := fun i hi ↦ wOf_coeff_ge p q i (by omega)
  have hne : S.embXY α β hβ hβp (S.elemW (wOf p q)) ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr h0
  have hord : (1 ≤ S.ordAt K (S.elemW (wOf p q)) α β) ↔
      (((1 : ℕ) : ℤ) : WithTop ℤ) ≤ (S.embXY α β hβ hβp (S.elemW (wOf p q))).orderTop := by
    rw [S.ordAt_nb _ α β hβ hβp, ← HahnSeries.order_eq_orderTop_of_ne_zero hne,
      WithTop.coe_le_coe, Nat.cast_one]
  have h2 : β ^ 2 = (S.p.map (algebraMap C K)).eval α := by rw [← hn2]; exact hβp
  rw [hord]
  constructor
  · intro h
    have hv := S.vanish_of_orderTop_ge α β hβ hβp (wOf p q) hW 1 h
    rw [wOf_map, hn2] at hv
    exact (norm_dvd_of_vanish _ _ _ α β 1 hv).2.1 one_pos
  · intro h
    refine S.orderTop_ge_of_vanish α β hβ hβp (wOf p q) hW 1 ?_
    rw [wOf_map, hn2]
    refine ⟨Polynomial.C β, ⟨coeff_C_zero, ?_⟩, ?_⟩
    · rw [pow_one, X_dvd_iff, coeff_sub, ← Polynomial.C_pow, coeff_C_zero,
        coeff_zero_eq_eval_zero, eval_comp]
      simp only [eval_add, eval_X, eval_C, zero_add]
      rw [h2, sub_self]
    · rw [jetN_wOf, pow_one, X_dvd_iff, coeff_add, mul_coeff_zero, coeff_C_zero,
        coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_comp, eval_comp]
      simp only [eval_add, eval_X, eval_C, zero_add]
      exact h

open Classical in
/-- **A function with finite divisor `∑ 2nⱼ (Pⱼ)` is `p + q y` with
`p² − A q² = κ ∏ (x − cⱼ)^{2nⱼ}`**; no condition at infinity, no bound on the degrees. -/
theorem pell_of_div (hn2 : S.n = 2) {r : ℕ} (c β : Fin r → K) (hc : Function.Injective c)
    (hβ : ∀ j, β j ≠ 0 ∧ β j ^ 2 = (S.p.map (algebraMap C K)).eval (c j)) (n : Fin r → ℕ)
    (U : C⟮S.x⟯⟮S.y⟯) (hU : U ≠ 0)
    (hord : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K U α β' = ((∑ j, if (α, β') = (c j, β j) then 2 * n j else 0 : ℕ) : ℤ)) :
    ∃ (p q : C[X]) (κ : K), κ ≠ 0 ∧
      p.map (algebraMap C K) * p.map (algebraMap C K) -
          S.p.map (algebraMap C K) * (q.map (algebraMap C K) * q.map (algebraMap C K)) =
        Polynomial.C κ * ∏ j, (X - Polynomial.C (c j)) ^ (2 * n j) ∧
      ∀ j, 0 < n j → (q.map (algebraMap C K)).eval (c j) ≠ 0 ∧
        (p.map (algebraMap C K)).eval (c j) + (q.map (algebraMap C K)).eval (c j) * β j = 0 := by
  let _ := algebraAdjoinSimple (F := C) S.x
  have := isFractionRing_adjoin_simple S.x S.htr
  set φ := algebraMap C K with hφ
  have h2K : (2 : K) ≠ 0 := by
    have := S.hnK K
    rw [hn2] at this
    exact_mod_cast this
  have hint : S.IsIntegralS K U := fun α β' hv ↦ by
    rw [hord α β' hv]
    exact Int.natCast_nonneg _
  obtain ⟨a, ha, hpoly⟩ := S.integral_of_regular' K U hint
  choose P hP using hpoly
  set W : C[X][X] := ∑ i : Fin S.n, Polynomial.monomial (i : ℕ) (P i)
  have hWc : ∀ i : ℕ, W.coeff i = if h : i < S.n then P ⟨i, h⟩ else 0 := fun i ↦ by
    simp only [W, finsetSum_coeff, coeff_monomial]
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun b _ hb ↦ by
        rw [if_neg (fun h ↦ hb (Fin.ext h))]) (fun h ↦ absurd (Finset.mem_univ _) h), if_pos rfl]
    · exact Finset.sum_eq_zero fun b _ ↦ by rw [if_neg (fun h ↦ hi (by rw [← h]; exact b.2))]
  have haP : ∀ i, a i = algebraMap C[X] C⟮S.x⟯ (P i) := fun i ↦
    Subtype.ext (by rw [hP i, algebraMap_adjoinSimple])
  have hwW : S.elemW W = U := by
    rw [ha, elemW, ← Fin.sum_univ_eq_sum_range (fun i ↦ S.polyX (W.coeff i) *
      AdjoinSimple.gen C⟮S.x⟯ S.y ^ i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hWc, dif_pos i.2, haP]
    rfl
  set p := W.coeff 0 with hp
  set q := W.coeff 1 with hq
  have hUpq : U = S.elemW (wOf p q) := by
    rw [← hwW, S.elemW_wOf hn2, elemW, hn2, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, mul_one, pow_one]
  have hU' : S.elemW (wOf p q) ≠ 0 := by rw [← hUpq]; exact hU
  have hUe : U = S.polyX p + S.polyX q * AdjoinSimple.gen C⟮S.x⟯ S.y := by
    rw [hUpq, S.elemW_wOf hn2]
  set Ub := S.elemW (wOf p (-q)) with hUb
  have hUbe : Ub = S.polyX p - S.polyX q * AdjoinSimple.gen C⟮S.x⟯ S.y := by
    rw [hUb, S.elemW_wOf hn2, S.polyX_neg']
    ring
  have hg2 : AdjoinSimple.gen C⟮S.x⟯ S.y ^ 2 = S.polyX S.p := Subtype.ext (by
    have := S.hy
    rw [hn2] at this
    rw [S.polyX_coe, ← this]
    rfl)
  set Nc : C[X] := p * p - S.p * (q * q) with hNc
  have hprod : U * Ub = S.polyX Nc := by
    rw [hUe, hUbe, hNc, S.polyX_sub', S.polyX_mul, S.polyX_mul, S.polyX_mul]
    linear_combination (-(S.polyX q * S.polyX q)) * hg2
  have hUb0 : Ub ≠ 0 := by
    refine S.elemW_ne_zero (wOf p (-q)) (fun h ↦ ?_) fun i hi ↦ wOf_coeff_ge p (-q) i (by omega)
    have h0 : p = 0 := by simpa [wOf] using congrArg (fun w : C[X][X] ↦ w.coeff 0) h
    have h1 : q = 0 := by simpa [wOf] using congrArg (fun w : C[X][X] ↦ w.coeff 1) h
    apply hU
    rw [hUe, h0, h1, S.polyX_zero']
    ring
  have hNc0 : Nc ≠ 0 := fun h ↦ (mul_ne_zero hU hUb0) (by rw [hprod, h, S.polyX_zero'])
  set N : K[X] := p.map φ * p.map φ - S.p.map φ * (q.map φ * q.map φ) with hN
  have hNmap : Nc.map φ = N := by
    rw [hNc, hN, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul]
  have hN0 : N ≠ 0 := by
    rw [← hNmap]
    exact fun h ↦ hNc0 ((Polynomial.map_eq_zero φ).mp h)
  have hneg : ∀ α β' : K, β' ^ S.n = (S.p.map φ).eval α → (-β') ^ S.n = (S.p.map φ).eval α :=
    fun α β' hv ↦ by
      rw [hn2] at hv ⊢
      rw [neg_sq]
      exact hv
  -- the orders of `U`
  have hno : ∀ α β' : K, (∀ j, (α, β') ≠ (c j, β j)) → β' ^ S.n = (S.p.map φ).eval α →
      S.ordAt K U α β' = 0 := fun α β' hne hv ↦ by
    rw [hord α β' hv, Finset.sum_eq_zero fun j _ ↦ if_neg (hne j)]
    rfl
  have hvj : ∀ j, β j ^ S.n = (S.p.map φ).eval (c j) := fun j ↦ by rw [hn2]; exact (hβ j).2
  have hUj : ∀ j, S.ordAt K U (c j) (β j) = ((2 * n j : ℕ) : ℤ) := fun j ↦ by
    rw [hord _ _ (hvj j), Finset.sum_eq_single j]
    · rw [if_pos rfl]
    · intro i _ hij
      exact if_neg fun h ↦ hij (hc (congrArg Prod.fst h)).symm
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hnm : ∀ j i, (c j, -β j) ≠ (c i, β i) := fun j i h ↦ by
    have h1 := hc (congrArg Prod.fst h)
    subst h1
    have h3 : -β j = β j := congrArg Prod.snd h
    have h4 : (2 : K) * β j = 0 := by linear_combination -h3
    exact (hβ j).1 ((mul_eq_zero.mp h4).resolve_left h2K)
  -- order `0` of `U` gives a non-zero value
  have hval : ∀ α β' : K, β' ≠ 0 → β' ^ S.n = (S.p.map φ).eval α → S.ordAt K U α β' = 0 →
      (p.map φ).eval α + (q.map φ).eval α * β' ≠ 0 := fun α β' hb hv h0 h ↦ by
    have := (S.one_le_ordAt_wOf_iff hn2 p q α β' hb hv hU').mpr h
    rw [← hUpq, h0] at this
    omega
  -- a non-zero value of the conjugate gives order `0` of the conjugate
  have hvalb : ∀ α β' : K, β' ≠ 0 → β' ^ S.n = (S.p.map φ).eval α →
      (p.map φ).eval α - (q.map φ).eval α * β' ≠ 0 → S.ordAt K Ub α β' = 0 := by
    intro α β' hb hv h
    have h1 : 0 ≤ S.ordAt K Ub α β' := S.elemW_integral (K := K) (wOf p (-q)) α β' hv
    by_contra hne
    have h3 : 1 ≤ S.ordAt K Ub α β' := by omega
    have h4 := (S.one_le_ordAt_wOf_iff hn2 p (-q) α β' hb hv hUb0).mp h3
    apply h
    rw [Polynomial.map_neg, eval_neg] at h4
    linear_combination h4
  -- the multiplicities of the norm at the `cⱼ`
  have claim1 : ∀ j, N.rootMultiplicity (c j) = 2 * n j := fun j ↦ by
    have h1 := S.ordAt_polyX (K := K) Nc hNc0 (c j) (β j) (hvj j)
    rw [if_neg (hβ j).1, one_mul, hNmap, ← hprod, S.ordAt_mul (hvj j) hU hUb0] at h1
    have h3 : S.ordAt K Ub (c j) (β j) = 0 := hvalb _ _ (hβ j).1 (hvj j) (by
      have h4 := hval (c j) (-β j) (neg_ne_zero.mpr (hβ j).1) (hneg _ _ (hvj j))
        (hno _ _ (hnm j) (hneg _ _ (hvj j)))
      intro h5
      apply h4
      linear_combination h5)
    rw [hUj j, h3, add_zero] at h1
    exact_mod_cast h1.symm
  -- no other root
  have claim2 : ∀ α : K, (∀ j, α ≠ c j) → N.eval α ≠ 0 := by
    intro α hα
    have hno' : ∀ β' : K, ∀ j, (α, β') ≠ (c j, β j) := fun β' j h ↦ hα j (congrArg Prod.fst h)
    by_cases hA : (S.p.map φ).eval α = 0
    · have hv : (0 : K) ^ S.n = (S.p.map φ).eval α := by rw [hA, zero_pow S.hn.ne']
      have hU0 := hno α 0 (hno' 0) hv
      have hpα : (p.map φ).eval α ≠ 0 := by
        intro hp0
        obtain ⟨ψ, hψ⟩ := S.ordAt_hom α 0 hv
        have h1 : (1 : ℤ) ≤ (ψ (S.elemW (wOf p q))).order := by
          refine le_order_hom_sum ψ _ _ 1 (fun i _ hti ↦ ?_) hU'
          have hP : (wOf p q).coeff i ≠ 0 := fun h ↦ hti (by
            rw [h, polyX, map_zero, map_zero, zero_mul])
          have hg0 : AdjoinSimple.gen C⟮S.x⟯ S.y ≠ 0 := fun h ↦
            S.y_ne_zero (congrArg Subtype.val h)
          rw [← hψ, S.ordAt_mul hv (S.polyX_ne_zero hP) (pow_ne_zero _ hg0), S.ordAt_pow hv,
            S.ordAt_polyX _ hP α 0 hv, S.ordAt_gen α 0 hv, if_pos rfl, if_pos rfl]
          have hn1 : (1 : ℤ) ≤ S.n := by exact_mod_cast S.hn
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · have hc0 : (wOf p q).coeff 0 = p := by simp [wOf]
            rw [hc0] at hP ⊢
            have hr : 0 < (p.map φ).rootMultiplicity α :=
              (rootMultiplicity_pos (fun h ↦ hP ((Polynomial.map_eq_zero φ).mp h))).mpr hp0
            have hr' : (1 : ℤ) ≤ ((p.map φ).rootMultiplicity α : ℤ) := by exact_mod_cast hr
            nlinarith
          · have hr' : (0 : ℤ) ≤ (((wOf p q).coeff i).map φ).rootMultiplicity α :=
              Int.natCast_nonneg _
            have hi1 : (1 : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi0
            nlinarith
        rw [← hψ, ← hUpq, hU0] at h1
        omega
      intro hNα
      apply hpα
      rw [hN, eval_sub, eval_mul, eval_mul, hA, zero_mul, sub_zero] at hNα
      exact mul_self_eq_zero.mp hNα
    · obtain ⟨β', hb'⟩ := IsAlgClosed.exists_pow_nat_eq ((S.p.map φ).eval α) (n := 2) two_pos
      have hb0 : β' ≠ 0 := fun h ↦ hA (by rw [← hb', h]; simp)
      have hv : β' ^ S.n = (S.p.map φ).eval α := by rw [hn2]; exact hb'
      have h1 := hval α β' hb0 hv (hno α β' (hno' β') hv)
      have h2 := hval α (-β') (neg_ne_zero.mpr hb0) (hneg _ _ hv)
        (hno α (-β') (hno' _) (hneg _ _ hv))
      intro hNα
      have h3 : ((p.map φ).eval α + (q.map φ).eval α * β') *
          ((p.map φ).eval α + (q.map φ).eval α * -β') = 0 := by
        rw [hN, eval_sub, eval_mul, eval_mul, eval_mul, ← hb'] at hNα
        linear_combination hNα
      exact (mul_eq_zero.mp h3).elim h1 h2
  -- the norm is `κ ∏ (X − cⱼ)^{2nⱼ}`
  have hdv : ∀ j, (X - Polynomial.C (c j)) ^ (2 * n j) ∣ N := fun j ↦
    (le_rootMultiplicity_iff hN0).mp (claim1 j).ge
  obtain ⟨⟨R, hR⟩, -⟩ := prod_pow_dvd c hc (fun j ↦ 2 * n j) N hN0 hdv
  have hR0 : R ≠ 0 := fun h0 ↦ hN0 (by rw [hR, h0, mul_zero])
  have hRdeg : R.degree = 0 := by
    by_contra hd
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root R hd
    obtain ⟨R', hR'⟩ := dvd_iff_isRoot.mpr hα
    by_cases hj : ∃ j, α = c j
    · obtain ⟨j, rfl⟩ := hj
      have h1 : (X - Polynomial.C (c j)) ^ (2 * n j + 1) ∣ N := by
        obtain ⟨E', hE'⟩ := Finset.dvd_prod_of_mem
          (fun j ↦ (X - Polynomial.C (c j)) ^ (2 * n j)) (Finset.mem_univ j)
        rw [hR, hE', hR', pow_succ]
        exact ⟨E' * R', by ring⟩
      have := (le_rootMultiplicity_iff hN0).mpr h1
      rw [claim1 j] at this
      omega
    · push Not at hj
      apply claim2 α hj
      rw [hR, eval_mul, hα.eq_zero, mul_zero]
  obtain ⟨κ, hκ⟩ : ∃ κ : K, R = Polynomial.C κ := ⟨_, eq_C_of_degree_eq_zero hRdeg⟩
  refine ⟨p, q, κ, fun h0 ↦ hR0 (by rw [hκ, h0, C_0]), by rw [← hN, hR, hκ, mul_comm],
    fun j hj ↦ ?_⟩
  have hU1 : 1 ≤ S.ordAt K (S.elemW (wOf p q)) (c j) (β j) := by
    rw [← hUpq, hUj j]
    exact_mod_cast (by omega : 1 ≤ 2 * n j)
  have hsum := (S.one_le_ordAt_wOf_iff hn2 p q _ _ (hβ j).1 (hvj j) hU').mp hU1
  refine ⟨fun hq0 ↦ ?_, hsum⟩
  have hp0 : (p.map φ).eval (c j) = 0 := by
    rw [hq0, zero_mul, add_zero] at hsum
    exact hsum
  exact hval (c j) (-β j) (neg_ne_zero.mpr (hβ j).1) (hneg _ _ (hvj j))
    (hno _ _ (hnm j) (hneg _ _ (hvj j))) (by rw [hp0, hq0]; ring)

end Bridge

section NoDiv

variable {C L K : Type*} [Field C] [PerfectField C] [CharZero C] [Differential C] [Field L]
  [Algebra C L]
variable [Field K] [CharZero K] [Differential K] [Algebra C K] [IsAlgClosed K]

variable (S : SuperData C L)

open Classical in
/-- **No function with finite divisor `∑ⱼ nⱼ (Pⱼ − ιPⱼ)`, `n_{j₀} > 0`**, whatever its orders
at infinity, from the Manin certificate with `diff` steps: any degree of `A` at most `2g + 1`. -/
theorem no_div_multi_gen (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (hn2 : S.n = 2) (g : ℕ) (hg : S.p.natDegree ≤ 2 * g + 1) {r : ℕ} (c : Fin r → C)
    (β : Fin r → K) (hc : Function.Injective c)
    (hβ : ∀ j, β j ≠ 0 ∧ β j ^ 2 = (S.p.map (algebraMap C K)).eval (algebraMap C K (c j)))
    (n : Fin r → ℕ) (j₀ : Fin r) (hn : 0 < n j₀)
    (hcert : PellManin.CertD S.p g (List.ofFn c) (c j₀))
    (f : IntermediateField.adjoin (IntermediateField.adjoin C {S.x}) {S.y}) (hf : f ≠ 0)
    (hdiv : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K f α β' = ∑ j, (n j : ℤ) * (if (α, β') = (algebraMap C K (c j), β j) then 1
          else if (α, β') = (algebraMap C K (c j), -β j) then -1 else 0)) : False := by
  have hneg : ∀ b : K, b ≠ 0 → b ≠ -b := fun b hb h ↦ hb (by
    have h2 : (2 : K) * b = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hX : ∀ j, S.polyX (X - Polynomial.C (c j)) ≠ 0 := fun j ↦
    S.polyX_ne_zero (X_sub_C_ne_zero (c j))
  set U := f * ∏ j, S.polyX (X - Polynomial.C (c j)) ^ n j with hU
  have hP0 : ∏ j, S.polyX (X - Polynomial.C (c j)) ^ n j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hX j)
  have hU0 : U ≠ 0 := mul_ne_zero hf hP0
  have hord : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K U α β' =
        ((∑ j, if (α, β') = (algebraMap C K (c j), β j) then 2 * n j else 0 : ℕ) : ℤ) := by
    intro α β' hv
    rw [hU, S.ordAt_mul hv hf hP0, S.ordAt_prod hv _ _ (fun j _ ↦ pow_ne_zero _ (hX j)),
      hdiv α β' hv, ← Finset.sum_add_distrib, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [S.ordAt_pow hv, S.ordAt_X_sub (c j) α β' hv, hn2]
    by_cases h1 : α = algebraMap C K (c j)
    · subst h1
      have hsq : β' ^ 2 = β j ^ 2 := by rw [(hβ j).2, ← hn2]; exact hv
      have hb0 : β' ≠ 0 := fun h0 ↦ (hβ j).1 (by
        rw [h0, zero_pow two_ne_zero] at hsq
        exact pow_eq_zero_iff two_ne_zero |>.mp hsq.symm)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · simp [hb0]
        ring
      · have h3 : -β j ≠ β j := fun h ↦ hneg (β j) (hβ j).1 h.symm
        simp [h3, (hβ j).1]
    · have h2 : ∀ b : K, (α, β') ≠ (algebraMap C K (c j), b) := fun b h ↦ h1 (congrArg Prod.fst h)
      simp [h1, h2]
  obtain ⟨p, q, κ, hκ, hpell, hpts⟩ := S.pell_of_div (K := K) hn2
    (fun j ↦ algebraMap C K (c j)) β (fun i j hij ↦ hc ((algebraMap C K).injective hij)) hβ n
    U hU0 hord
  have := PellManin.pell_multi_none_gen hK S.p (p.map (algebraMap C K)) (q.map (algebraMap C K))
    g κ c β n hκ hg hc hpell (fun j hj ↦ (hpts j hj).1) (fun j hj ↦ (hpts j hj).2) j₀ (hβ j₀).1
    hcert
  omega

end NoDiv

end SuperData

end Differential
