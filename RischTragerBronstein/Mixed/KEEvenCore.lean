import RischTragerBronstein.Mixed.KELiouville
import RischTragerBronstein.Mixed.PellEvenLink

/-!
# `b(x) y`, `y² = p(x)` of any degree over an exponential, no pole: the logarithmic part

`KELiouville` treats `deg p` odd: a function without zeros and poles over `x ≠ 0` has the
divisor `r P₊ + s P₋ − (r + s) ∞`, and one class (`P₊ − ∞`) decides. For `deg p` even there are
two places at infinity, the orders there are free, and the functions without zeros and poles
over `x ≠ 0` form a group of rank at most `3` modulo constants (`x`, a function with divisor
`P₊ − P₋ + …`, a Pell unit).

* `pell_of_div_eq`: `pell_of_div` (`PellEvenLink`) with the function itself in the conclusion,
  `U = p(x) + q(x) y`.
* `LogsIn K W`: every function of `C(x, y)` without zeros and poles over `x ≠ 0` has its
  logarithmic derivative in `C + ∑ ℚ · Wⱼ′/Wⱼ`.
* **`ke_liouville_logs`**: under `LogsIn` for `Wⱼ = W₀ⱼ + W₁ⱼ y`, a Liouville form of a
  pole-free `b y` gives `b y = (a y)′ + ∑ eⱼ Bⱼ y`, `a ∈ C(x)`, `eⱼ` constants, `Bⱼ y` the
  odd part of `Wⱼ′/Wⱼ` (`logDeriv_ab`). No hypothesis on the degree of `p`.
-/

open Polynomial IntermediateField HahnSeries LaurentSeries Classical

set_option linter.unusedSectionVars false

namespace Differential

namespace SuperData

open Sup PellManin

section Bridge

variable {C L K : Type*} [Field C] [PerfectField C] [Field L] [Algebra C L]
variable [Field K] [Algebra C K] [IsAlgClosed K]

variable (S : SuperData C L)

/-- **`pell_of_div` with the function**: a function with finite divisor `∑ 2nⱼ (Pⱼ)` is
`p(x) + q(x) y` with `p² − A q² = κ ∏ (x − cⱼ)^{2nⱼ}`. -/
theorem pell_of_div_eq (hn2 : S.n = 2) {r : ℕ} (c β : Fin r → K) (hc : Function.Injective c)
    (hβ : ∀ j, β j ≠ 0 ∧ β j ^ 2 = (S.p.map (algebraMap C K)).eval (c j)) (n : Fin r → ℕ)
    (U : C⟮S.x⟯⟮S.y⟯) (hU : U ≠ 0)
    (hord : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K U α β' = ((∑ j, if (α, β') = (c j, β j) then 2 * n j else 0 : ℕ) : ℤ)) :
    ∃ (p q : C[X]) (κ : K), κ ≠ 0 ∧
      U = S.polyX p + S.polyX q * AdjoinSimple.gen C⟮S.x⟯ S.y ∧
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
  refine ⟨p, q, κ, fun h0 ↦ hR0 (by rw [hκ, h0, C_0]), hUe, by rw [← hN, hR, hκ, mul_comm],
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

section Logs

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable [Field K] [CharZero K] [Algebra C K] [Differential K] [IsAlgClosed K]
variable (S : SuperData C L)

/-- Every function without zeros and poles over `x ≠ 0` has its logarithmic derivative in
`C + ∑ ℚ · Wⱼ′/Wⱼ`. -/
def LogsIn (K : Type*) [Field K] [Algebra C K] [IsAlgClosed K] {k : ℕ} (W : Fin k → L) : Prop :=
  ∀ z : C⟮S.x⟯⟮S.y⟯, z ≠ 0 →
    (∀ α β : K, β ^ S.n = (S.p.map (algebraMap C K)).eval α → α ≠ 0 → S.ordAt K z α β = 0) →
    ∃ (ℓ : C) (e : Fin k → ℚ),
      logDeriv (z : L) = algebraMap C L ℓ + ∑ j, (e j : L) * logDeriv (W j)

/-- **A Liouville form of a pole-free `b y` is `(a y)′ + ∑ eⱼ Bⱼ y`**, the `Bⱼ y` the odd
parts of the logarithmic derivatives of a family `Wⱼ = W₀ⱼ + W₁ⱼ y` with `LogsIn`. Any degree
of `p`. -/
theorem ke_liouville_logs (hn2 : S.n = 2) (η : C)
    (hx : S.x′ = aeval S.x (Polynomial.C η * X))
    (hK : ∀ c : C, (algebraMap C K c)′ = algebraMap C K c′)
    (hgood : ∀ α : K, α ≠ 0 → α′ ≠ algebraMap C K η * α)
    (hconstC : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L))
    {k : ℕ} (W0 W1 : Fin k → L) (hW0 : ∀ j, W0 j ∈ C⟮S.x⟯) (hW1 : ∀ j, W1 j ∈ C⟮S.x⟯)
    (hNm : ∀ j, W0 j ^ 2 - W1 j ^ 2 * aeval S.x S.p ≠ 0)
    (hlogs : S.LogsIn K (fun j ↦ W0 j + W1 j * S.y))
    (b : L) (hb : b ∈ C⟮S.x⟯) (hbm : b * S.y ∈ C⟮S.x⟯⟮S.y⟯)
    (hreg : ∀ α β : K, β ≠ 0 → β ^ S.n = (S.p.map (algebraMap C K)).eval α → α ≠ 0 →
      0 ≤ S.ordAt K ⟨b * S.y, hbm⟩ α β)
    {ι : Type*} (s : Finset ι) (c u : ι → L) (hc : ∀ i ∈ s, (c i)′ = 0)
    (hu : ∀ i ∈ s, u i ≠ 0 ∧ u i ∈ C⟮S.x⟯⟮S.y⟯) (v : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯)
    (heq : b * S.y = v′ + ∑ i ∈ s, c i * logDeriv (u i)) :
    ∃ a ∈ C⟮S.x⟯, ∃ e : Fin k → C, (∀ j, (algebraMap C L (e j))′ = 0) ∧
      b * S.y = (a * S.y)′ + ∑ j, algebraMap C L (e j) *
        ((W0 j * ((W1 j)′ + W1 j * (aeval S.x (mapCoeffs S.p + Polynomial.C η * X * derivative S.p) /
          ((S.n : L) * aeval S.x S.p))) - (W0 j)′ * W1 j) /
          (W0 j ^ 2 - W1 j ^ 2 * aeval S.x S.p) * S.y) := by
  classical
  obtain ⟨m, d, w, hw, -, heq', hdc, hord⟩ :=
    S.ke_prep η hx hK hgood hconstC (by omega) _ hbm b hb rfl hreg s c u hc hu v hv heq
  have hl : ∀ i < m, ∃ (ℓ : C) (e : Fin k → ℚ), logDeriv (w i) =
      algebraMap C L ℓ + ∑ j, (e j : L) * logDeriv (W0 j + W1 j * S.y) := fun i hi ↦
    hlogs ⟨w i, (hw i hi).1⟩ (fun h ↦ (hw i hi).2 (congrArg Subtype.val h)) (hord i hi)
  choose! ℓ e hℓ using hl
  set ℓs : C := ∑ i ∈ Finset.range m, d i * ℓ i
  set es : Fin k → C := fun j ↦ ∑ i ∈ Finset.range m, d i * (e i j : C)
  have hsum : ∑ i ∈ Finset.range m, algebraMap C L (d i) * logDeriv (w i) =
      algebraMap C L ℓs + ∑ j, algebraMap C L (es j) * logDeriv (W0 j + W1 j * S.y) := by
    simp only [ℓs, es, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hℓ i (Finset.mem_range.mp hi), mul_add, Finset.mul_sum, map_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_ratCast]; ring
  have hes : ∀ j, (algebraMap C L (es j))′ = 0 := by
    intro j
    simp only [es, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [map_mul, map_ratCast, Derivation.leibniz, hdc i (Finset.mem_range.mp hi),
      Tower.NestP.deriv_ratCastK (K := L) (e i j)]
    simp
  rw [hsum] at heq'
  set P := aeval S.x S.p with hP
  set r := aeval S.x (mapCoeffs S.p + Polynomial.C η * X * derivative S.p) / ((S.n : L) * P)
    with hr
  have hy2 : S.y ^ 2 = P := by rw [← hn2]; exact S.hy
  have hyd : S.y′ = r * S.y := by
    rw [S.deriv_yW (Polynomial.C η * X) hx, hr]; ring
  have hab : ∀ j, logDeriv (W0 j + W1 j * S.y) =
      (W0 j * (W0 j)′ - W1 j * ((W1 j)′ + W1 j * r) * P) / (W0 j ^ 2 - W1 j ^ 2 * P) +
      ((W0 j * ((W1 j)′ + W1 j * r) - (W0 j)′ * W1 j) / (W0 j ^ 2 - W1 j ^ 2 * P)) * S.y :=
    fun j ↦ logDeriv_ab (y := S.y) (W0 j) (W1 j) P r hy2 hyd (hNm j)
  have hcl : DerivClosed C⟮S.x⟯ := S.derivClosedXW (Polynomial.C η * X) hx
  have hrm : r ∈ C⟮S.x⟯ := S.r_memW (Polynomial.C η * X) hx
  have hPm : P ∈ C⟮S.x⟯ := by
    letI := algebraAdjoinSimple (F := C) S.x
    rw [hP, ← algebraMap_adjoinSimple (F := C) S.x S.p]; exact SetLike.coe_mem _
  have hNm' : ∀ j, W0 j ^ 2 - W1 j ^ 2 * P ∈ C⟮S.x⟯ := fun j ↦
    sub_mem (pow_mem (hW0 j) 2) (mul_mem (pow_mem (hW1 j) 2) hPm)
  set B : Fin k → L := fun j ↦
    (W0 j * ((W1 j)′ + W1 j * r) - (W0 j)′ * W1 j) / (W0 j ^ 2 - W1 j ^ 2 * P) with hB
  have hBm : ∀ j, B j ∈ C⟮S.x⟯ := fun j ↦
    div_mem (sub_mem (mul_mem (hW0 j) (add_mem (hcl _ (hW1 j)) (mul_mem (hW1 j) hrm)))
      (mul_mem (hcl _ (hW0 j)) (hW1 j))) (hNm' j)
  set E : Fin k → L := fun j ↦
    (W0 j * (W0 j)′ - W1 j * ((W1 j)′ + W1 j * r) * P) / (W0 j ^ 2 - W1 j ^ 2 * P) with hE
  have hEm : ∀ j, E j ∈ C⟮S.x⟯ := fun j ↦
    div_mem (sub_mem (mul_mem (hW0 j) (hcl _ (hW0 j)))
      (mul_mem (mul_mem (hW1 j) (add_mem (hcl _ (hW1 j)) (mul_mem (hW1 j) hrm))) hPm)) (hNm' j)
  have hsplit : ∑ j, algebraMap C L (es j) * logDeriv (W0 j + W1 j * S.y) =
      ∑ j, algebraMap C L (es j) * E j + (∑ j, algebraMap C L (es j) * B j) * S.y := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hab j]; ring
  rw [hsplit] at heq'
  have heq2 : (b - ∑ j, algebraMap C L (es j) * B j) * S.y ^ 1 =
      v′ + (algebraMap C L ℓs + ∑ j, algebraMap C L (es j) * E j) := by
    rw [pow_one]; linear_combination heq'
  obtain ⟨a, ha, hae⟩ := S.exact_of_even (Polynomial.C η * X) hx 1 one_pos (by omega) _
    (sub_mem hb (sum_mem fun j _ ↦ mul_mem (IntermediateField.algebraMap_mem _ _) (hBm j))) v hv _
    (add_mem (IntermediateField.algebraMap_mem _ _)
      (sum_mem fun j _ ↦ mul_mem (IntermediateField.algebraMap_mem _ _) (hEm j)))
    heq2
  refine ⟨a, ha, es, hes, ?_⟩
  simp only [pow_one] at hae
  have hfin : ∑ j, algebraMap C L (es j) * (B j * S.y) =
      (∑ j, algebraMap C L (es j) * B j) * S.y := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfin]
  linear_combination hae

end Logs

end SuperData

end Differential
