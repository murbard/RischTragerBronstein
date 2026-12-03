import RischTragerBronstein.Mixed.ConstPoint

/-!
# A rational pole independent of the others, by a trace (a108)

On `y² = f(x)` (or on a model of a quartic), let `a₀ ∈ ℚ` be a pole, `γ` an ordinate there
(`γ² = q₀ = f(a₀) ∈ ℚ`), and let every other residue be `c(t) w` with `t` a root of an
irreducible factor `S_k` of the poles, `c ∈ ℚ(t)` and `w² = Q(t)`. When `Q(t)/q₀` is not a square
in `ℚ(t)`, the trace functional `x ↦ Tr(x/γ)` (over a finite subfield containing everything)
vanishes on every such residue and not on `r₀ γ`, `r₀ ∈ ℚ*`: so `r₀ γ` is outside the span of the
other residues, **whatever the relations between the other ordinates** (a104's certificate needs
`γ` outside the field of the others, which fails when the norm of the other ordinates is in the
square class of `q₀`).

`Q(t)/q₀` not a square in `ℚ(t)` is certified at one prime `p` per factor (`nsCert`): a simple
root `r` of `S_k` modulo `p` where `q₀ Q(r)` (scaled to integers by `κ = q₀ t₀²`) is a nonzero
non-square. The Hensel lift of `r` is a root of `S_k` in `ℚ_p`, where `Q/q₀` is not a square.

* **`trace_odd`**: `Tr(c u) = 0` for `u ∉ ℚ(t)`, `u² ∈ ℚ(t)`, `c ∈ ℚ(t)`;
* **`indep_of_trace`**: `r₀ γ` outside the span of the `cᵢ(tᵢ) wᵢ`;
* `nsCert`, **`nsCert_sound`**; `FC`, `facsOK`, `prodL`, **`facs_ns`**.
-/

open Polynomial CPoly CPoly.Kron IntermediateField

namespace Sup.TC

section Trace

variable {K : Type*} [Field K] [CharZero K]

/-- `aeval t Q` is integral when `t` is. -/
lemma isIntegral_aeval {t : K} (ht : IsIntegral ℚ t) (Q : ℚ[X]) : IsIntegral ℚ (aeval t Q) := by
  have : FiniteDimensional ℚ ℚ⟮t⟯ := adjoin.finiteDimensional ht
  have hm : aeval t Q ∈ ℚ⟮t⟯ := (mem_adjoin_simple_iff ℚ _).mpr ⟨Q, 1, by simp⟩
  have := (IsIntegral.of_finite ℚ (⟨aeval t Q, hm⟩ : ℚ⟮t⟯)).map (ℚ⟮t⟯.val)
  simpa using this

/-- **The trace of an odd element**: `u ∉ ℚ(t)`, `u² = Q(t)`, `c = P₁(t)/P₂(t)`: `Tr(c u) = 0`. -/
theorem trace_odd [FiniteDimensional ℚ K] (t u : K) (Q : ℚ[X]) (ht : IsIntegral ℚ t)
    (hu : u * u = aeval t Q) (hns : ∀ r : ℚ[X], aeval t r * aeval t r ≠ aeval t Q)
    (P1 P2 : ℚ[X]) : Algebra.trace ℚ K (aeval t P1 / aeval t P2 * u) = 0 := by
  set k : IntermediateField ℚ K := ℚ⟮t⟯ with hk
  have hev : ∀ r : ℚ[X], aeval t r ∈ k := fun r ↦ (mem_adjoin_simple_iff ℚ _).mpr ⟨r, 1, by simp⟩
  have hnot : u ∉ k := by
    intro hu'
    have h1 : u ∈ k.toSubalgebra := hu'
    rw [hk, adjoin_simple_toSubalgebra_of_isAlgebraic ht.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at h1
    obtain ⟨r, hr⟩ := h1
    apply hns r
    rw [← hu]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hr
    rw [hr]
  set c : k := ⟨aeval t P1 / aeval t P2, k.div_mem (hev P1) (hev P2)⟩ with hc
  set q : k := ⟨aeval t Q, hev Q⟩ with hq
  have hsq : ∀ b : k, b ^ 2 ≠ q := by
    intro b hb
    apply hnot
    have hb' : (b : K) * b = aeval t Q := by
      have := congrArg Subtype.val hb
      simpa [sq] using this
    have h0 : (u - b) * (u + b) = 0 := by linear_combination hu - hb'
    rcases mul_eq_zero.mp h0 with h | h
    · rw [sub_eq_zero.mp h]; exact b.2
    · rw [eq_neg_of_add_eq_zero_left h]; exact k.neg_mem b.2
  have hirr : Irreducible (X ^ 2 - Polynomial.C q) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two hsq
  have hmin : minpoly k u = X ^ 2 - Polynomial.C q := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C _ two_ne_zero)).symm
    rw [map_sub, map_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply, sq, hu, hq,
      sub_self]
  have hnc : (X ^ 2 - Polynomial.C q : k[X]).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by rw [natDegree_X_pow_sub_C]; norm_num),
      natDegree_X_pow_sub_C]
    simp
  have h2 : aeval t P1 / aeval t P2 * u = c • u := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
  have h3 : Algebra.trace k K u = 0 := by
    rw [trace_eq_finrank_mul_minpoly_nextCoeff, hmin, hnc]; simp
  rw [← Algebra.trace_trace (S := k), h2, LinearMap.map_smul, h3, smul_zero, map_zero]

end Trace

section Indep

variable {F : Type*} [Field F] [CharZero F]

/-- **A rational multiple of `γ` is outside the span of the odd residues.** `γ² = q₀ ∈ ℚ*`; each
`yᵢ = P₁ᵢ(tᵢ)/P₂ᵢ(tᵢ) wᵢ` with `wᵢ² = Qᵢ(tᵢ)`, `tᵢ` algebraic, and `Qᵢ(tᵢ)/q₀` not a square in
`ℚ(tᵢ)`. The trace of `x/γ` over a finite subfield vanishes on every `yᵢ`, not on `r₀ γ`. -/
theorem indep_of_trace {ι : Type*} [Fintype ι] (γ : F) (q0 : ℚ) (hγ : γ * γ = (q0 : F))
    (hγ0 : γ ≠ 0) (r0 : ℚ) (hr0 : r0 ≠ 0) (t w : ι → F) (Q P1 P2 : ι → ℚ[X])
    (ht : ∀ i, IsIntegral ℚ (t i)) (hw : ∀ i, w i * w i = aeval (t i) (Q i))
    (hns : ∀ i (r : ℚ[X]), aeval (t i) r * aeval (t i) r * (q0 : F) ≠ aeval (t i) (Q i)) :
    (r0 : F) * γ ∉
      Submodule.span ℚ (Set.range fun i ↦ aeval (t i) (P1 i) / aeval (t i) (P2 i) * w i) := by
  classical
  intro hmem
  obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  have hq0 : (q0 : F) ≠ 0 := by rw [← hγ]; exact mul_ne_zero hγ0 hγ0
  -- the finite subfield
  set T : Set F := insert γ (Set.range t ∪ Set.range w) with hT
  have hfin : T.Finite := ((Set.finite_range t).union (Set.finite_range w)).insert γ
  haveI : Finite T := hfin.to_subtype
  have hγi : IsIntegral ℚ γ := by
    refine ⟨X ^ 2 - Polynomial.C q0, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    rw [← aeval_def, map_sub, map_pow, aeval_X, aeval_C, sq, hγ, eq_ratCast, sub_self]
  have hwi : ∀ i, IsIntegral ℚ (w i) := fun i ↦
    IsIntegral.of_pow two_pos (by rw [sq, hw]; exact isIntegral_aeval (ht i) _)
  set K2 := adjoin ℚ T with hK2
  have : FiniteDimensional ℚ K2 := finiteDimensional_adjoin (by
    rintro x (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hγi
    · exact ht i
    · exact hwi i)
  have hγK : γ ∈ K2 := subset_adjoin _ _ (Set.mem_insert _ _)
  have htK : ∀ i, t i ∈ K2 := fun i ↦
    subset_adjoin _ _ (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
  have hwK : ∀ i, w i ∈ K2 := fun i ↦
    subset_adjoin _ _ (Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩))
  set γ' : K2 := ⟨γ, hγK⟩ with hγ'
  set t' : ι → K2 := fun i ↦ ⟨t i, htK i⟩ with ht'
  set u' : ι → K2 := fun i ↦ (⟨w i, hwK i⟩ : K2) * γ'⁻¹ with hu'
  have hval : ∀ (i) (P : ℚ[X]), ((aeval (t' i) P : K2) : F) = aeval (t i) P := fun i P ↦ by
    show K2.val (aeval (t' i) P) = _
    rw [← aeval_algHom_apply]; rfl
  have hγ'0 : γ' ≠ 0 := fun h0 ↦ hγ0 (congrArg Subtype.val h0)
  have hvalu : ∀ i, ((u' i : K2) : F) = w i / γ := fun i ↦ by
    simp [hu', hγ', div_eq_mul_inv]
  -- the relation in `K2`, divided by `γ`
  have hrel : ∑ i, cf i • (aeval (t' i) (P1 i) / aeval (t' i) (P2 i) * u' i) =
      algebraMap ℚ K2 r0 := by
    apply Subtype.ext
    have e1 : (r0 : F) = (∑ i, cf i • (aeval (t i) (P1 i) / aeval (t i) (P2 i) * w i)) / γ := by
      rw [hcf]; field_simp
    simp only [AddSubmonoidClass.coe_finset_sum, IntermediateField.coe_smul,
      IntermediateField.coe_mul, IntermediateField.coe_div, hval, hvalu,
      IntermediateField.algebraMap_apply]
    rw [IntermediateField.coe_algebraMap_apply]
    rw [show (algebraMap ℚ F r0) = (r0 : F) from eq_ratCast _ _, e1, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Rat.smul_def, Rat.smul_def]
    ring
  have htr := congrArg (Algebra.trace ℚ K2) hrel
  rw [map_sum, Algebra.trace_algebraMap] at htr
  have hzero : ∀ i, Algebra.trace ℚ K2 (cf i • (aeval (t' i) (P1 i) / aeval (t' i) (P2 i) *
      u' i)) = 0 := by
    intro i
    rw [LinearMap.map_smul]
    have hti : IsIntegral ℚ (t' i) := by
      obtain ⟨P, hPm, hP⟩ := ht i
      refine ⟨P, hPm, ?_⟩
      apply Subtype.ext
      rw [← aeval_def] at hP ⊢
      rw [hval]; simpa using hP
    have hu2 : u' i * u' i = aeval (t' i) (Polynomial.C (q0⁻¹) * Q i) := by
      apply Subtype.ext
      rw [IntermediateField.coe_mul, hvalu, hval, map_mul, aeval_C, eq_ratCast, div_mul_div_comm,
        hw i, hγ, Rat.cast_inv]
      field_simp
    have hns' : ∀ r : ℚ[X], aeval (t' i) r * aeval (t' i) r ≠
        aeval (t' i) (Polynomial.C (q0⁻¹) * Q i) := by
      intro r hr
      apply hns i r
      have := congrArg Subtype.val hr
      rw [IntermediateField.coe_mul, hval, hval, map_mul, aeval_C, eq_ratCast] at this
      rw [this, Rat.cast_inv]
      field_simp
    rw [trace_odd (t' i) (u' i) _ hti hu2 hns' (P1 i) (P2 i), smul_zero]
  rw [Finset.sum_eq_zero fun i _ ↦ hzero i] at htr
  have hpos : 0 < Module.finrank ℚ K2 := Module.finrank_pos
  have : (Module.finrank ℚ K2 : ℚ) * r0 = 0 := by rw [← nsmul_eq_mul]; exact htr.symm
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (by exact_mod_cast h) hpos.ne'
  · exact hr0 h

/-- **The same with zero residues allowed** (`yᵢ = 0` or of the odd shape). -/
theorem indep_of_trace' {ι : Type*} [Fintype ι] (γ : F) (q0 : ℚ) (hγ : γ * γ = (q0 : F))
    (hγ0 : γ ≠ 0) (r0 : ℚ) (hr0 : r0 ≠ 0) (y : ι → F)
    (hy : ∀ i, y i = 0 ∨ ∃ (t w : F) (Q P1 P2 : ℚ[X]), IsIntegral ℚ t ∧ w * w = aeval t Q ∧
      (∀ r : ℚ[X], aeval t r * aeval t r * (q0 : F) ≠ aeval t Q) ∧
      y i = aeval t P1 / aeval t P2 * w) :
    (r0 : F) * γ ∉ Submodule.span ℚ (Set.range y) := by
  classical
  have hJ : ∀ j : {i // y i ≠ 0}, ∃ (t w : F) (Q P1 P2 : ℚ[X]), IsIntegral ℚ t ∧
      w * w = aeval t Q ∧ (∀ r : ℚ[X], aeval t r * aeval t r * (q0 : F) ≠ aeval t Q) ∧
      y j = aeval t P1 / aeval t P2 * w := fun j ↦ (hy j).resolve_left j.2
  choose t w Q P1 P2 ht hw hns hyj using hJ
  intro hmem
  apply indep_of_trace γ q0 hγ hγ0 r0 hr0 t w Q P1 P2 ht hw hns
  have hle : Submodule.span ℚ (Set.range y) ≤ Submodule.span ℚ
      (Set.range fun j : {i // y i ≠ 0} ↦ aeval (t j) (P1 j) / aeval (t j) (P2 j) * w j) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases h0 : y i = 0
    · rw [h0]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i, h0⟩, (hyj ⟨i, h0⟩).symm⟩
  exact hle hmem

end Indep

/-! ### The certificate of a non-square at one prime -/

/-- **The certificate** at `p` for a factor `S_k` (`SZ` over `ℤ`) and `g` (`gZ`, the scaled
`q₀ Q`): a simple root `r` of `S_k` modulo `p` where `g` is a nonzero non-square (Euler). -/
def nsCert (p : ℕ) (SZ gZ : List ℤ) (r : ℕ) : Bool :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    let Sp := Jac.castL p SZ
    let gp := Jac.castL p gZ
    let z : ZMod p := (r : ZMod p)
    p != 2 && evalC Sp z == 0 && evalC (CPoly.deriv Sp) z != 0 && evalC gp z != 0 &&
      evalC gp z ^ (p / 2) != 1
  else false

section NS

variable {F : Type*} [Field F] [CharZero F]

/-- **`Q(t)/q₀` is not a square in `ℚ(t)`** for every root `t` of the irreducible `S_k`, from
the certificate at `p`. -/
theorem nsCert_sound (Sk Q : CPoly ℚ) (hirr : Irreducible (toPoly Sk)) (SZ gZ : List ℤ)
    (κS κg q0 t0 : ℚ) (hκS : κS ≠ 0)
    (hSZ : trim (SZ.map fun z : ℤ ↦ (z : ℚ)) = trim (smul κS Sk))
    (hgZ : trim (gZ.map fun z : ℤ ↦ (z : ℚ)) = trim (smul κg Q)) (hκg : κg = q0 * t0 * t0)
    (p r : ℕ) (h : nsCert p SZ gZ r = true) (t : F) (ht : aeval t (toPoly Sk) = 0)
    (s : ℚ[X]) : aeval t s * aeval t s * (q0 : F) ≠ aeval t (toPoly Q) := by
  classical
  intro hs
  unfold nsCert at h
  split_ifs at h with hp
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hp2, hr0⟩, hr1⟩, hg0⟩, hg1⟩ := h
  -- `t` is a root of `H = s² q₀ − Q`, so every root of `S_k` is
  set H : ℚ[X] := s * s * Polynomial.C q0 - toPoly Q with hH
  have htH : aeval t H = 0 := by
    rw [hH, map_sub, map_mul, map_mul, aeval_C, eq_ratCast, hs, sub_self]
  have hmin := minpoly.eq_of_irreducible hirr ht
  obtain ⟨G, hG⟩ := minpoly.dvd ℚ t htH
  -- the Hensel lift of `r`
  obtain ⟨z, hz, hzr⟩ := Jac.hensel_root_red (toPoly SZ) (r : ZMod p)
    (by rw [← PC.eval_castL]; exact hr0) (by rw [← PC.eval_castL_deriv]; exact hr1)
  have hzS : aeval (z : ℚ_[p]) (toPoly Sk) = 0 := by
    have h1 := aeval_scale SZ Sk κS hSZ (z : ℚ_[p])
    rw [PC.aeval_coe, hz] at h1
    exact (mul_eq_zero.mp (by rw [← h1]; rfl)).resolve_left (by exact_mod_cast hκS)
  have hzH : aeval (z : ℚ_[p]) H = 0 := by
    rw [hG, map_mul, ← hmin, map_mul, hzS, zero_mul, zero_mul]
  have hzs : aeval (z : ℚ_[p]) s * aeval (z : ℚ_[p]) s * (q0 : ℚ_[p]) =
      aeval (z : ℚ_[p]) (toPoly Q) := by
    rw [hH, map_sub, map_mul, map_mul, aeval_C, eq_ratCast, sub_eq_zero] at hzH
    exact hzH
  -- `g(z) = (q₀ t₀ s(z))²` would be a square
  have hgz := aeval_scale gZ Q κg hgZ (z : ℚ_[p])
  rw [PC.aeval_coe] at hgz
  refine PC.not_sq_of_res (aeval z (toPoly gZ)) ?_ ?_ ((q0 : ℚ_[p]) * t0 * aeval (z : ℚ_[p]) s) ?_
  · rw [PC.toZMod_aeval, hzr, ← PC.eval_castL]; exact hg0
  · rw [PC.toZMod_aeval, hzr, ← PC.eval_castL]
    intro hsqr
    exact hg1 ((ZMod.euler_criterion p hg0).mp hsqr)
  · rw [hgz, ← hzs, hκg]
    push_cast
    ring

end NS

/-! ### The factors of the other poles -/

/-- A factor with its certificate: `(S_k, S_k` over `ℤ`, the scaling, `p`, `r)`. -/
abbrev FC := CPoly ℚ × List ℤ × ℚ × ℕ × ℕ

/-- Every factor irreducible, its scaling checked, and its certificate. -/
def facsOK (gZ : List ℤ) (cs : List FC) : Bool :=
  cs.all fun c ↦ Kron.irredQ c.1 && decide (c.2.2.1 ≠ 0) &&
    decide (trim (c.2.1.map fun z : ℤ ↦ (z : ℚ)) = trim (smul c.2.2.1 c.1)) &&
    nsCert c.2.2.2.1 c.2.1 gZ c.2.2.2.2

/-- The product of a list of polynomials. -/
def prodL (l : List (CPoly ℚ)) : CPoly ℚ := l.foldr CPoly.mul [1]

lemma toPoly_prodL (l : List (CPoly ℚ)) : toPoly (prodL l) = (l.map toPoly).prod := by
  induction l with
  | nil => simp [prodL]
  | cons a l ih =>
    simp only [prodL, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [toPoly_mul, ih]

section Facs

variable {F : Type*} [Field F] [CharZero F]

/-- A root of the product is a root of one factor. -/
lemma facs_root {α : Type*} (cs : List (CPoly ℚ × α)) (t : F)
    (ht : aeval t (toPoly (prodL (cs.map fun c ↦ c.1))) = 0) :
    ∃ c ∈ cs, aeval t (toPoly c.1) = 0 := by
  rw [toPoly_prodL, map_list_prod, List.prod_eq_zero_iff] at ht
  simp only [List.map_map, List.mem_map, Function.comp_apply] at ht
  obtain ⟨c, hc, hc0⟩ := ht
  exact ⟨c, hc, hc0⟩

/-- **The certificate of one factor of the list.** -/
theorem facsOK_mem (gZ : List ℤ) (cs : List FC) (h : facsOK gZ cs = true) (c : FC) (hc : c ∈ cs)
    (Q : CPoly ℚ) (κg q0 t0 : ℚ) (hgZ : trim (gZ.map fun z : ℤ ↦ (z : ℚ)) = trim (smul κg Q))
    (hκg : κg = q0 * t0 * t0) (t : F) (ht : aeval t (toPoly c.1) = 0) (s : ℚ[X]) :
    aeval t s * aeval t s * (q0 : F) ≠ aeval t (toPoly Q) := by
  have hc' := List.all_eq_true.mp h c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨hirr, hκ⟩, hsc⟩, hcert⟩ := hc'
  exact nsCert_sound c.1 Q (Kron.irredQ_sound c.1 hirr) c.2.1 gZ c.2.2.1 κg q0 t0 hκ hsc hgZ hκg
    c.2.2.2.1 c.2.2.2.2 hcert t ht s

/-- **At a root of the product of the factors, `Q/q₀` is not a square.** -/
theorem facs_ns (gZ : List ℤ) (cs : List FC) (h : facsOK gZ cs = true) (Q : CPoly ℚ)
    (κg q0 t0 : ℚ) (hgZ : trim (gZ.map fun z : ℤ ↦ (z : ℚ)) = trim (smul κg Q))
    (hκg : κg = q0 * t0 * t0) (t : F)
    (ht : aeval t (toPoly (prodL (cs.map fun c ↦ c.1))) = 0) (s : ℚ[X]) :
    aeval t s * aeval t s * (q0 : F) ≠ aeval t (toPoly Q) := by
  rw [toPoly_prodL, map_list_prod, List.prod_eq_zero_iff] at ht
  simp only [List.map_map, List.mem_map, Function.comp_apply] at ht
  obtain ⟨c, hc, hc0⟩ := ht
  have hc' := List.all_eq_true.mp h c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨hirr, hκ⟩, hsc⟩, hcert⟩ := hc'
  exact nsCert_sound c.1 Q (Kron.irredQ_sound c.1 hirr) c.2.1 gZ c.2.2.1 κg q0 t0 hκ hsc hgZ hκg
    c.2.2.2.1 c.2.2.2.2 hcert t hc0 s

end Facs

end Sup.TC
