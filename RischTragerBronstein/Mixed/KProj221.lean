import RischTragerBronstein.Mixed.EigSumDecide189
import RischTragerBronstein.Elementary.TraceDeriv
import RischTragerBronstein.Elementary.ConstExt

/-!
# (a221) The projection of a sum of eigen-terms on the terms `yʲ`, `d ∣ j`, by the trace

On `yⁿ = G(x)` with the data `EigCurve.Hyp` (so that `1, y, …, yⁿ⁻¹` are linearly independent
over `C(x)` for every field of constants `C`: `EigCurve.li`), for `d ∣ n`:

  if `∑ₜ Rₜ(x) y^{jₜ}` has an elementary integral, so has `∑_{d ∣ jₜ} Rₜ(x) y^{jₜ}`

(**`Uni.KR221.proj_elem`**). Proof: a Liouville form `f = v′ + ∑ cᵢ uᵢ′/uᵢ` in `C(x, y)` (`C` the
constants of an elementary extension, `liouville_strong`); its trace from `C(x, y)` down to
`N = C(x, y^d)` is the Liouville form `(Tr v)′ + ∑ cᵢ N(uᵢ)′/N(uᵢ)` (`trace_form`:
`Differential.trace_deriv`, `trace_logDeriv`); `Tr(y^j) = [C(x, y) : N] y^j` for `d ∣ j`, and
`Tr(y^r) = 0` for `0 < r < d`: `t = Tr(y^r)` satisfies `t′ = r (Θ/P) t`, so `y^r/t` would be a
constant and `y^r ∈ N`, against the linear independence (`pow_not_mem`).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

open Polynomial Differential IntermediateField Curves

namespace Uni

namespace KR221

universe u

section General

variable {K M : Type*} [Field K] [Field M] [Differential K] [Differential M] [Algebra K M]
  [DifferentialAlgebra K M] [CharZero K] [FiniteDimensional K M]

/-- **The trace of a Liouville form** is a Liouville form in the base. -/
lemma trace_form {ι : Type*} (I : Finset ι) (κ : ι → K) (U : ι → M) (hU : ∀ i, U i ≠ 0)
    (V F : M) (heq : F = ∑ i ∈ I, algebraMap K M (κ i) * ((U i)′ / U i) + V′) :
    Algebra.trace K M F = ∑ i ∈ I, κ i * ((Algebra.norm K (U i))′ / Algebra.norm K (U i)) +
      (Algebra.trace K M V)′ := by
  rw [heq, map_add, map_sum, trace_deriv]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Algebra.smul_def, map_smul, trace_logDeriv _ (hU i), smul_eq_mul]

end General

section Curve

variable {Cc L : Type*} [Field Cc] [CharZero Cc] [Field L] [CharZero L] [Algebra Cc L]
variable [Differential Cc] [Differential L] [DifferentialAlgebra Cc L]
variable {n : ℕ} {G P Θ : Cc[X]} {fs : List (Cc[X] × ℕ)}

lemma aeval_mem (x : L) (p : Cc[X]) : aeval x p ∈ Cc⟮x⟯ :=
  (mem_adjoin_simple_iff Cc _).mpr ⟨p, 1, by simp⟩

/-- **`y^r ∉ C(x, y^d)`** for `0 < r < d`, `d ∣ n`. -/
lemma pow_not_mem (h : EigCurve.Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) {x y : L} (hx : x′ = 1)
    (hy : y ^ n = aeval x G) (d : ℕ) (hd : 0 < d) (hdn : d ∣ n) (r : ℕ) (hr0 : 0 < r)
    (hrd : r < d) : y ^ r ∉ adjoin Cc ({x} ∪ {y ^ d} : Set L) := by
  classical
  intro hw
  rw [← adjoin_adjoin_left] at hw
  have hw' : y ^ r ∈ Cc⟮x⟯⟮y ^ d⟯ := hw
  obtain ⟨n', rfl⟩ := hdn
  have hn' : n' ≠ 0 := by
    rintro rfl
    have := h.hn
    omega
  set g : Cc⟮x⟯ := ⟨aeval x G, aeval_mem x G⟩ with hg
  set q : Cc⟮x⟯[X] := X ^ n' - C g with hq
  have hqm : q.Monic := monic_X_pow_sub_C g hn'
  have hqd : q.natDegree = n' := natDegree_X_pow_sub_C
  have hq0 : aeval (y ^ d) q = 0 := by
    rw [hq, map_sub, map_pow, aeval_X, aeval_C, ← pow_mul, hy]
    exact sub_self _
  have hint : IsIntegral Cc⟮x⟯ (y ^ d) := ⟨q, hqm, hq0⟩
  have hmem : y ^ r ∈ Algebra.adjoin Cc⟮x⟯ {y ^ d} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hw'
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hp' : aeval (y ^ d) (p %ₘ q) = y ^ r := by
    have := congrArg (aeval (y ^ d)) (modByMonic_add_div p q)
    rw [map_add, map_mul, hq0, zero_mul, add_zero] at this
    rw [this]
    exact hp
  have hdeg : (p %ₘ q).natDegree < n' := by
    have hq1 : q ≠ 1 := fun e ↦ hn' (by
      have := congrArg natDegree e
      rwa [hqd, natDegree_one] at this)
    have := natDegree_modByMonic_lt p hqm hq1
    rwa [hqd] at this
  rw [aeval_eq_sum_range' hdeg] at hp'
  set b : ℕ → L := fun i ↦ if i = r then 1 else -(((p %ₘ q).coeff (i / d) : Cc⟮x⟯) : L) with hb
  have hnot : r ∉ (Finset.range n').image (d * ·) := by
    intro hmem
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hmem
    have hdr : d ∣ r := ⟨k, hk.symm⟩
    exact absurd (Nat.le_of_dvd hr0 hdr) (by omega)
  have hz := EigCurve.li h hC hx hy (insert r ((Finset.range n').image (d * ·))) b ?_ ?_ ?_ r
    (Finset.mem_insert_self _ _)
  · simp [hb] at hz
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · calc i < d := hrd
        _ ≤ d * n' := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hn')
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk) hd
  · intro i
    simp only [hb]
    split_ifs
    · exact one_mem _
    · exact neg_mem (SetLike.coe_mem _)
  · rw [Finset.sum_insert hnot,
      Finset.sum_image (fun a _ b _ hab ↦ Nat.eq_of_mul_eq_mul_left hd hab)]
    have hk : ∀ k ∈ Finset.range n', b (d * k) * y ^ (d * k) =
        -((p %ₘ q).coeff k • (y ^ d) ^ k) := by
      intro k hk
      have hne : d * k ≠ r := fun e ↦ hnot (Finset.mem_image.mpr ⟨k, hk, e⟩)
      simp only [hb, hne, ↓reduceIte, Nat.mul_div_cancel_left k hd, pow_mul, Algebra.smul_def, neg_mul]
      rfl
    rw [Finset.sum_congr rfl hk, Finset.sum_neg_distrib, hp']
    simp [hb]

/-- **The trace of a Liouville form of a sum of eigen-terms**, from `C(x, y)` down to
`C(x, y^d)`: a Liouville form of `m` times the terms `y^j`, `d ∣ j` (`m ≠ 0` the degree). -/
theorem core (hC : ∀ c : Cc, c′ = 0)
    (hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L))
    {x y : L} (hx : x′ = 1) (h : EigCurve.Hyp n G P Θ fs) (hy : y ^ n = aeval x G)
    (d : ℕ) (hd : 0 < d) (hdn : d ∣ n) (ts : List (ℕ × L)) (hts : ∀ t ∈ ts, t.2 ∈ Cc⟮x⟯)
    {ι : Type*} (sI : Finset ι) (c u : ι → L) (v : L)
    (hcu : ∀ i ∈ sI, (c i)′ = 0 ∧ u i ∈ Cc⟮x⟯⟮y⟯ ∧ u i ≠ 0) (hv : v ∈ Cc⟮x⟯⟮y⟯)
    (heq : (ts.map fun t ↦ t.2 * y ^ t.1).sum = ∑ i ∈ sI, c i * logDeriv (u i) + v′) :
    ∃ (m : ℕ) (w : L) (Nn : ι → L), m ≠ 0 ∧ w ∈ adjoin Cc ({x} ∪ {y ^ d} : Set L) ∧
      (∀ i, Nn i ∈ adjoin Cc ({x} ∪ {y ^ d} : Set L) ∧ Nn i ≠ 0) ∧
      (m : L) * ((ts.filter fun t ↦ decide (d ∣ t.1)).map fun t ↦ t.2 * y ^ t.1).sum =
        ∑ i ∈ sI, c i * logDeriv (Nn i) + w′ := by
  classical
  have htr : Transcendental Cc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hPx : aeval x P ≠ 0 := aeval_ne_zero_of_tr x htr h.hsq.ne_zero
  set η : L := aeval x Θ / aeval x P with hη
  have hdy : ∀ i : ℕ, (y ^ i)′ = (i : L) * η * y ^ i := fun i ↦ by
    have := EigCurve.deriv_term h hC hx hy 1 i
    simpa using this
  set N : IntermediateField Cc L := adjoin Cc ({x} ∪ {y ^ d} : Set L) with hN
  have hxN : x ∈ N := subset_adjoin Cc _ (Or.inl rfl)
  have hydN : y ^ d ∈ N := subset_adjoin Cc _ (Or.inr rfl)
  have hKN : ∀ z ∈ Cc⟮x⟯, z ∈ N := fun z hz ↦
    adjoin.mono Cc _ _ Set.subset_union_left hz
  have hηN : η ∈ N := hKN _ (div_mem (aeval_mem x Θ) (aeval_mem x P))
  have hNc : DerivClosed N := by
    have := (derivClosed_bot (F := Cc) (K := L)).adjoin_set ({x} ∪ {y ^ d} : Set L) (by
      intro z hz
      refine (le_sup_right : adjoin Cc ({x} ∪ {y ^ d} : Set L) ≤ ⊥ ⊔ adjoin Cc _) ?_
      rcases hz with hz | hz
      · rw [Set.mem_singleton_iff.mp hz, hx]
        exact one_mem _
      · rw [Set.mem_singleton_iff.mp hz, hdy]
        exact mul_mem (mul_mem (IntermediateField.natCast_mem _ _) hηN) hydN)
    rwa [bot_sup_eq] at this
  letI : Differential N := differentialOfDerivClosed hNc
  haveI : DifferentialAlgebra N L := differentialAlgebra_of_derivClosed hNc
  haveI : CharZero N := charZero_of_injective_algebraMap (algebraMap Cc N).injective
  set yd : N := ⟨y ^ d, hydN⟩ with hyd
  have hint : IsIntegral N y := ⟨X ^ d - C yd, monic_X_pow_sub_C yd hd.ne', by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    exact sub_self _⟩
  set M : IntermediateField N L := N⟮y⟯ with hM
  have hyM : y ∈ M := mem_adjoin_simple_self N y
  have hNM : ∀ z ∈ N, z ∈ M := fun z hz ↦ M.algebraMap_mem ⟨z, hz⟩
  have hMc : DerivClosed M := by
    have := (derivClosed_bot (F := N) (K := L)).adjoin_set ({y} : Set L) (by
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      refine (le_sup_right : adjoin N ({y} : Set L) ≤ ⊥ ⊔ adjoin N _) ?_
      have h1 := hdy 1
      rw [pow_one] at h1
      rw [h1]
      exact mul_mem (mul_mem (IntermediateField.natCast_mem _ _) (hNM _ hηN)) hyM)
    rwa [bot_sup_eq] at this
  letI : Differential M := differentialOfDerivClosed hMc
  haveI : DifferentialAlgebra N M := ⟨fun k ↦ Subtype.ext rfl⟩
  haveI : FiniteDimensional N M := adjoin.finiteDimensional hint
  have hEM : ∀ z ∈ Cc⟮x⟯⟮y⟯, z ∈ M := by
    intro z hz
    have h1 : (Cc⟮x⟯⟮y⟯).toSubfield ≤ M.toSubfield := by
      rw [adjoin_toSubfield, Subfield.closure_le]
      rintro w (⟨a, rfl⟩ | hw)
      · exact hNM _ (hKN _ a.2)
      · rw [Set.mem_singleton_iff.mp hw]
        exact hyM
    exact h1 hz
  set Y : M := ⟨y, hyM⟩ with hY
  have hYp : ∀ j : ℕ, ((Y ^ j : M) : L) = y ^ j := fun j ↦ by
    rw [IntermediateField.coe_pow]
  set m := Module.finrank N M with hmdef
  have hm : m ≠ 0 := Module.finrank_pos.ne'
  -- the traces of the powers of `y`
  have hτd : ∀ j, d ∣ j → ((Algebra.trace N M (Y ^ j) : N) : L) = (m : L) * y ^ j := by
    rintro j ⟨k, rfl⟩
    have e : Y ^ (d * k) = algebraMap N M (yd ^ k) := Subtype.ext (by
      rw [hYp, pow_mul]
      change _ = ((yd ^ k : N) : L)
      rw [IntermediateField.coe_pow])
    rw [e, Algebra.trace_algebraMap, ← hmdef, nsmul_eq_mul, IntermediateField.coe_mul,
      IntermediateField.coe_pow, pow_mul]
    have hmc : (((m : ℕ) : N) : L) = (m : L) := by simp
    rw [hmc]
  have hτr : ∀ r, 0 < r → r < d → Algebra.trace N M (Y ^ r) = 0 := by
    intro r hr0 hrd
    by_contra ht
    set t : N := Algebra.trace N M (Y ^ r) with htdef
    set ρ : N := ⟨(r : L) * η, mul_mem (IntermediateField.natCast_mem _ _) hηN⟩ with hρ
    have h1 : (Y ^ r)′ = algebraMap N M ρ * Y ^ r := Subtype.ext (by
      change ((Y ^ r : M) : L)′ = ((algebraMap N M ρ * Y ^ r : M) : L)
      rw [IntermediateField.coe_mul, hYp, hdy]
      rfl)
    have h2 : t′ = ρ * t := by
      rw [htdef, ← trace_deriv, h1, ← Algebra.smul_def, map_smul, smul_eq_mul]
    have h3 : ((t : L))′ = (r : L) * η * t := congrArg Subtype.val h2
    have ht0 : (t : L) ≠ 0 := fun e ↦ ht (Subtype.ext e)
    have h4 : (y ^ r / (t : L))′ = 0 := by
      have hs : y ^ r / (t : L) * (t : L) = y ^ r := div_mul_cancel₀ _ ht0
      have hds := congrArg (fun z : L ↦ z′) hs
      simp only [Derivation.leibniz, smul_eq_mul] at hds
      rw [h3, hdy] at hds
      have h5 : (t : L) * (y ^ r / (t : L))′ = 0 := by
        linear_combination hds - (r : L) * η * hs
      exact (mul_eq_zero.mp h5).resolve_left ht0
    obtain ⟨c0, hc0⟩ := hconst _ h4
    refine pow_not_mem h hC hx hy d hd hdn r hr0 hrd ?_
    have h6 : y ^ r = algebraMap Cc L c0 * (t : L) := by
      rw [hc0]
      field_simp
    rw [h6]
    exact mul_mem (N.algebraMap_mem c0) t.2
  have hτ0 : ∀ j, ¬ d ∣ j → Algebra.trace N M (Y ^ j) = 0 := by
    intro j hj
    have hr0 : 0 < j % d := Nat.pos_of_ne_zero fun e ↦ hj (Nat.dvd_of_mod_eq_zero e)
    have e : Y ^ j = algebraMap N M (yd ^ (j / d)) * Y ^ (j % d) := Subtype.ext (by
      rw [IntermediateField.coe_mul, hYp, hYp]
      change _ = ((yd ^ (j / d) : N) : L) * _
      rw [IntermediateField.coe_pow]
      change _ = (y ^ d) ^ (j / d) * _
      rw [← pow_mul, ← pow_add, Nat.div_add_mod])
    rw [e, ← Algebra.smul_def, map_smul, hτr _ hr0 (Nat.mod_lt _ hd), smul_zero]
  -- the sum, as an element of `M`
  set g : L → N := fun z ↦ if hz : z ∈ N then ⟨z, hz⟩ else 0 with hg
  have hgv : ∀ z ∈ N, ((g z : N) : L) = z := fun z hz ↦ by simp only [hg, hz, ↓reduceDIte]
  have hFM : ∀ l : List (ℕ × L), (∀ t ∈ l, t.2 ∈ Cc⟮x⟯) →
      (((l.map fun t ↦ algebraMap N M (g t.2) * Y ^ t.1).sum : M) : L) =
        (l.map fun t ↦ t.2 * y ^ t.1).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons]
      rw [IntermediateField.coe_add, ih (fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)),
        IntermediateField.coe_mul, hYp]
      congr 1
      congr 1
      exact hgv _ (hKN _ (hl a List.mem_cons_self))
  have hTr : ∀ l : List (ℕ × L), (∀ t ∈ l, t.2 ∈ Cc⟮x⟯) →
      ((Algebra.trace N M ((l.map fun t ↦ algebraMap N M (g t.2) * Y ^ t.1).sum) : N) : L) =
        (m : L) * ((l.filter fun t ↦ decide (d ∣ t.1)).map fun t ↦ t.2 * y ^ t.1).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      have ha := hgv _ (hKN _ (hl a List.mem_cons_self))
      simp only [List.map_cons, List.sum_cons, map_add]
      rw [IntermediateField.coe_add, ih (fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)),
        ← Algebra.smul_def, map_smul, smul_eq_mul, IntermediateField.coe_mul, ha]
      by_cases hda : d ∣ a.1
      · rw [hτd _ hda, List.filter_cons_of_pos (by simpa using hda), List.map_cons,
          List.sum_cons]
        ring
      · rw [hτ0 _ hda, List.filter_cons_of_neg (by simpa using hda)]
        simp
  -- the Liouville form, in `M`
  have hcN : ∀ z : L, z′ = 0 → z ∈ N := fun z hz ↦ by
    obtain ⟨a, rfl⟩ := hconst z hz
    exact N.algebraMap_mem a
  set κ : ι → N := fun i ↦ if hi : (c i)′ = 0 then ⟨c i, hcN _ hi⟩ else 0 with hκ
  set U : ι → M := fun i ↦
    if hi : u i ∈ Cc⟮x⟯⟮y⟯ ∧ u i ≠ 0 then ⟨u i, hEM _ hi.1⟩ else 1 with hUdef
  have hU0 : ∀ i, U i ≠ 0 := by
    intro i
    simp only [hUdef]
    split_ifs with hi
    · exact fun e ↦ hi.2 (congrArg Subtype.val e)
    · exact one_ne_zero
  set V : M := ⟨v, hEM v hv⟩ with hV
  have heqM : (ts.map fun t ↦ algebraMap N M (g t.2) * Y ^ t.1).sum =
      ∑ i ∈ sI, algebraMap N M (κ i) * ((U i)′ / U i) + V′ := Subtype.ext (by
    rw [hFM ts hts, heq, IntermediateField.coe_add, AddSubmonoidClass.coe_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hcu i hi
    simp only [hκ, hUdef, h1, h2, h3, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
    rfl)
  have ht := trace_form sI κ U hU0 V _ heqM
  refine ⟨m, ((Algebra.trace N M V : N) : L), fun i ↦ ((Algebra.norm N (U i) : N) : L), hm,
    SetLike.coe_mem _, fun i ↦ ⟨SetLike.coe_mem _, fun e ↦ ?_⟩, ?_⟩
  · exact (Algebra.norm_ne_zero_iff.mpr (hU0 i)) (Subtype.ext e)
  · rw [← hTr ts hts, ht, IntermediateField.coe_add, AddSubmonoidClass.coe_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [hκ, (hcu i hi).1, ↓reduceDIte]
    rfl

end Curve

set_option maxHeartbeats 1600000 in
-- the Liouville form over the constants of an elementary extension, then `core`
/-- **The projection on the terms `y^j`, `d ∣ j`**: on `yⁿ = G(x)` with `EigCurve.Hyp`, `d ∣ n`,
if `∑ₜ Rₜ y^{jₜ}` (`Rₜ ∈ Kc(x)`) has an elementary integral, so has `∑_{d ∣ jₜ} Rₜ y^{jₜ}`. -/
theorem proj_elem {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) {n : ℕ} {G P Θ : ℚ[X]}
    {fs : List (ℚ[X] × ℕ)} (h : EigCurve.Hyp n G P Θ fs) (hy : y ^ n = aeval x G)
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (d : ℕ) (hd : 0 < d) (hdn : d ∣ n)
    (ts : List (ℕ × E)) (hts : ∀ t ∈ ts, t.2 ∈ Kc⟮x⟯) :
    HasElementaryIntegral ((ts.map fun t ↦ t.2 * y ^ t.1).sum) →
    HasElementaryIntegral (((ts.filter fun t ↦ decide (d ∣ t.1)).map fun t ↦ t.2 * y ^ t.1).sum) := by
  classical
  intro hel
  obtain ⟨L, _, _, _, _, hE, g, hg⟩ := hel
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap E L).injective
  obtain ⟨ιL, sL, cL, u, v, hdata, hv, heq⟩ := liouville_strong hE _ g hg
  let Cc := constants L
  let _ : Differential Cc := ⟨0⟩
  have hDAc : DifferentialAlgebra Cc L := ⟨fun c ↦ c.2⟩
  have hcharC : CharZero Cc := ⟨fun a b h ↦ by
    have := congrArg (fun z : Cc ↦ (z : L)) h
    simpa using this⟩
  set jE := algebraMap E L with hjdef
  have hj : ∀ z : E, (jE z)′ = jE z′ := fun z ↦ deriv_algebraMap z
  have hCc : ∀ c : Cc, c′ = 0 := fun _ ↦ rfl
  have hxL : (jE x)′ = 1 := by rw [hj, hx, map_one]
  have hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L) := fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
  have hconstE : ∀ k : Kc, (jE (algebraMap Kc E k))′ = 0 := fun k ↦ by
    rw [hj, deriv_algebraMap, hC, map_zero, map_zero]
  let φ : Kc →+* Cc :=
    { toFun := fun k ↦ ⟨jE (algebraMap Kc E k), hconstE k⟩
      map_one' := by ext; simp
      map_mul' := fun u w ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun u w ↦ by ext; simp }
  have hφL : ∀ k : Kc, algebraMap Cc L (φ k) = jE (algebraMap Kc E k) := fun _ ↦ rfl
  -- `E` lands in `Cc⟮x⟯⟮y⟯`
  have hKx : ∀ w : E, w ∈ Kc⟮x⟯ → jE w ∈ Cc⟮jE x⟯ := by
    let T : IntermediateField Kc E :=
      { carrier := {w | jE w ∈ Cc⟮jE x⟯}
        mul_mem' := fun {a b} ha hb ↦ by
          simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; exact mul_mem ha hb
        one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; exact one_mem _
        add_mem' := fun {a b} ha hb ↦ by
          simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; exact add_mem ha hb
        zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact zero_mem _
        algebraMap_mem' := fun c ↦ by
          simp only [Set.mem_ofPred_eq]
          rw [← hφL]
          exact IntermediateField.algebraMap_mem _ _
        inv_mem' := fun a ha ↦ by
          simp only [Set.mem_ofPred_eq, map_inv₀] at ha ⊢; exact inv_mem ha }
    have hle : Kc⟮x⟯ ≤ T := by
      rw [adjoin_simple_le_iff]
      exact mem_adjoin_simple_self Cc (jE x)
    exact fun w hw ↦ hle hw
  have hEs : ∀ e : E, jE e ∈ Cc⟮jE x⟯⟮jE y⟯ := by
    let T : IntermediateField Kc⟮x⟯ E :=
      { carrier := {w | jE w ∈ Cc⟮jE x⟯⟮jE y⟯}
        mul_mem' := fun {a b} ha hb ↦ by
          simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; exact mul_mem ha hb
        one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; exact one_mem _
        add_mem' := fun {a b} ha hb ↦ by
          simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; exact add_mem ha hb
        zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact zero_mem _
        algebraMap_mem' := fun c ↦ by
          simp only [Set.mem_ofPred_eq]
          exact IntermediateField.algebraMap_mem (Cc⟮jE x⟯⟮jE y⟯)
            (⟨jE c, hKx c c.2⟩ : Cc⟮jE x⟯)
        inv_mem' := fun a ha ↦ by
          simp only [Set.mem_ofPred_eq, map_inv₀] at ha ⊢; exact inv_mem ha }
    have hle : Kc⟮x⟯⟮y⟯ ≤ T := by
      rw [adjoin_simple_le_iff]
      exact mem_adjoin_simple_self _ (jE y)
    exact fun e ↦ hle (hgen e)
  have hcf : ∀ w ∈ Differential.constField E L, w ∈ Cc⟮jE x⟯⟮jE y⟯ := by
    let N : IntermediateField E L :=
      { (Cc⟮jE x⟯⟮jE y⟯).toSubfield with algebraMap_mem' := hEs }
    have : Differential.constField E L ≤ N := adjoin_le_iff.mpr fun w hw ↦ by
      obtain ⟨c', rfl⟩ := hconst w hw
      exact IntermediateField.algebraMap_mem (Cc⟮jE x⟯⟮jE y⟯)
        (algebraMap Cc Cc⟮jE x⟯ c')
    exact fun w hw ↦ this hw
  -- the data over `Cc`
  set ψ := algebraMap ℚ Cc with hψ
  have hH := h.map ψ
  have hae : ∀ Q : ℚ[X], aeval (jE x) (Q.map ψ) = jE (aeval x Q) := by
    intro Q
    rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
    congr 1
    exact Subsingleton.elim _ _
  have hyL : jE y ^ n = aeval (jE x) (G.map ψ) := by rw [hae, ← hy, map_pow]
  have hsum : ∀ l : List (ℕ × E), jE ((l.map fun t ↦ t.2 * y ^ t.1).sum) =
      ((l.map fun t ↦ (t.1, jE t.2)).map fun t ↦ t.2 * jE y ^ t.1).sum := by
    intro l
    rw [map_list_sum, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    simp
  have hts' : ∀ t ∈ ts.map fun t ↦ (t.1, jE t.2), t.2 ∈ Cc⟮jE x⟯ := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact hKx _ (hts s hs)
  have heq' : ((ts.map fun t ↦ (t.1, jE t.2)).map fun t ↦ t.2 * jE y ^ t.1).sum =
      ∑ i ∈ sL, cL i * logDeriv (u i) + v′ := by
    rw [← hsum]
    exact heq
  obtain ⟨m, w, Nn, hm, hw, hNn, hfin⟩ := core hCc hconst hxL hH hyL d hd hdn _ hts' sL cL u v
    (fun i hi ↦ ⟨(hdata i hi).1, hcf _ (hdata i hi).2.1, (hdata i hi).2.2⟩) (hcf v hv) heq'
  -- `Cc(x, y^d)` lies in `E(Const L)`
  have hNc : ∀ z ∈ adjoin Cc ({jE x} ∪ {jE y ^ d} : Set L), z ∈ Differential.constField E L := by
    let N0 : IntermediateField Cc L :=
      { (Differential.constField E L).toSubfield with
        algebraMap_mem' := fun c ↦ mem_constField_of_deriv_eq_zero c.2 }
    have hle : adjoin Cc ({jE x} ∪ {jE y ^ d} : Set L) ≤ N0 := adjoin_le_iff.mpr (by
      rintro z (hz | hz)
      · rw [Set.mem_singleton_iff.mp hz]
        exact (Differential.constField E L).algebraMap_mem x
      · rw [Set.mem_singleton_iff.mp hz, ← map_pow]
        exact (Differential.constField E L).algebraMap_mem (y ^ d))
    exact fun z hz ↦ hle hz
  have hfilt : (ts.map fun t ↦ (t.1, jE t.2)).filter (fun t ↦ decide (d ∣ t.1)) =
      (ts.filter fun t ↦ decide (d ∣ t.1)).map fun t ↦ (t.1, jE t.2) := by
    rw [List.filter_map]
    rfl
  rw [hfilt, ← hsum] at hfin
  have hL : LiouvilleIn (Differential.constField E L) (algebraMap E L ((m : E) *
      ((ts.filter fun t ↦ decide (d ∣ t.1)).map fun t ↦ t.2 * y ^ t.1).sum)) :=
    ⟨ιL, sL, cL, Nn, w, fun i hi ↦ ⟨(hdata i hi).1, hNc _ (hNn i).1, (hNn i).2⟩, hNc _ hw, by
      rw [map_mul, map_natCast]
      exact hfin⟩
  have h1 := hasElementaryIntegral_of_liouvilleIn_constField _ hL
  have h2 := h1.const_mul (algebraMap Kc E ((m : Kc)⁻¹)) (by rw [deriv_algebraMap, hC, map_zero])
  rwa [map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm),
    one_mul] at h2

end KR221

end Uni
