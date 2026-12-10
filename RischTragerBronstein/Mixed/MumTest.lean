import RischTragerBronstein.Mixed.MumRed
import RischTragerBronstein.Computable.EuclidDegree

/-!
# The principality tests in Mumford form over a field (a109)

For a divisor `Γ = ∑ mᵢ (aᵢ, bᵢ)` on `y² = f` (`aᵢ` distinct, `2 bᵢ ≠ 0`) and its multiple `s Γ`,
with `U = ∏ (x − aᵢ)^{s mᵢ}` and `V` a branch modulo `U` (`U ∣ V² − f`, `V(aᵢ) = bᵢ`):

* `s Γ` is principal iff some `(A, B) ≠ 0` with the pole bounds has `U ∣ A + B V`
  (`MR.principal_of_mum`, and the converse **`mum_of_principal`**, by the uniqueness of branch
  jets and the coprimality of the factors);
* `negTest`: the columns `xⁱ mod U` (`2i ≤ T`) and `xⁱ V mod U` (`2i + d ≤ T`) of full rank
  (`rankFull`): no such `(A, B)` (**`negTest_sound`**), so `s Γ` is not principal
  (**`not_principal_of_negTest`**);
* `posTest`: a proposed `(A, B)` checked, the two divisibilities by proposed quotients
  (one product each: `O(deg U²)`) (**`principal_of_posTest`**).

`U` is computed from lists of roots grouped by components (`umod`, **`toPoly_umod`**), and
**`prod_fibres`** identifies it with the product over any family whose fibres are those lists.
-/

open Polynomial CPoly

namespace Sup.MO

section Gen

variable {k : Type*} [Field k]

/-- **The converse of the Mumford test at one point.** -/
theorem mum_of_vanish (f : k[X]) (a b : k) (ℓ : ℕ) (V : k[X]) (h2b : (2 : k) * b ≠ 0)
    (hV : (X - C a) ^ ℓ ∣ V ^ 2 - f) (hVb : V.eval a = b) (A B : k[X])
    (hW : VanishAtN f 2 (C A + C B * X) a b ℓ) : (X - C a) ^ ℓ ∣ A + B * V := by
  obtain ⟨V', hV', hd⟩ := hW
  have hbr : IsBranchN f 2 a b ℓ (V.comp (X + C a)) := by
    refine ⟨by rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add, hVb],
      ?_⟩
    obtain ⟨G, hG⟩ := hV
    refine ⟨G.comp (X + C a), ?_⟩
    rw [← pow_comp, ← sub_comp, hG, mul_comp, pow_comp, sub_comp, X_comp, C_comp,
      add_sub_cancel_right]
  have hu : IsUnit (((2 : ℕ) : k) * b ^ (2 - 1)) := by
    rw [Nat.cast_ofNat, pow_one]
    exact h2b.isUnit
  have hcong := branchN_unique (by norm_num) hu hV' hbr
  have h1 := dvd_sub hd (jetN_congr (C A + C B * X) a hcong)
  rw [sub_sub_cancel] at h1
  have hj : jetN (C A + C B * X) a (V.comp (X + C a)) = (A + B * V).comp (X + C a) := by
    simp only [jetN, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      coe_compRingHom, eval_add, eval_mul, eval_C, eval_X, add_comp, mul_comp]
  rw [hj] at h1
  obtain ⟨G, hG⟩ := h1
  refine ⟨G.comp (X - C a), ?_⟩
  have e0 : (X + C a).comp (X - C a) = X := by simp
  have e : A + B * V = ((A + B * V).comp (X + C a)).comp (X - C a) := by
    rw [comp_assoc, e0, comp_X]
  rw [e, hG, mul_comp, pow_comp, X_comp]

/-- A bivariate polynomial with the pole bounds of `PrincipalMulN` (`n = 2`) is `A + B y`. -/
lemma eq_lin_of_bounds {W : k[X][X]} {d T : ℕ}
    (hWs : ∀ j a, (W.coeff j).coeff a ≠ 0 → j < 2 ∧ 2 * a + d * j ≤ T) :
    W = C (W.coeff 0) + C (W.coeff 1) * X := by
  ext1 j
  rcases j with _ | _ | j
  · simp
  · simp [coeff_C]
  · have h0 : W.coeff (j + 2) = 0 := by
      ext1 a
      by_contra h
      have := (hWs (j + 2) a h).1
      omega
    rw [h0]
    simp [coeff_C, coeff_C_mul_X]

/-- **Principal implies the Mumford congruence.** -/
theorem mum_of_principal (f : k[X]) {r : ℕ} (a b : Fin r → k) (mu : Fin r → ℕ) (s d : ℕ)
    (V : k[X]) (ha : Function.Injective a) (hb : ∀ q, (2 : k) * b q ≠ 0)
    (hV : (∏ q, (X - C (a q)) ^ (s * mu q)) ∣ V ^ 2 - f) (hVb : ∀ q, V.eval (a q) = b q)
    (h : PrincipalMulN f 2 d a b mu s) :
    ∃ A B : k[X], (A ≠ 0 ∨ B ≠ 0) ∧ (∏ q, (X - C (a q)) ^ (s * mu q)) ∣ A + B * V ∧
      (∀ i, A.coeff i ≠ 0 → 2 * i ≤ s * ∑ q, mu q) ∧
      (∀ i, B.coeff i ≠ 0 → 2 * i + d ≤ s * ∑ q, mu q) := by
  obtain ⟨W, hW0, hWs, hWv⟩ := h
  have hW := eq_lin_of_bounds hWs
  refine ⟨W.coeff 0, W.coeff 1, ?_, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · by_contra hc
    push_neg at hc
    apply hW0
    rw [hW, hc.1, hc.2]
    simp
  · refine Fintype.prod_dvd_of_coprime
      (fun i j hij ↦ (pairwise_coprime_X_sub_C ha hij).pow) fun q ↦ ?_
    have hq := hWv q
    rw [hW] at hq
    exact mum_of_vanish f (a q) (b q) (s * mu q) V (hb q)
      ((Finset.dvd_prod_of_mem (fun q ↦ (X - C (a q)) ^ (s * mu q)) (Finset.mem_univ q)).trans hV)
      (hVb q) _ _ hq
  · have := hWs 0 i hi
    simpa using this.2
  · have := hWs 1 i hi
    simpa using this.2

/-- **No Mumford solution: not principal.** -/
theorem not_principal_of_mum (f : k[X]) {r : ℕ} (a b : Fin r → k) (mu : Fin r → ℕ) (s d : ℕ)
    (V : k[X]) (ha : Function.Injective a) (hb : ∀ q, (2 : k) * b q ≠ 0)
    (hV : (∏ q, (X - C (a q)) ^ (s * mu q)) ∣ V ^ 2 - f) (hVb : ∀ q, V.eval (a q) = b q)
    (hno : ∀ A B : k[X], (∏ q, (X - C (a q)) ^ (s * mu q)) ∣ A + B * V →
      (∀ i, A.coeff i ≠ 0 → 2 * i ≤ s * ∑ q, mu q) →
      (∀ i, B.coeff i ≠ 0 → 2 * i + d ≤ s * ∑ q, mu q) → A = 0 ∧ B = 0) :
    ¬ PrincipalMulN f 2 d a b mu s := by
  intro h
  obtain ⟨A, B, h0, hd, hA, hB⟩ := mum_of_principal f a b mu s d V ha hb hV hVb h
  obtain ⟨hA0, hB0⟩ := hno A B hd hA hB
  rcases h0 with h0 | h0
  · exact h0 hA0
  · exact h0 hB0

end Gen

/-! ### Products grouped by components -/

section Prod

variable {k : Type*} [Field k] [DecidableEq k]

/-- `(x − r)^e`. -/
def linPow (r : k) (e : ℕ) : CPoly k := Sup.powC [-r, 1] e

lemma toPoly_linPow (r : k) (e : ℕ) : toPoly (linPow r e) = (X - C r) ^ e := by
  rw [linPow, Sup.toPoly_powC]
  congr 1
  simp [toPoly_cons, toPoly_nil, sub_eq_add_neg, add_comm]

/-- `∏ (x − r)^e` over a list. -/
def prodPows (l : List k) (e : ℕ) : CPoly k := l.foldr (fun r acc ↦ mul (linPow r e) acc) [1]

lemma toPoly_prodPows (l : List k) (e : ℕ) :
    toPoly (prodPows l e) = (l.map fun r ↦ (X - C r) ^ e).prod := by
  induction l with
  | nil => simp [prodPows, toPoly_cons, toPoly_nil]
  | cons r l ih =>
    simp only [prodPows, List.foldr_cons, toPoly_mul, toPoly_linPow, List.map_cons,
      List.prod_cons]
    rw [← ih]
    rfl

/-- **`U`**: `∏ⱼ ∏_{r ∈ rz j} (x − r)^{E j}`, `j < n`. -/
def umod (n : ℕ) (rz : ℕ → List k) (E : ℕ → ℕ) : CPoly k :=
  (List.range n).foldr (fun j acc ↦ mul (prodPows (rz j) (E j)) acc) [1]

lemma foldr_mul_toPoly (l : List ℕ) (h : ℕ → CPoly k) :
    toPoly (l.foldr (fun j acc ↦ mul (h j) acc) [1]) = (l.map fun j ↦ toPoly (h j)).prod := by
  induction l with
  | nil => simp [toPoly_cons, toPoly_nil]
  | cons j l ih => simp only [List.foldr_cons, toPoly_mul, ih, List.map_cons, List.prod_cons]

lemma prod_range_list {M : Type*} [CommMonoid M] (n : ℕ) (h : ℕ → M) :
    ((List.range n).map h).prod = ∏ j ∈ Finset.range n, h j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih,
      Finset.prod_range_succ]; simp

lemma toPoly_umod (n : ℕ) (rz : ℕ → List k) (E : ℕ → ℕ) :
    toPoly (umod n rz E) = ∏ j ∈ Finset.range n, ((rz j).map fun r ↦ (X - C r) ^ E j).prod := by
  rw [umod, foldr_mul_toPoly, prod_range_list]
  simp only [toPoly_prodPows]

/-- **A product over a family whose fibres are the lists.** -/
theorem prod_fibres {r n : ℕ} (a : Fin r → k) (κ : Fin r → ℕ) (hκ : ∀ q, κ q < n)
    (rz : ℕ → List k) (hnd : ∀ j < n, (rz j).Nodup)
    (himg : ∀ j < n, (Finset.univ.filter fun q ↦ κ q = j).image a = (rz j).toFinset)
    (hinj : Function.Injective a) {M : Type*} [CommMonoid M] (g : ℕ → k → M) :
    ∏ q, g (κ q) (a q) = ∏ j ∈ Finset.range n, ((rz j).map (g j)).prod := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range n) (g := κ)
    (fun q _ ↦ Finset.mem_range.mpr (hκ q))]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  have e1 : ∏ q ∈ Finset.univ.filter (fun q ↦ κ q = j), g (κ q) (a q) =
      ∏ q ∈ Finset.univ.filter (fun q ↦ κ q = j), g j (a q) :=
    Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
  rw [e1, ← Finset.prod_image (f := g j) (fun x _ y _ h ↦ hinj h), himg j hj',
    List.prod_toFinset _ (hnd j hj')]

/-- **The sum of the multiplicities over the fibres.** -/
theorem sum_fibres {r n : ℕ} (a : Fin r → k) (κ : Fin r → ℕ) (hκ : ∀ q, κ q < n)
    (rz : ℕ → List k) (hnd : ∀ j < n, (rz j).Nodup)
    (himg : ∀ j < n, (Finset.univ.filter fun q ↦ κ q = j).image a = (rz j).toFinset)
    (hinj : Function.Injective a) (M : ℕ → ℕ) :
    ∑ q, M (κ q) = ∑ j ∈ Finset.range n, (rz j).length * M j := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range n) (g := κ)
    (fun q _ ↦ Finset.mem_range.mpr (hκ q))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  have e1 : ∑ q ∈ Finset.univ.filter (fun q ↦ κ q = j), M (κ q) =
      ∑ q ∈ Finset.univ.filter (fun q ↦ κ q = j), M j :=
    Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
  rw [e1, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [← Finset.card_image_of_injective _ hinj, himg j hj', List.toFinset_card_of_nodup (hnd j hj')]

end Prod

/-! ### The two tests -/

section Tests

variable {k : Type*} [Field k] [DecidableEq k]

/-- The columns of the negative test: `xⁱ mod U` (`i < nA`), `xⁱ V mod U` (`i < nB`). -/
def negCols (U V : CPoly k) (nA nB : ℕ) : List (CPoly k) :=
  (List.range nA).map (fun i ↦ (divMod (CPoly.monomial i 1) U).2) ++
    (List.range nB).map (fun i ↦ (divMod (mul (CPoly.monomial i 1) V) U).2)

/-- The pole bound counts. -/
def nAOf (T : ℕ) : ℕ := T / 2 + 1
def nBOf (T d : ℕ) : ℕ := if d ≤ T then (T - d) / 2 + 1 else 0

/-- **The negative test**: `V` a branch modulo `U` is checked separately; here, the columns of
full rank and of degree `< deg U`. -/
def negTest (U V : CPoly k) (T d : ℕ) : Bool :=
  let cols := negCols U V (nAOf T) (nBOf T d)
  !isZero U && cols.all (fun c ↦ decide ((trim c).length < (trim U).length)) &&
    rankFull cols.length cols

lemma lcombS_append (cs₁ cs₂ : List k) (vs₁ vs₂ : List (CPoly k)) (h : cs₁.length = vs₁.length) :
    lcombS (RingHom.id k) (cs₁ ++ cs₂) (vs₁ ++ vs₂) =
      lcombS (RingHom.id k) cs₁ vs₁ + lcombS (RingHom.id k) cs₂ vs₂ := by
  simp only [lcombS, List.zipWith_append h, List.sum_append]

lemma lcombS_range (n : ℕ) (c : ℕ → k) (v : ℕ → CPoly k) :
    lcombS (RingHom.id k) ((List.range n).map c) ((List.range n).map v) =
      ∑ i ∈ Finset.range n, C (c i) * toPoly (v i) := by
  simp only [lcombS, List.zipWith_map, Polynomial.map_id]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.zipWith_append (by simp), List.sum_append, ih,
      Finset.sum_range_succ]
    simp

lemma coeff_zero_of_ge {P : k[X]} {T b n : ℕ} (hn : n = T / 2 + 1)
    (h : ∀ i, P.coeff i ≠ 0 → 2 * i + b ≤ T) : ∀ i, n ≤ i → P.coeff i = 0 := by
  intro i hi
  by_contra hc
  have := h i hc
  omega

lemma eq_sum_of_coeff {P : k[X]} {n : ℕ} (h : ∀ i, n ≤ i → P.coeff i = 0) :
    P = ∑ i ∈ Finset.range n, C (P.coeff i) * X ^ i := by
  ext i
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hi
  · rfl
  · exact h i (not_lt.mp (by simpa using hi))

lemma degree_lt_of_trim {c U : CPoly k} (h : (trim c).length < (trim U).length) :
    (toPoly c).degree < (toPoly U).natDegree := by
  have hU : trim U ≠ [] := by
    intro h0; rw [h0] at h; simp at h
  have hUl := length_trim hU
  by_cases hc : trim c = []
  · have : toPoly c = 0 := by rw [← toPoly_trim, hc]; rfl
    rw [this, degree_zero]
    exact WithBot.bot_lt_coe _
  · have hcl := length_trim hc
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast (by omega :
      (toPoly c).natDegree < (toPoly U).natDegree))

set_option maxHeartbeats 1600000 in
/-- **The negative test is sound**: no `(A, B)` with the pole bounds and `U ∣ A + B V`. -/
theorem negTest_sound (U V : CPoly k) (T d : ℕ) (h : negTest U V T d = true) (A B : k[X])
    (hd : toPoly U ∣ A + B * toPoly V) (hA : ∀ i, A.coeff i ≠ 0 → 2 * i ≤ T)
    (hB : ∀ i, B.coeff i ≠ 0 → 2 * i + d ≤ T) : A = 0 ∧ B = 0 := by
  classical
  simp only [negTest, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨hU0, hdeg⟩, hrk⟩ := h
  set nA := nAOf T with hnA
  set nB := nBOf T d with hnB
  have hA0 : ∀ i, nA ≤ i → A.coeff i = 0 :=
    coeff_zero_of_ge (b := 0) rfl (fun i hi ↦ by simpa using hA i hi)
  have hB0 : ∀ i, nB ≤ i → B.coeff i = 0 := by
    intro i hi
    by_contra hc
    have := hB i hc
    simp only [hnB, nBOf] at hi
    split_ifs at hi with hdT <;> omega
  set cs := (List.range nA).map A.coeff ++ (List.range nB).map B.coeff with hcs
  have hlen : cs.length = (negCols U V nA nB).length := by simp [hcs, negCols]
  set A' := ∑ i ∈ Finset.range nA, C (A.coeff i) * X ^ i with hA'
  set B' := ∑ i ∈ Finset.range nB, C (B.coeff i) * X ^ i with hB'
  have hAs : A' = A := (eq_sum_of_coeff hA0).symm
  have hBs : B' = B := (eq_sum_of_coeff hB0).symm
  have e1 : ∀ i, toPoly (divMod (CPoly.monomial i 1) U).2 =
      X ^ i - toPoly (divMod (CPoly.monomial i 1) U).1 * toPoly U := fun i ↦ by
    have := divMod_spec (CPoly.monomial i 1) U
    rw [toPoly_monomial, map_one, one_mul] at this
    rw [this]; ring
  have e2 : ∀ i, toPoly (divMod (mul (CPoly.monomial i 1) V) U).2 =
      X ^ i * toPoly V - toPoly (divMod (mul (CPoly.monomial i 1) V) U).1 * toPoly U :=
    fun i ↦ by
      have := divMod_spec (mul (CPoly.monomial i 1) V) U
      rw [toPoly_mul, toPoly_monomial, map_one, one_mul] at this
      rw [this]; ring
  have hL : lcombS (RingHom.id k) cs (negCols U V nA nB) =
      A' + B' * toPoly V - (∑ i ∈ Finset.range nA, C (A.coeff i) *
        toPoly (divMod (CPoly.monomial i 1) U).1 +
        ∑ i ∈ Finset.range nB, C (B.coeff i) * toPoly (divMod (mul (CPoly.monomial i 1) V) U).1) *
        toPoly U := by
    rw [hcs, negCols, lcombS_append _ _ _ _ (by simp), lcombS_range, lcombS_range]
    have h1 : ∑ i ∈ Finset.range nA, C (A.coeff i) * toPoly (divMod (CPoly.monomial i 1) U).2 =
        A' - (∑ i ∈ Finset.range nA, C (A.coeff i) *
          toPoly (divMod (CPoly.monomial i 1) U).1) * toPoly U := by
      rw [hA', Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [e1]; ring
    have h2 : ∑ i ∈ Finset.range nB, C (B.coeff i) *
        toPoly (divMod (mul (CPoly.monomial i 1) V) U).2 =
        B' * toPoly V - (∑ i ∈ Finset.range nB, C (B.coeff i) *
          toPoly (divMod (mul (CPoly.monomial i 1) V) U).1) * toPoly U := by
      rw [hB', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [e2]; ring
    rw [h1, h2]
    ring
  rw [hAs, hBs] at hL
  have hdvd : toPoly U ∣ lcombS (RingHom.id k) cs (negCols U V nA nB) := by
    rw [hL]
    exact dvd_sub hd (dvd_mul_left _ _)
  have hdegL : (lcombS (RingHom.id k) cs (negCols U V nA nB)).degree < (toPoly U).natDegree := by
    have hmem : ∀ c ∈ negCols U V nA nB, toPoly c ∈ degreeLT k (toPoly U).natDegree := by
      intro c hc
      rw [mem_degreeLT]
      exact degree_lt_of_trim (hdeg c hc)
    have : lcombS (RingHom.id k) cs (negCols U V nA nB) ∈ degreeLT k (toPoly U).natDegree := by
      unfold lcombS
      refine list_sum_mem ?_
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.getElem_zipWith, Polynomial.map_id]
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (hmem _ (List.getElem_mem _))
    exact mem_degreeLT.mp this
  have hUne : toPoly U ≠ 0 := fun h0 ↦ by
    rw [← isZero_iff] at h0; rw [h0] at hU0; cases hU0
  have hz : lcombS (RingHom.id k) cs (negCols U V nA nB) = 0 :=
    eq_zero_of_dvd_of_degree_lt hdvd (hdegL.trans_le (degree_eq_natDegree hUne).ge)
  have hall := rankFull_indep _ _ hrk cs hlen hz
  have hAz : ∀ i < nA, A.coeff i = 0 := fun i hi ↦
    hall _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  have hBz : ∀ i < nB, B.coeff i = 0 := fun i hi ↦
    hall _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  constructor
  · ext i
    rw [coeff_zero]
    rcases Nat.lt_or_ge i nA with hi | hi
    · exact hAz i hi
    · exact hA0 i hi
  · ext i
    rw [coeff_zero]
    rcases Nat.lt_or_ge i nB with hi | hi
    · exact hBz i hi
    · exact hB0 i hi

/-- **The positive test**: the branch `V` and the proposed `(A, B)`. -/
def posTest (f U V A B Q1 Q2 : CPoly k) (T d : ℕ) : Bool :=
  decide (trim (sub (mul V V) f) = trim (mul Q1 U)) &&
    decide (trim (add A (mul B V)) = trim (mul Q2 U)) &&
    (!isZero A || !isZero B) && (isZero A || decide (2 * (trim A).length ≤ T + 2)) &&
    (isZero B || decide (2 * (trim B).length + d ≤ T + 2))

lemma dvd_of_rem {P U : CPoly k} (h : isZero (divMod P U).2 = true) : toPoly U ∣ toPoly P := by
  have := divMod_spec P U
  rw [(isZero_iff _).mp h, add_zero] at this
  exact ⟨_, by rw [this, mul_comm]⟩

lemma coeff_bound {A : CPoly k} {T b : ℕ} (h : isZero A = true ∨ 2 * (trim A).length + b ≤ T + 2) :
    ∀ i, (toPoly A).coeff i ≠ 0 → 2 * i + b ≤ T := by
  intro i hi
  rcases h with h | h
  · exact absurd (by rw [(isZero_iff _).mp h, coeff_zero]) hi
  · have htr : trim A ≠ [] := fun h0 ↦ hi (by rw [← toPoly_trim, h0]; rfl)
    have hl := length_trim htr
    have : i ≤ (toPoly A).natDegree := le_natDegree_of_ne_zero hi
    omega

/-- **The positive test is sound.** -/
theorem principal_of_posTest (f : CPoly k) {r : ℕ} (a b : Fin r → k) (mu : Fin r → ℕ) (s d : ℕ)
    (U V A B Q1 Q2 : CPoly k) (hU : ∏ q, (X - C (a q)) ^ (s * mu q) = toPoly U)
    (hVb : ∀ q, (toPoly V).eval (a q) = b q)
    (h : posTest f U V A B Q1 Q2 (s * ∑ q, mu q) d = true) :
    PrincipalMulN (toPoly f) 2 d a b mu s := by
  simp only [posTest, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hV, hAB⟩, h0⟩, hA⟩, hB⟩ := h
  have hV' : toPoly U ∣ toPoly (sub (mul V V) f) :=
    ⟨toPoly Q1, by rw [← toPoly_trim, hV, toPoly_trim, toPoly_mul, mul_comm]⟩
  have hAB' : toPoly U ∣ toPoly (add A (mul B V)) :=
    ⟨toPoly Q2, by rw [← toPoly_trim, hAB, toPoly_trim, toPoly_mul, mul_comm]⟩
  rw [toPoly_sub, toPoly_mul] at hV'
  rw [toPoly_add, toPoly_mul] at hAB'
  refine MR.principal_of_mum (toPoly f) a b mu s d (toPoly V) (toPoly A) (toPoly B)
    (by rw [hU, sq]; exact hV') hVb (by rw [hU]; exact hAB') ?_
    (fun i hi ↦ by simpa using coeff_bound (b := 0) (by simpa using hA) i hi)
    (coeff_bound hB)
  rcases h0 with h0 | h0
  · left; intro h1; rw [← isZero_iff] at h1; rw [h1] at h0; cases h0
  · right; intro h1; rw [← isZero_iff] at h1; rw [h1] at h0; cases h0

/-- **The negative test gives a non-principal multiple.** -/
theorem not_principal_of_negTest (f : CPoly k) {r : ℕ} (a b : Fin r → k) (mu : Fin r → ℕ)
    (s d : ℕ) (U V : CPoly k) (ha : Function.Injective a) (hb : ∀ q, (2 : k) * b q ≠ 0)
    (hU : ∏ q, (X - C (a q)) ^ (s * mu q) = toPoly U)
    (hV : isZero (divMod (sub (mul V V) f) U).2 = true)
    (hVb : ∀ q, (toPoly V).eval (a q) = b q)
    (h : negTest U V (s * ∑ q, mu q) d = true) :
    ¬ PrincipalMulN (toPoly f) 2 d a b mu s := by
  have hV' := dvd_of_rem hV
  rw [toPoly_sub, toPoly_mul] at hV'
  refine not_principal_of_mum (toPoly f) a b mu s d (toPoly V) ha hb
    (by rw [hU, sq]; exact hV') hVb ?_
  intro A B hd hA hB
  rw [hU] at hd
  exact negTest_sound U V _ d h A B hd hA hB

end Tests

end Sup.MO
