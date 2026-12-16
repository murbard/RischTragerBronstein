import RischTragerBronstein.Mixed.KYRelNegMain
import RischTragerBronstein.Mixed.PellDCheck
import RischTragerBronstein.Mixed.KXPellDDecide
import RischTragerBronstein.Elementary.AlgDeriv

/-!
# Higher-Order Superelliptic Picard–Fuchs / Gauss–Manin Independence Certificates

For a superelliptic Kummer curve `yⁿ = A(t)` (`n ≥ 2`, `deg A = d ≥ 1`, `gcd(n, d) = 1`) over a
differential base field `(C, ′)` of characteristic zero, the logarithmic differentials `dlog u` of
principal divisor witnesses `u = W(t, y)` decompose into `ζₙ`-eigenspaces `1 ≤ k < n` (`w = n − k`).
On each eigenspace, compatibility `[∂_t, δ_C] = 0` of the `t`-derivation and coefficientwise base
derivation induces the first-order polynomial Picard–Fuchs / Gauss–Manin linear differential system

  `(L_{n,w})   n A · δS − w (δA) · S = T · (n A · Q′ − w A′ · Q)`

with `deg S < g_w + r`, `deg Q ≤ g_w` (`g_w = ⌊w · d / n⌋`, `T = ∏_{l=1}^r (t − c_l)` at distinct
constant abscissae `c_l`), and point evaluations

  `S(c_l) = (∏_{i ≠ l} (c_l − c_i)) · b_l^w · ∑_{s=0}^{n-1} m_{l,s} ζ^{s w}`.

* `SupManin.sup_multi`: proves `(L_{n,w})`, degree bounds, and evaluation formula from any
  `Sup.PrincipalMulN` witness over `(K, ′)` containing a primitive `n`-th root of unity `ζ`.
* `SupManin.SupDer`, `SupManin.SupDer.sound`: prolongation calculus of derivable linear rows on
  `S`, proving `sup_principal_none`.
* `SupManin.supDChk`, `SupManin.supDChk_sound`, `SupManin.supDSearch`: executable code-field
  verifier and Gaussian-elimination prolongation search (accelerated via `PellManin.Fast.ops` over
  `ℚ(x)`).
* `Curves.MT.kySupIndepCert`, `Curves.MT.MTower.kySupIndepCert_sound`,
  `Curves.MT.MTower.kySupIndep_not_elementary`: unconditional soundness of non-vanishing Manin
  image (`∀ N av, 1 ≤ N → ¬ PrincipalMulN …` and `¬ HasElementaryIntegral …`), generalizing
  `KYIndep3*` (`n = 3, deg A = 2`) to `n = 3, 4, 6` and general `deg A`.
* `Curves.MT.MKTsup`: named `Prop` hypothesis parameter (never an axiom) for conditional
  completeness.
-/

open Polynomial Differential IntermediateField CPoly CPoly.Kron

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false

namespace SupManin

open PellManin

/-! ### Bivariate norm, adjugate, and weighted degree on `Yⁿ = A(X)` -/

section Norm

variable {K : Type*} [Field K] [CharZero K]

/-- Sheet twist `Y ↦ ζˢ Y` on `K[X][Y]`. -/
noncomputable def twistY (ζ : K) (s : ℕ) (W : K[X][X]) : K[X][X] :=
  W.comp (C (C (ζ ^ s)) * X)

lemma twistY_zero (ζ : K) (W : K[X][X]) : twistY ζ 0 W = W := by
  simp [twistY]

lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (c : R) (W : R[X]) (i : ℕ) :
    (W.comp (C c * X)).coeff i = c ^ i * W.coeff i := by
  induction W using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [add_comp, coeff_add, coeff_add, hP, hQ, mul_add]
  | monomial k a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial,
      coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp

lemma coeff_twistY (ζ : K) (s : ℕ) (W : K[X][X]) (i : ℕ) :
    (twistY ζ s W).coeff i = C (ζ ^ (s * i)) * W.coeff i := by
  unfold twistY
  rw [coeff_comp_C_mul_X, ← C_pow, ← pow_mul]

lemma jetN_add' {R : Type*} [CommRing R] (P Q : R[X][X]) (α : R) (V : R[X]) :
    Sup.jetN (P + Q) α V = Sup.jetN P α V + Sup.jetN Q α V :=
  Sup.jetN_add P Q α V

lemma jetN_sub {R : Type*} [CommRing R] (P Q : R[X][X]) (α : R) (V : R[X]) :
    Sup.jetN (P - Q) α V = Sup.jetN P α V - Sup.jetN Q α V := by
  simp [Sup.jetN, Polynomial.map_sub, eval_sub]

lemma jetN_mul {R : Type*} [CommRing R] (P Q : R[X][X]) (α : R) (V : R[X]) :
    Sup.jetN (P * Q) α V = Sup.jetN P α V * Sup.jetN Q α V := by
  simp [Sup.jetN, Polynomial.map_mul, eval_mul]

lemma jetN_C {R : Type*} [CommRing R] (p : R[X]) (α : R) (V : R[X]) :
    Sup.jetN (C p : R[X][X]) α V = p.comp (X + C α) := by
  simp [Sup.jetN]

lemma jetN_X {R : Type*} [CommRing R] (α : R) (V : R[X]) :
    Sup.jetN (X : R[X][X]) α V = V := by
  simp [Sup.jetN]

lemma jetN_X_pow {R : Type*} [CommRing R] (k : ℕ) (α : R) (V : R[X]) :
    Sup.jetN ((X : R[X][X]) ^ k) α V = V ^ k := by
  simp [Sup.jetN]

lemma jetN_prod {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → R[X][X])
    (α : R) (V : R[X]) :
    Sup.jetN (∏ i ∈ s, f i) α V = ∏ i ∈ s, Sup.jetN (f i) α V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Sup.jetN]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, jetN_mul, ih]

lemma jetN_twistY (ζ : K) (s : ℕ) (W : K[X][X]) (α : K) (V : K[X]) :
    Sup.jetN (twistY ζ s W) α V = Sup.jetN W α (C (ζ ^ s) * V) := by
  induction W using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [twistY, add_comp] at hP hQ ⊢
    rw [Sup.jetN_add, Sup.jetN_add, hP, hQ]
  | monomial i p =>
    have hm : (monomial i p : K[X][X]) = C p * X ^ i := by rw [C_mul_X_pow_eq_monomial]
    rw [hm, twistY, mul_comp, pow_comp, C_comp, X_comp]
    simp only [Sup.jetN, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      coe_compRingHom, C_comp, eval_mul, eval_pow, eval_C, eval_X]

/-- Product of all `n` sheet twists `∏_{s<n} W(X, ζˢ Y)`. -/
noncomputable def prodTwist (ζ : K) (n : ℕ) (W : K[X][X]) : K[X][X] :=
  ∏ s ∈ Finset.range n, twistY ζ s W

/-- Adjugate polynomial `(∏_{1 ≤ s < n} W(X, ζˢ Y)) %ₘ (Yⁿ − A)`. -/
noncomputable def adjSup (ζ : K) (n : ℕ) (A : K[X]) (W : K[X][X]) : K[X][X] :=
  (∏ s ∈ (Finset.range n).erase 0, twistY ζ s W) %ₘ (X ^ n - C A)

lemma prod_comp_aux {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (Q : R[X]) : (∏ i ∈ s, f i).comp Q = ∏ i ∈ s, (f i).comp Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, mul_comp, ih, Finset.prod_insert ha]

lemma prodTwist_invariant {ζ : K} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (W : K[X][X]) :
    (prodTwist ζ n W).comp (C (C ζ) * X) = prodTwist ζ n W := by
  unfold prodTwist
  rw [prod_comp_aux]
  have hstep : ∀ s, (twistY ζ s W).comp (C (C ζ) * X) = twistY ζ (s + 1) W := fun s ↦ by
    unfold twistY
    rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, ← C_mul, ← pow_succ]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.prod_range_succ]
  have hlast : (twistY ζ m W).comp (C (C ζ) * X) = twistY ζ 0 W := by
    rw [hstep m]
    unfold twistY
    rw [hζ.pow_eq_one, pow_zero]
  rw [hlast, Finset.prod_range_succ']
  congr 1
  exact Finset.prod_congr rfl fun s _ ↦ hstep s

lemma prodTwist_coeff_eq_zero {ζ : K} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (W : K[X][X]) {m : ℕ} (hm : ¬ n ∣ m) :
    (prodTwist ζ n W).coeff m = 0 := by
  have hinv := congrArg (fun P : K[X][X] ↦ P.coeff m) (prodTwist_invariant hn hζ W)
  rw [coeff_comp_C_mul_X, ← C_pow] at hinv
  have hne : ζ ^ m ≠ 1 := fun h1 ↦ hm (hζ.dvd_of_pow_eq_one m h1)
  have h0 : C (ζ ^ m - 1) * (prodTwist ζ n W).coeff m = 0 := by
    rw [C_sub, C_1, sub_mul, one_mul, hinv, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (C_ne_zero.mpr (sub_ne_zero.mpr hne))

/-- Norm of `W(X, Y)` on `Yⁿ = A(X)` in `K[X]`. -/
noncomputable def normSup (ζ : K) (n : ℕ) (A : K[X]) (W : K[X][X]) : K[X] :=
  ∑ j ∈ Finset.range ((prodTwist ζ n W).natDegree / n + 1),
    (prodTwist ζ n W).coeff (n * j) * A ^ j

lemma dvd_X_pow_mul_sub_C_pow {R : Type*} [CommRing R] (n : ℕ) (A : R) :
    ∀ j : ℕ, (X ^ n - C A : R[X]) ∣ (X ^ (n * j) - C (A ^ j))
  | 0 => by simp
  | j + 1 => by
    have h1 : (X ^ (n * (j + 1)) - C (A ^ (j + 1)) : R[X]) =
        X ^ (n * j) * (X ^ n - C A) + C A * (X ^ (n * j) - C (A ^ j)) := by
      rw [Nat.mul_succ, pow_add, pow_succ', C_mul]
      ring
    rw [h1]
    exact dvd_add (dvd_mul_left _ _) (Dvd.dvd.mul_left (dvd_X_pow_mul_sub_C_pow n A j) _)

lemma prodTwist_eq_sum_mul {ζ : K} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (W : K[X][X]) :
    prodTwist ζ n W =
      ∑ j ∈ Finset.range ((prodTwist ζ n W).natDegree / n + 1),
        C ((prodTwist ζ n W).coeff (n * j)) * X ^ (n * j) := by
  set PiW := prodTwist ζ n W
  apply Polynomial.ext; intro m
  rw [finsetSum_coeff]
  by_cases hd : n ∣ m
  · obtain ⟨j₀, rfl⟩ := hd
    by_cases hj : j₀ < PiW.natDegree / n + 1
    · rw [Finset.sum_eq_single j₀]
      · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro j _ hne
        rw [coeff_C_mul, coeff_X_pow, if_neg (fun h ↦ hne (Nat.eq_of_mul_eq_mul_left hn h).symm),
          mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr hj) hmem
    · rw [Finset.sum_eq_zero]
      · refine coeff_eq_zero_of_natDegree_lt ?_
        have h1 : PiW.natDegree < n * (PiW.natDegree / n + 1) :=
          Nat.lt_mul_div_succ _ hn
        have h2 : n * (PiW.natDegree / n + 1) ≤ n * j₀ := Nat.mul_le_mul_left n (by omega)
        omega
      · intro j hj'
        have hne : n * j₀ ≠ n * j := fun h ↦ hj (by
          have := Nat.eq_of_mul_eq_mul_left hn h; subst this; exact Finset.mem_range.mp hj')
        rw [coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]
  · rw [prodTwist_coeff_eq_zero hn hζ W hd, Finset.sum_eq_zero]
    intro j _
    have hne : m ≠ n * j := fun h ↦ hd ⟨j, h⟩
    rw [coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]

lemma mod_dvd_prodTwist_sub_norm {ζ : K} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (A : K[X]) (W : K[X][X]) :
    (X ^ n - C A : K[X][X]) ∣ prodTwist ζ n W - C (normSup ζ n A W) := by
  have heq : prodTwist ζ n W - C (normSup ζ n A W) =
      ∑ j ∈ Finset.range ((prodTwist ζ n W).natDegree / n + 1),
        C ((prodTwist ζ n W).coeff (n * j)) * (X ^ (n * j) - C (A ^ j)) := by
    conv_lhs => rw [prodTwist_eq_sum_mul hn hζ W]
    rw [normSup, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [C_mul, mul_sub]
  rw [heq]
  exact Finset.dvd_sum fun j _ ↦ Dvd.dvd.mul_left (dvd_X_pow_mul_sub_C_pow n A j) _

lemma mod_dvd_mul_adjSup {ζ : K} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (A : K[X]) (W : K[X][X]) :
    (X ^ n - C A : K[X][X]) ∣ W * adjSup ζ n A W - C (normSup ζ n A W) := by
  set P : K[X][X] := X ^ n - C A
  set Q : K[X][X] := ∏ s ∈ (Finset.range n).erase 0, twistY ζ s W
  have hprod : prodTwist ζ n W = W * Q := by
    unfold prodTwist
    rw [← Finset.mul_prod_erase (Finset.range n) _ (Finset.mem_range.mpr hn), twistY_zero]
  have hdiv : P ∣ Q - adjSup ζ n A W := by
    have hdiv_eq := Polynomial.modByMonic_add_div Q P
    refine ⟨Q /ₘ P, ?_⟩
    change Q - Q %ₘ P = P * (Q /ₘ P)
    linear_combination -hdiv_eq
  have h1 : W * Q - W * adjSup ζ n A W = W * (Q - adjSup ζ n A W) := by ring
  have h2 : W * adjSup ζ n A W - C (normSup ζ n A W) =
      (prodTwist ζ n W - C (normSup ζ n A W)) - (W * Q - W * adjSup ζ n A W) := by
    rw [hprod]; ring
  rw [h2, h1]
  exact dvd_sub (mod_dvd_prodTwist_sub_norm hn hζ A W) (Dvd.dvd.mul_left hdiv W)

lemma natDegree_mod_X_pow_sub_C_lt {n : ℕ} (hn : 0 < n) (A : K[X]) (F : K[X][X]) :
    F %ₘ (X ^ n - C A) = 0 ∨ (F %ₘ (X ^ n - C A)).natDegree < n := by
  have hmon : (X ^ n - C A : K[X][X]).Monic := monic_X_pow_sub_C A hn.ne'
  by_cases h0 : F %ₘ (X ^ n - C A) = 0
  · exact Or.inl h0
  · right
    have hlt := Polynomial.degree_modByMonic_lt F hmon
    rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hmon.ne_zero,
      natDegree_X_pow_sub_C] at hlt
    exact_mod_cast hlt

/-- `(n, d)`-weighted degree bound `n a + d j ≤ M` on `K[X][Y]`. -/
def Wt (n d M : ℕ) (F : K[X][X]) : Prop :=
  ∀ j a, (F.coeff j).coeff a ≠ 0 → n * a + d * j ≤ M

lemma Wt_zero (n d M : ℕ) : Wt n d M (0 : K[X][X]) := by
  intro j a h; simp at h

lemma Wt_mono {n d M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) {F : K[X][X]} (h : Wt n d M₁ F) :
    Wt n d M₂ F := fun j a hja ↦ (h j a hja).trans hM

lemma Wt_add {n d M : ℕ} {P Q : K[X][X]} (hP : Wt n d M P) (hQ : Wt n d M Q) :
    Wt n d M (P + Q) := by
  intro j a h
  rw [coeff_add, coeff_add] at h
  by_cases hp : (P.coeff j).coeff a = 0
  · rw [hp, zero_add] at h; exact hQ j a h
  · exact hP j a hp

lemma Wt_sub {n d M : ℕ} {P Q : K[X][X]} (hP : Wt n d M P) (hQ : Wt n d M Q) :
    Wt n d M (P - Q) := by
  intro j a h
  rw [coeff_sub, coeff_sub] at h
  by_cases hp : (P.coeff j).coeff a = 0
  · rw [hp, zero_sub, neg_ne_zero] at h; exact hQ j a h
  · exact hP j a hp

lemma Wt_mul {n d M₁ M₂ : ℕ} {P Q : K[X][X]} (hP : Wt n d M₁ P) (hQ : Wt n d M₂ Q) :
    Wt n d (M₁ + M₂) (P * Q) := by
  intro j a h
  rw [coeff_mul, finsetSum_coeff] at h
  obtain ⟨uv, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at hne
  obtain ⟨ab, hab, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hj := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have h1 := hP uv.1 ab.1 (left_ne_zero_of_mul hne2)
  have h2 := hQ uv.2 ab.2 (right_ne_zero_of_mul hne2)
  have : n * a + d * j = (n * ab.1 + d * uv.1) + (n * ab.2 + d * uv.2) := by
    rw [← ha, ← hj]; ring
  omega

lemma Wt_prod {ι : Type*} (S : Finset ι) (f : ι → K[X][X]) (n d M : ℕ)
    (h : ∀ s ∈ S, Wt n d M (f s)) : Wt n d (S.card * M) (∏ s ∈ S, f s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro j a hja
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul] at hja ⊢
    by_cases hj : j = 0
    · subst hj
      rw [coeff_one_zero] at hja
      by_cases ha : a = 0
      · subst ha; simp
      · rw [coeff_one, if_neg ha] at hja; exact absurd rfl hja
    · rw [coeff_one, if_neg hj, coeff_zero] at hja; exact absurd rfl hja
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, Nat.succ_mul, add_comm _ M]
    exact Wt_mul (h x (Finset.mem_insert_self x S))
      (ih fun s hs ↦ h s (Finset.mem_insert_of_mem hs))

lemma Wt_twistY (ζ : K) (s n d M : ℕ) {W : K[X][X]} (hW : Wt n d M W) :
    Wt n d M (twistY ζ s W) := by
  intro j a h
  rw [coeff_twistY, coeff_C_mul] at h
  exact hW j a (right_ne_zero_of_mul h)

lemma Wt_modByMonic {n d M : ℕ} (hn : 0 < n) {A : K[X]} (hA : A.natDegree ≤ d) :
    ∀ D : ℕ, ∀ {F : K[X][X]}, F.natDegree ≤ D → Wt n d M F →
      Wt n d M (F %ₘ (X ^ n - C A))
  | D, F, hFD, hF => by
    have hmon : (X ^ n - C A : K[X][X]).Monic := monic_X_pow_sub_C A hn.ne'
    by_cases h0 : F = 0
    · subst h0; rw [Polynomial.zero_modByMonic]; exact Wt_zero n d M
    by_cases hlt : F.natDegree < n
    · have hdeg : F.degree < (X ^ n - C A : K[X][X]).degree := by
        rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hmon.ne_zero,
          natDegree_X_pow_sub_C]
        exact_mod_cast hlt
      have hdiv0 : F /ₘ (X ^ n - C A) = 0 := Polynomial.divByMonic_eq_zero_iff hmon |>.mpr hdeg
      have hm0 := Polynomial.modByMonic_add_div F (X ^ n - C A)
      rw [hdiv0, mul_zero, add_zero] at hm0
      rwa [hm0]
    · obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      set m := F.natDegree
      have hmn : n ≤ m := by omega
      set k := m - n
      have hmk : k + n = m := Nat.sub_add_cancel hmn
      set F₁ : K[X][X] := (F - monomial m (F.coeff m)) + monomial k (F.coeff m * A)
      have hFeq : F = F₁ + monomial k (F.coeff m) * (X ^ n - C A) := by
        dsimp only [F₁]
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
          C_mul, mul_sub, mul_assoc (C (F.coeff m)) (X ^ k) (X ^ n), ← pow_add, hmk]
        ring
      have hmod : F %ₘ (X ^ n - C A) = F₁ %ₘ (X ^ n - C A) := by
        set P : K[X][X] := X ^ n - C A
        have hdvd : P ∣ F %ₘ P - F₁ %ₘ P := by
          have h1 := Polynomial.modByMonic_add_div F P
          have h2 := Polynomial.modByMonic_add_div F₁ P
          have hsubF : F - F₁ = monomial k (F.coeff m) * P := sub_eq_of_eq_add' hFeq
          refine ⟨monomial k (F.coeff m) - (F /ₘ P - F₁ /ₘ P), ?_⟩
          calc F %ₘ P - F₁ %ₘ P
              = (F - F₁) - P * (F /ₘ P - F₁ /ₘ P) := by linear_combination h1 - h2
            _ = P * (monomial k (F.coeff m) - (F /ₘ P - F₁ /ₘ P)) := by rw [hsubF]; ring
        by_contra hne
        have hsub_ne : F %ₘ P - F₁ %ₘ P ≠ 0 := sub_ne_zero.mpr hne
        have hle : P.natDegree ≤ (F %ₘ P - F₁ %ₘ P).natDegree := natDegree_le_of_dvd hdvd hsub_ne
        rw [natDegree_X_pow_sub_C] at hle
        have hlt1 := natDegree_mod_X_pow_sub_C_lt hn A F
        have hlt2 := natDegree_mod_X_pow_sub_C_lt hn A F₁
        have hlt_sub : (F %ₘ P - F₁ %ₘ P).natDegree < n := by
          refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
          · rcases hlt1 with h | h
            · rw [h, natDegree_zero]; exact hn
            · exact h
          · rcases hlt2 with h | h
            · rw [h, natDegree_zero]; exact hn
            · exact h
        omega
      have hF1deg : F₁.natDegree ≤ D' := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · by_cases hsub : F - monomial m (F.coeff m) = 0
          · rw [hsub, natDegree_zero]; exact Nat.zero_le _
          · have hltm : (F - monomial m (F.coeff m)).natDegree < m := by
              refine lt_of_le_of_ne (natDegree_sub_le_iff_left (natDegree_monomial_le _) |>.mpr
                le_rfl) fun heq' ↦ ?_
              have hlc : (F - monomial m (F.coeff m)).leadingCoeff ≠ 0 :=
                leadingCoeff_ne_zero.mpr hsub
              rw [Polynomial.leadingCoeff, heq', coeff_sub, coeff_monomial_same, sub_self] at hlc
              exact hlc rfl
            omega
        · refine (natDegree_monomial_le _).trans ?_
          omega
      have hF1wt : Wt n d M F₁ := by
        refine Wt_add (fun j a hja ↦ ?_) (fun j a hja ↦ ?_)
        · rw [coeff_sub, coeff_monomial] at hja
          split_ifs at hja with hjm
          · subst hjm; simp at hja
          · rw [sub_zero] at hja; exact hF j a hja
        · rw [coeff_monomial] at hja
          split_ifs at hja with hjk
          · subst hjk
            rw [coeff_mul] at hja
            obtain ⟨ab, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hja
            have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            have h1 := hF m ab.1 (left_ne_zero_of_mul hne)
            have h2 : ab.2 ≤ d := (le_natDegree_of_ne_zero (right_ne_zero_of_mul hne)).trans hA
            have : n * a + d * k = n * ab.1 + n * ab.2 + d * k := by rw [← hab']; ring
            have : d * m = d * k + d * n := by rw [← hmk]; ring
            nlinarith
          · simp at hja
      rw [hmod]
      exact Wt_modByMonic hn hA D' hF1deg hF1wt

lemma natDegree_normSup_le {ζ : K} {n d M : ℕ} (hn : 0 < n) {A : K[X]} (hA : A.natDegree ≤ d)
    {W : K[X][X]} (hW : Wt n d M W) :
    (normSup ζ n A W).natDegree ≤ M := by
  have hPiW : Wt n d (n * M) (prodTwist ζ n W) := by
    have := Wt_prod (Finset.range n) (fun s ↦ twistY ζ s W) n d M
      (fun s _ ↦ Wt_twistY ζ s n d M hW)
    rwa [Finset.card_range] at this
  unfold normSup
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j _ ↦ ?_⟩
  dsimp only [Function.comp]
  by_cases h0 : (prodTwist ζ n W).coeff (n * j) * A ^ j = 0
  · rw [h0, natDegree_zero]; exact Nat.zero_le _
  have hc0 : (prodTwist ζ n W).coeff (n * j) ≠ 0 := left_ne_zero_of_mul h0
  have ha := hPiW (n * j) ((prodTwist ζ n W).coeff (n * j)).natDegree
    (leadingCoeff_ne_zero.mpr hc0)
  have h1 : ((prodTwist ζ n W).coeff (n * j) * A ^ j).natDegree ≤
      ((prodTwist ζ n W).coeff (n * j)).natDegree + j * d := by
    refine natDegree_mul_le.trans (Nat.add_le_add_left ?_ _)
    exact (natDegree_pow_le).trans (Nat.mul_le_mul_left j hA)
  have h2 : n * ((prodTwist ζ n W).coeff (n * j) * A ^ j).natDegree ≤ n * M := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hn

/-- Unique top-weight argument: when `gcd(n, d) = 1`, `W ≠ 0` of `Y`-degree `< n` has non-zero
superelliptic norm. -/
theorem normSup_ne_zero {ζ : K} {n d : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    {A : K[X]} (hA0 : A ≠ 0) (hAd : A.natDegree = d) (hcop : Nat.Coprime n d)
    {W : K[X][X]} (hW0 : W ≠ 0) (hWn : ∀ j, n ≤ j → W.coeff j = 0) :
    normSup ζ n A W ≠ 0 := by
  classical
  set B : ℕ := (Finset.range n).sup fun j ↦ (W.coeff j).natDegree + 1
  set S : Finset (ℕ × ℕ) :=
    ((Finset.range n) ×ˢ (Finset.range B)).filter fun ja ↦ (W.coeff ja.1).coeff ja.2 ≠ 0
  have hSne : S.Nonempty := by
    have ⟨j, hj⟩ : ∃ j, W.coeff j ≠ 0 := by
      by_contra hall; push Not at hall; exact hW0 (Polynomial.ext fun j ↦ hall j)
    have hjn : j < n := by by_contra hge; exact hj (hWn j (by omega))
    refine ⟨(j, (W.coeff j).natDegree), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hjn, Finset.mem_range.mpr ?_⟩, leadingCoeff_ne_zero.mpr hj⟩⟩
    have hle : (W.coeff j).natDegree + 1 ≤ B :=
      Finset.le_sup (f := fun i ↦ (W.coeff i).natDegree + 1) (Finset.mem_range.mpr hjn)
    omega
  obtain ⟨⟨j₀, a₀⟩, hmem, hmax⟩ := S.exists_max_image (fun ja ↦ n * ja.2 + d * ja.1) hSne
  have hj0n : j₀ < n :=
    Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1
  have hc0 : (W.coeff j₀).coeff a₀ ≠ 0 := (Finset.mem_filter.mp hmem).2
  set w₀ := n * a₀ + d * j₀
  have hW_lt : ∀ j a, (W.coeff j).coeff a ≠ 0 →
      n * a + d * j ≤ w₀ ∧ (n * a + d * j = w₀ → j = j₀ ∧ a = a₀) := by
    intro j a hja
    have hjn : j < n := by by_contra hge; exact hja (by rw [hWn j (by omega), coeff_zero])
    have haB : a < B := by
      have h1 : a ≤ (W.coeff j).natDegree := le_natDegree_of_ne_zero hja
      have h2 : (W.coeff j).natDegree + 1 ≤ B :=
        Finset.le_sup (f := fun i ↦ (W.coeff i).natDegree + 1) (Finset.mem_range.mpr hjn)
      omega
    have hm : (j, a) ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hjn, Finset.mem_range.mpr haB⟩, hja⟩
    have hle : n * a + d * j ≤ w₀ := hmax (j, a) hm
    refine ⟨hle, fun heq ↦ ?_⟩
    have hj_eq : j = j₀ := by
      dsimp only [w₀] at heq
      rcases le_total j j₀ with hjj | hjj
      · have hle_a : a₀ ≤ a := by nlinarith
        have hdvd : n ∣ d * (j₀ - j) := by
          refine ⟨a - a₀, ?_⟩
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
          have : d * j ≤ d * j₀ := Nat.mul_le_mul_left d hjj
          have : n * a₀ ≤ n * a := Nat.mul_le_mul_left n hle_a
          omega
        obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_left hdvd
        rcases q with _ | q'
        · omega
        · exfalso; have : n * 1 ≤ n * (q' + 1) := Nat.mul_le_mul_left n (by omega); omega
      · have hle_a : a ≤ a₀ := by nlinarith
        have hdvd : n ∣ d * (j - j₀) := by
          refine ⟨a₀ - a, ?_⟩
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
          have : d * j₀ ≤ d * j := Nat.mul_le_mul_left d hjj
          have : n * a ≤ n * a₀ := Nat.mul_le_mul_left n hle_a
          omega
        obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_left hdvd
        rcases q with _ | q'
        · omega
        · exfalso; have : n * 1 ≤ n * (q' + 1) := Nat.mul_le_mul_left n (by omega); omega
    subst hj_eq
    dsimp only [w₀] at heq
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hn (by omega)⟩
  -- Induction on product of twists `k ≤ n`
  have hpk : ∀ k : ℕ,
      let Pk := ∏ s ∈ Finset.range k, twistY ζ s W
      (Pk.coeff (k * j₀)).coeff (k * a₀) ≠ 0 ∧
      ∀ j a, (Pk.coeff j).coeff a ≠ 0 →
        n * a + d * j ≤ k * w₀ ∧ (n * a + d * j = k * w₀ → j = k * j₀ ∧ a = k * a₀) := by
    intro k
    induction k with
    | zero =>
      dsimp only
      refine ⟨by simp, fun j a h ↦ ?_⟩
      simp only [Finset.range_zero, Finset.prod_empty, zero_mul] at h ⊢
      by_cases hj : j = 0
      · subst hj
        rw [coeff_one_zero] at h
        by_cases ha : a = 0
        · subst ha; simp
        · rw [coeff_one, if_neg ha] at h; exact absurd rfl h
      · rw [coeff_one, if_neg hj, coeff_zero] at h; exact absurd rfl h
    | succ k ih =>
      dsimp only at ih ⊢
      set Pk := ∏ s ∈ Finset.range k, twistY ζ s W
      set Wk := twistY ζ k W
      have hWk_top : (Wk.coeff j₀).coeff a₀ ≠ 0 := by
        rw [coeff_twistY, coeff_C_mul]
        exact mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hn.ne')) hc0
      have hWk_lt : ∀ j a, (Wk.coeff j).coeff a ≠ 0 →
          n * a + d * j ≤ w₀ ∧ (n * a + d * j = w₀ → j = j₀ ∧ a = a₀) := fun j a h ↦ by
        rw [coeff_twistY, coeff_C_mul] at h
        exact hW_lt j a (right_ne_zero_of_mul h)
      have hbnd : ∀ uv ∈ Finset.HasAntidiagonal.antidiagonal ((k + 1) * j₀),
          ∀ ab ∈ Finset.HasAntidiagonal.antidiagonal ((k + 1) * a₀),
          (Pk.coeff uv.1).coeff ab.1 * (Wk.coeff uv.2).coeff ab.2 ≠ 0 →
          uv = (k * j₀, j₀) ∧ ab = (k * a₀, a₀) := by
        intro uv huv ab hab hne
        have huv' := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
        have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        obtain ⟨h1le, h1eq⟩ := ih.2 uv.1 ab.1 (left_ne_zero_of_mul hne)
        obtain ⟨h2le, h2eq⟩ := hWk_lt uv.2 ab.2 (right_ne_zero_of_mul hne)
        have hsum : (n * ab.1 + d * uv.1) + (n * ab.2 + d * uv.2) = (k + 1) * w₀ := by
          have : ab.1 + ab.2 = (k + 1) * a₀ := hab'
          have : uv.1 + uv.2 = (k + 1) * j₀ := huv'
          dsimp only [w₀]; nlinarith
        have he1 : n * ab.1 + d * uv.1 = k * w₀ := by nlinarith
        have he2 : n * ab.2 + d * uv.2 = w₀ := by nlinarith
        exact ⟨Prod.ext (h1eq he1).1 (h2eq he2).1, Prod.ext (h1eq he1).2 (h2eq he2).2⟩
      rw [Finset.prod_range_succ]
      refine ⟨?_, fun j a hja ↦ ?_⟩
      · rw [coeff_mul, finsetSum_coeff, Finset.sum_eq_single (k * j₀, j₀)]
        · rw [coeff_mul, Finset.sum_eq_single (k * a₀, a₀)]
          · exact mul_ne_zero ih.1 hWk_top
          · intro ab hab hne
            by_contra hnz
            exact hne (hbnd _ (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by ring)) ab hab hnz).2
          · intro h0; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by ring)) h0
        · intro uv huv hne
          rw [coeff_mul]
          refine Finset.sum_eq_zero fun ab hab ↦ ?_
          by_contra hnz
          exact hne (hbnd uv huv ab hab hnz).1
        · intro h0; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by ring)) h0
      · rw [coeff_mul, finsetSum_coeff] at hja
        obtain ⟨uv, huv, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hja
        rw [coeff_mul] at hne1
        obtain ⟨ab, hab, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
        have huv' := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
        have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        obtain ⟨h1le, h1eq⟩ := ih.2 uv.1 ab.1 (left_ne_zero_of_mul hne2)
        obtain ⟨h2le, h2eq⟩ := hWk_lt uv.2 ab.2 (right_ne_zero_of_mul hne2)
        have htot : n * a + d * j = (n * ab.1 + d * uv.1) + (n * ab.2 + d * uv.2) := by
          rw [← hab', ← huv']; ring
        refine ⟨by nlinarith, fun heq ↦ ?_⟩
        have he1 : n * ab.1 + d * uv.1 = k * w₀ := by nlinarith
        have he2 : n * ab.2 + d * uv.2 = w₀ := by nlinarith
        obtain ⟨r1, r2⟩ := h1eq he1
        obtain ⟨s1, s2⟩ := h2eq he2
        exact ⟨by rw [← huv', r1, s1]; ring, by rw [← hab', r2, s2]; ring⟩
  obtain ⟨htop, hPi⟩ := hpk n
  change ((prodTwist ζ n W).coeff (n * j₀)).coeff (n * a₀) ≠ 0 at htop
  -- Evaluate coefficient `w₀ = n * a₀ + d * j₀` of `normSup ζ n A W`
  intro hzero
  have hcw : (normSup ζ n A W).coeff w₀ = 0 := by rw [hzero, coeff_zero]
  unfold normSup at hcw
  rw [finsetSum_coeff] at hcw
  have hj0_range : j₀ ∈ Finset.range ((prodTwist ζ n W).natDegree / n + 1) := by
    rw [Finset.mem_range]
    have h1 : (prodTwist ζ n W).coeff (n * j₀) ≠ 0 := fun h ↦ htop (by rw [h, coeff_zero])
    have h2 : n * j₀ ≤ (prodTwist ζ n W).natDegree := le_natDegree_of_ne_zero h1
    have h3 : j₀ ≤ (prodTwist ζ n W).natDegree / n := (Nat.le_div_iff_mul_le hn).mpr (by linarith)
    omega
  rw [Finset.sum_eq_single j₀] at hcw
  · set P0 := (prodTwist ζ n W).coeff (n * j₀)
    have hP0ne : P0 ≠ 0 := fun h ↦ htop (by rw [h, coeff_zero])
    have hP0deg : P0.natDegree = n * a₀ := by
      refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun a ha ↦ ?_)
        (le_natDegree_of_ne_zero htop)
      by_contra hnz
      have := (hPi (n * j₀) a hnz).1
      dsimp only [w₀] at this
      nlinarith
    have hAjdeg : (A ^ j₀).natDegree = d * j₀ := by
      rw [natDegree_pow, hAd, mul_comm]
    have hmul_ne : P0 * A ^ j₀ ≠ 0 := mul_ne_zero hP0ne (pow_ne_zero _ hA0)
    have hmul_deg : (P0 * A ^ j₀).natDegree = w₀ := by
      rw [natDegree_mul hP0ne (pow_ne_zero _ hA0), hP0deg, hAjdeg]
    rw [← hmul_deg] at hcw
    exact leadingCoeff_ne_zero.mpr hmul_ne hcw
  · intro j _ hne
    by_cases hPj : (prodTwist ζ n W).coeff (n * j) * A ^ j = 0
    · rw [hPj, coeff_zero]
    have hcP : (prodTwist ζ n W).coeff (n * j) ≠ 0 := left_ne_zero_of_mul hPj
    set a_max := ((prodTwist ζ n W).coeff (n * j)).natDegree
    have hle_amax := hPi (n * j) a_max (leadingCoeff_ne_zero.mpr hcP)
    have hlt_amax : n * a_max + d * (n * j) < n * w₀ := by
      refine lt_of_le_of_ne hle_amax.1 fun heq ↦ hne ?_
      exact Nat.eq_of_mul_eq_mul_left hn (hle_amax.2 heq).1
    have hdeg_lt : ((prodTwist ζ n W).coeff (n * j) * A ^ j).natDegree < w₀ := by
      have h1 : ((prodTwist ζ n W).coeff (n * j) * A ^ j).natDegree ≤ a_max + d * j := by
        refine natDegree_mul_le.trans (Nat.add_le_add_left ?_ _)
        rw [natDegree_pow, hAd, mul_comm]
      nlinarith
    exact coeff_eq_zero_of_natDegree_lt hdeg_lt
  · intro h0; exact absurd hj0_range h0

end Norm

/-! ### Commuting superelliptic derivations `L_d` on `K[X][Y]` and jet chain rules -/

section Deriv

variable {K : Type*} [Field K] [CharZero K] [Differential K]

/-- Root of unity is automatically a differential constant in characteristic zero. -/
lemma deriv_of_pow_eq_one {ζ : K} {n : ℕ} (hn : 0 < n) (h : ζ ^ n = 1) : ζ′ = 0 := by
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hn.ne'] at h; exact zero_ne_one h
  have hd := congrArg (fun z : K ↦ z′) h
  rw [Derivation.leibniz_pow, Derivation.map_one_eq_zero, nsmul_eq_mul, smul_eq_mul] at hd
  have hne : (n : K) * ζ ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hζ0)
  have hprod : ((n : K) * ζ ^ (n - 1)) * ζ′ = 0 := by linear_combination hd
  exact (mul_eq_zero.mp hprod).resolve_left hne

/-- The `Yⁿ − A`-preserving lift `n A · d_X + (d A) Y ∂_Y` on `K[X][Y]`. -/
noncomputable def LOpFun (n : ℕ) (A : K[X]) (d : Derivation ℤ K[X] K[X]) (F : K[X][X]) : K[X][X] :=
  F.sum fun i p ↦ monomial i ((n : K[X]) * A * d p + (i : K[X]) * d A * p)

lemma coeff_LOpFun (n : ℕ) (A : K[X]) (d : Derivation ℤ K[X] K[X]) (F : K[X][X]) (i : ℕ) :
    (LOpFun n A d F).coeff i = (n : K[X]) * A * d (F.coeff i) + (i : K[X]) * d A * F.coeff i := by
  unfold LOpFun Polynomial.sum
  rw [finsetSum_coeff]
  by_cases hi : i ∈ F.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [coeff_monomial, if_neg hji]
    · intro h0; exact absurd hi h0
  · rw [Finset.sum_eq_zero]
    · rw [notMem_support_iff.mp hi, map_zero, mul_zero, mul_zero, add_zero]
    · intro j hj
      have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
      rw [coeff_monomial, if_neg hne]

lemma LOpFun_monomial (n : ℕ) (A : K[X]) (d : Derivation ℤ K[X] K[X]) (i : ℕ) (p : K[X]) :
    LOpFun n A d (monomial i p) = monomial i ((n : K[X]) * A * d p + (i : K[X]) * d A * p) := by
  apply Polynomial.ext; intro k
  rw [coeff_LOpFun, coeff_monomial, coeff_monomial]
  split_ifs with h
  · subst h; rfl
  · simp

/-- `LOp n A d` as a `ℤ`-derivation on `K[X][Y]`. -/
noncomputable def LOp (n : ℕ) (A : K[X]) (d : Derivation ℤ K[X] K[X]) :
    Derivation ℤ K[X][X] K[X][X] where
  toFun := LOpFun n A d
  map_add' P Q := by
    apply Polynomial.ext; intro i
    simp only [coeff_LOpFun, coeff_add, map_add]
    ring
  map_smul' c P := by
    apply Polynomial.ext; intro i
    have hdc : d (c • P.coeff i) = c • d (P.coeff i) := d.map_smul c (P.coeff i)
    rw [coeff_LOpFun, RingHom.id_apply, coeff_smul, coeff_smul, coeff_LOpFun, hdc,
      zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    ring
  map_one_eq_zero' := by
    apply Polynomial.ext; intro i
    change (LOpFun n A d 1).coeff i = (0 : K[X][X]).coeff i
    rw [coeff_LOpFun, coeff_zero]
    by_cases hi : i = 0
    · subst hi; simp [Derivation.map_one_eq_zero]
    · rw [coeff_one, if_neg hi]; simp
  leibniz' P Q := by
    change LOpFun n A d (P * Q) = P * LOpFun n A d Q + Q * LOpFun n A d P
    have hadd : ∀ U V, LOpFun n A d (U + V) = LOpFun n A d U + LOpFun n A d V := fun U V ↦ by
      apply Polynomial.ext; intro i; simp only [coeff_LOpFun, coeff_add, map_add]; ring
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih1 ih2 =>
      rw [add_mul, hadd, ih1, ih2, hadd, add_mul, mul_add]
      ring
    | monomial i p =>
      induction Q using Polynomial.induction_on' with
      | add Q₁ Q₂ ih1 ih2 =>
        rw [mul_add, hadd, ih1, ih2, hadd, mul_add, add_mul]
        ring
      | monomial j q =>
        rw [monomial_mul_monomial, LOpFun_monomial, LOpFun_monomial, LOpFun_monomial,
          monomial_mul_monomial, monomial_mul_monomial, add_comm j i,
          ← map_add (Polynomial.monomial (i + j))]
        congr 1
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Nat.cast_add]
        ring

lemma coeff_LOp (n : ℕ) (A : K[X]) (d : Derivation ℤ K[X] K[X]) (F : K[X][X]) (i : ℕ) :
    (LOp n A d F).coeff i = (n : K[X]) * A * d (F.coeff i) + (i : K[X]) * d A * F.coeff i :=
  coeff_LOpFun n A d F i

lemma LOp_C (n : ℕ) (A : K[X]) (d : Derivation ℤ K[X] K[X]) (p : K[X]) :
    LOp n A d (C p) = C ((n : K[X]) * A * d p) := by
  rw [← monomial_zero_left, ← monomial_zero_left]
  change LOpFun n A d (monomial 0 p) = _
  rw [LOpFun_monomial]
  simp

lemma LOp_X (n : ℕ) (A : K[X]) (d : Derivation ℤ K[X] K[X]) :
    LOp n A d (X : K[X][X]) = C (d A) * X := by
  have h1 : (C (d A) * X : K[X][X]) = monomial 1 (d A) := by
    rw [← C_mul_X_pow_eq_monomial, pow_one]
  rw [h1, ← monomial_one_one_eq_X]
  change LOpFun n A d (monomial 1 1) = _
  rw [LOpFun_monomial, Derivation.map_one_eq_zero]
  simp

lemma LOp_mod_poly (n : ℕ) (A : K[X]) (d : Derivation ℤ K[X] K[X]) :
    LOp n A d (X ^ n - C A : K[X][X]) = C ((n : K[X]) * d A) * (X ^ n - C A) := by
  rw [map_sub, Derivation.leibniz_pow, LOp_X, LOp_C, nsmul_eq_mul, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, C_mul, map_natCast, pow_succ]
    ring

lemma LOp_dvd_of_dvd {n : ℕ} {A : K[X]} (d : Derivation ℤ K[X] K[X]) {H : K[X][X]}
    (h : (X ^ n - C A : K[X][X]) ∣ H) : (X ^ n - C A : K[X][X]) ∣ LOp n A d H := by
  obtain ⟨Q, rfl⟩ := h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, LOp_mod_poly]
  refine dvd_add (dvd_mul_right _ _) ?_
  exact ⟨Q * C ((n : K[X]) * d A), by ring⟩

lemma natDegree_LOp_lt {n : ℕ} {A : K[X]} (d : Derivation ℤ K[X] K[X]) {F : K[X][X]}
    (h : F = 0 ∨ F.natDegree < n) : LOp n A d F = 0 ∨ (LOp n A d F).natDegree < n := by
  by_cases h0 : LOp n A d F = 0
  · exact Or.inl h0
  · right
    rcases h with rfl | hlt
    · simp at h0
    · refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_) hlt
      rw [coeff_LOp, coeff_eq_zero_of_natDegree_lt hj, map_zero, mul_zero, mul_zero, add_zero]

/-- Exact commutator identity between `LOp n A dX` and `LOp n A dC` on `K[X][Y]`. -/
theorem LOp_comm (n : ℕ) (A : K[X]) (F : K[X][X]) :
    LOp n A dC (LOp n A dX F) - LOp n A dX (LOp n A dC F) =
      C ((n : K[X]) * dC A) * LOp n A dX F - C ((n : K[X]) * dX A) * LOp n A dC F := by
  apply Polynomial.ext; intro i
  simp only [coeff_sub, coeff_C_mul, coeff_LOp, map_add, Derivation.leibniz, smul_eq_mul,
    Derivation.map_natCast, mul_zero, dC_dX]
  ring

private lemma natDegree_natCast_mul_le (m : ℕ) (p : K[X]) :
    ((m : K[X]) * p).natDegree ≤ p.natDegree := by
  rw [← C_eq_natCast]; exact natDegree_C_mul_le _ _

/-- Weighted degree of `LOp n A dX W`: drops by `n` after adding `n * d`. -/
lemma Wt_LOp_dX {n d M : ℕ} (_hn : 0 < n) {A : K[X]} (hA : A.natDegree ≤ d)
    {W : K[X][X]} (hW : Wt n d M W) :
    Wt n d (M + n * d - n) (LOp n A dX W) := by
  intro j a hja
  rw [coeff_LOp, dX_apply, dX_apply] at hja
  by_cases hWj : W.coeff j = 0
  · rw [hWj] at hja; simp at hja
  by_cases h1 : ((n : K[X]) * A * derivative (W.coeff j)).coeff a ≠ 0
  · have hder0 : derivative (W.coeff j) ≠ 0 := fun h0 ↦ h1 (by rw [h0, mul_zero, coeff_zero])
    have hWj_pos : 0 < (W.coeff j).natDegree := by
      by_contra hle
      have h0deg : (W.coeff j).natDegree = 0 := Nat.eq_zero_of_not_pos hle
      rw [eq_C_of_natDegree_eq_zero h0deg, derivative_C] at hder0
      exact hder0 rfl
    have had : a ≤ d + ((W.coeff j).natDegree - 1) := by
      refine (le_natDegree_of_ne_zero h1).trans ?_
      rw [mul_assoc]
      exact (natDegree_natCast_mul_le n _).trans
        (natDegree_mul_le.trans (Nat.add_le_add hA (natDegree_derivative_le _)))
    have htop := hW j (W.coeff j).natDegree (leadingCoeff_ne_zero.mpr hWj)
    have hsub1 : ((W.coeff j).natDegree - 1) + 1 = (W.coeff j).natDegree :=
      Nat.sub_add_cancel hWj_pos
    rw [← hsub1] at htop
    have hnd : n ≤ M + n * d := le_trans (by nlinarith) (Nat.le_add_right M (n * d))
    exact (Nat.le_sub_iff_add_le hnd).mpr (by nlinarith)
  · push Not at h1
    rw [coeff_add, h1, zero_add] at hja
    have hj_pos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0; simp at hja
    have hA_pos : 0 < d := by
      by_contra hd0
      have hd0' : d = 0 := by omega
      have hAd0 : A.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hAd0, derivative_C, mul_zero, zero_mul, coeff_zero] at hja
      exact hja rfl
    have had : a ≤ (d - 1) + (W.coeff j).natDegree := by
      refine (le_natDegree_of_ne_zero hja).trans ?_
      rw [mul_assoc]
      refine (natDegree_natCast_mul_le j _).trans
        (natDegree_mul_le.trans (Nat.add_le_add ?_ le_rfl))
      by_cases hAd0 : A.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero hAd0, derivative_C, natDegree_zero]; exact Nat.zero_le _
      · exact (natDegree_derivative_le A).trans (by omega)
    have htop := hW j (W.coeff j).natDegree (leadingCoeff_ne_zero.mpr hWj)
    have hd1 : (d - 1) + 1 = d := Nat.sub_add_cancel hA_pos
    have hdj : (d - 1) * j + j = d * j := by
      calc (d - 1) * j + j = ((d - 1) + 1) * j := by ring
        _ = d * j := by rw [hd1]
    have hnd : n ≤ M + n * d :=
      le_trans (Nat.le_mul_of_pos_right n hA_pos) (Nat.le_add_left (n * d) M)
    refine (Nat.le_sub_iff_add_le hnd).mpr ?_
    have hnd1 : n * (d - 1) + n = n * d := by
      calc n * (d - 1) + n = n * ((d - 1) + 1) := by ring
        _ = n * d := by rw [hd1]
    nlinarith

/-- Weighted degree of `LOp n A dC W`: adds at most `n * d`. -/
lemma Wt_LOp_dC {n d M : ℕ} {A : K[X]} (hA : A.natDegree ≤ d)
    {W : K[X][X]} (hW : Wt n d M W) :
    Wt n d (M + n * d) (LOp n A dC W) := by
  intro j a hja
  rw [coeff_LOp] at hja
  by_cases hWj : W.coeff j = 0
  · rw [hWj, map_zero] at hja; simp at hja
  have had : a ≤ d + (W.coeff j).natDegree := by
    refine (le_natDegree_of_ne_zero hja).trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
    · rw [mul_assoc]
      exact (natDegree_natCast_mul_le n _).trans
        (natDegree_mul_le.trans (Nat.add_le_add hA (natDegree_dC_le _)))
    · rw [mul_assoc]
      exact (natDegree_natCast_mul_le j _).trans
        (natDegree_mul_le.trans (Nat.add_le_add ((natDegree_dC_le _).trans hA) le_rfl))
  have htop := hW j (W.coeff j).natDegree (leadingCoeff_ne_zero.mpr hWj)
  nlinarith

lemma dC_comp_shift (P : K[X]) {α : K} (hα : α′ = 0) :
    dC (P.comp (X + C α)) = (dC P).comp (X + C α) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h1 h2 =>
    rw [add_comp, map_add, h1, h2, map_add, add_comp]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, pow_comp, C_comp, X_comp,
      Derivation.leibniz, Derivation.leibniz, dC_C, dC_X_pow]
    have hdsh : dC ((X + C α : K[X]) ^ k) = 0 := by
      rw [Derivation.leibniz_pow, map_add, dC_X, dC_C, hα, C_0, add_zero, smul_zero, smul_zero]
    rw [hdsh]
    simp only [smul_eq_mul, mul_zero, zero_add, mul_comp, C_comp, pow_comp, X_comp]

lemma X_pow_dvd_dC {N : ℕ} {H : K[X]} (h : X ^ N ∣ H) : X ^ N ∣ dC H := by
  obtain ⟨Q, rfl⟩ := h
  rw [Derivation.leibniz, dC_X_pow, smul_zero, add_zero, smul_eq_mul]
  exact dvd_mul_right _ _

lemma X_pow_pred_dvd_deriv {N : ℕ} {H : K[X]} (h : X ^ N ∣ H) :
    X ^ (N - 1) ∣ derivative H := by
  rcases N with _ | m
  · simp
  · obtain ⟨Q, rfl⟩ := h
    rw [Nat.add_sub_cancel, derivative_mul, derivative_X_pow]
    simp only [Nat.add_sub_cancel]
    refine dvd_add ?_ ?_
    · exact ⟨C ((m + 1 : ℕ) : K) * Q, by ring⟩
    · exact ⟨X * derivative Q, by rw [pow_succ]; ring⟩

set_option maxHeartbeats 1600000 in
-- bivariate polynomial induction with shifted power-series jets
/-- Jet chain rule for `LOp n A dX`: `X^{N-1}` divides `n A_α (jetN F)' − jetN (LOp dX F)`. -/
lemma jetN_LOp_dX {n N : ℕ} (A : K[X]) (α : K) {V : K[X]}
    (hV : X ^ N ∣ V ^ n - A.comp (X + C α)) (F : K[X][X]) :
    X ^ (N - 1) ∣
      (n : K[X]) * A.comp (X + C α) * derivative (Sup.jetN F α V) -
        Sup.jetN (LOp n A dX F) α V := by
  have hdV0 : X ^ (N - 1) ∣ derivative (V ^ n - A.comp (X + C α)) := X_pow_pred_dvd_deriv hV
  have hcomp_d : derivative (A.comp (X + C α)) = (derivative A).comp (X + C α) := by
    rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
  rw [derivative_sub, derivative_pow, hcomp_d] at hdV0
  have hdV : X ^ (N - 1) ∣
      (n : K[X]) * A.comp (X + C α) * derivative V - (derivative A).comp (X + C α) * V := by
    have h1 : X ^ (N - 1) ∣ V * ((C (n : K) * V ^ (n - 1) * derivative V) -
        (derivative A).comp (X + C α)) := by
      simpa [C_eq_natCast] using Dvd.dvd.mul_left hdV0 V
    have h2 : X ^ (N - 1) ∣ (n : K[X]) * (V ^ n - A.comp (X + C α)) * derivative V := by
      refine Dvd.dvd.mul_right (Dvd.dvd.mul_left ?_ _) _
      exact (pow_dvd_pow X (Nat.sub_le N 1)).trans hV
    have hid : V * (C (n : K) * V ^ (n - 1) * derivative V - (derivative A).comp (X + C α)) -
        (n : K[X]) * (V ^ n - A.comp (X + C α)) * derivative V =
        (n : K[X]) * A.comp (X + C α) * derivative V - (derivative A).comp (X + C α) * V := by
      rcases n with _ | m
      · simp [mul_comm]
      · rw [C_eq_natCast, Nat.add_sub_cancel, pow_succ']; ring
    rw [← hid]
    exact dvd_sub h1 h2
  induction F using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    have e : (n : K[X]) * A.comp (X + C α) * derivative (Sup.jetN (P + Q) α V) -
        Sup.jetN (LOp n A dX (P + Q)) α V =
        ((n : K[X]) * A.comp (X + C α) * derivative (Sup.jetN P α V) -
          Sup.jetN (LOp n A dX P) α V) +
        ((n : K[X]) * A.comp (X + C α) * derivative (Sup.jetN Q α V) -
          Sup.jetN (LOp n A dX Q) α V) := by
      rw [map_add, Sup.jetN_add, Sup.jetN_add, derivative_add]; ring
    rw [e]; exact dvd_add ihP ihQ
  | monomial i p =>
    have hjet : ∀ r : K[X], Sup.jetN (monomial i r) α V = r.comp (X + C α) * V ^ i := fun r ↦ by
      simp [Sup.jetN]
    have hLm : LOp n A dX (monomial i p) =
        monomial i ((n : K[X]) * A * derivative p + (i : K[X]) * derivative A * p) :=
      LOpFun_monomial n A dX i p
    rw [hLm, hjet, hjet, derivative_mul, derivative_pow]
    have hp_d : derivative (p.comp (X + C α)) = (derivative p).comp (X + C α) := by
      rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
    rw [hp_d]
    simp only [add_comp, mul_comp, natCast_comp, C_eq_natCast]
    rcases i with _ | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      have hid : (n : K[X]) * A.comp (X + C α) *
          ((derivative p).comp (X + C α) * (V ^ m * V) +
            p.comp (X + C α) * (((m + 1 : ℕ) : K[X]) * V ^ m * derivative V)) -
          ((n : K[X]) * A.comp (X + C α) * (derivative p).comp (X + C α) +
            ((m + 1 : ℕ) : K[X]) * (derivative A).comp (X + C α) * p.comp (X + C α)) *
            (V ^ m * V) =
          (((m + 1 : ℕ) : K[X]) * p.comp (X + C α) * V ^ m) *
            ((n : K[X]) * A.comp (X + C α) * derivative V - (derivative A).comp (X + C α) * V) := by
        ring
      rw [hid]
      exact Dvd.dvd.mul_left hdV _

set_option maxHeartbeats 1600000 in
-- bivariate polynomial induction with coefficientwise derivation on jets
/-- Jet chain rule for `LOp n A dC` at a constant abscissa `α′ = 0`. -/
lemma jetN_LOp_dC {n N : ℕ} (A : K[X]) {α : K} (hα : α′ = 0) {V : K[X]}
    (hV : X ^ N ∣ V ^ n - A.comp (X + C α)) (F : K[X][X]) :
    X ^ N ∣
      (n : K[X]) * A.comp (X + C α) * dC (Sup.jetN F α V) -
        Sup.jetN (LOp n A dC F) α V := by
  have hdV0 : X ^ N ∣ dC (V ^ n - A.comp (X + C α)) := X_pow_dvd_dC hV
  rw [map_sub, Derivation.leibniz_pow, dC_comp_shift A hα, nsmul_eq_mul, smul_eq_mul,
    ← mul_assoc] at hdV0
  have hdV : X ^ N ∣
      (n : K[X]) * A.comp (X + C α) * dC V - (dC A).comp (X + C α) * V := by
    have h1 : X ^ N ∣ V * ((n : K[X]) * V ^ (n - 1) * dC V - (dC A).comp (X + C α)) :=
      Dvd.dvd.mul_left hdV0 V
    have h2 : X ^ N ∣ (n : K[X]) * (V ^ n - A.comp (X + C α)) * dC V :=
      Dvd.dvd.mul_right (Dvd.dvd.mul_left hV _) _
    have hid : V * ((n : K[X]) * V ^ (n - 1) * dC V - (dC A).comp (X + C α)) -
        (n : K[X]) * (V ^ n - A.comp (X + C α)) * dC V =
        (n : K[X]) * A.comp (X + C α) * dC V - (dC A).comp (X + C α) * V := by
      rcases n with _ | m
      · simp [mul_comm]
      · rw [Nat.add_sub_cancel, pow_succ']; ring
    rw [← hid]
    exact dvd_sub h1 h2
  induction F using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    have e : (n : K[X]) * A.comp (X + C α) * dC (Sup.jetN (P + Q) α V) -
        Sup.jetN (LOp n A dC (P + Q)) α V =
        ((n : K[X]) * A.comp (X + C α) * dC (Sup.jetN P α V) -
          Sup.jetN (LOp n A dC P) α V) +
        ((n : K[X]) * A.comp (X + C α) * dC (Sup.jetN Q α V) -
          Sup.jetN (LOp n A dC Q) α V) := by
      rw [map_add, Sup.jetN_add, Sup.jetN_add, map_add]; ring
    rw [e]; exact dvd_add ihP ihQ
  | monomial i p =>
    have hjet : ∀ r : K[X], Sup.jetN (monomial i r) α V = r.comp (X + C α) * V ^ i := fun r ↦ by
      simp [Sup.jetN]
    have hLm : LOp n A dC (monomial i p) =
        monomial i ((n : K[X]) * A * dC p + (i : K[X]) * dC A * p) :=
      LOpFun_monomial n A dC i p
    rw [hLm, hjet, hjet, Derivation.leibniz, Derivation.leibniz_pow, dC_comp_shift p hα]
    simp only [smul_eq_mul, nsmul_eq_mul, add_comp, mul_comp, natCast_comp]
    rcases i with _ | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      have hid : (n : K[X]) * A.comp (X + C α) *
          (p.comp (X + C α) * (((m + 1 : ℕ) : K[X]) * (V ^ m * dC V)) +
            V ^ m * V * (dC p).comp (X + C α)) -
          ((n : K[X]) * A.comp (X + C α) * (dC p).comp (X + C α) +
            ((m + 1 : ℕ) : K[X]) * (dC A).comp (X + C α) * p.comp (X + C α)) *
            (V ^ m * V) =
          (((m + 1 : ℕ) : K[X]) * p.comp (X + C α) * V ^ m) *
            ((n : K[X]) * A.comp (X + C α) * dC V - (dC A).comp (X + C α) * V) := by
        ring
      rw [hid]
      exact Dvd.dvd.mul_left hdV _

set_option maxHeartbeats 1600000 in
-- double Finset sum swap over bivariate monomials and roots of unity
/-- Cyclotomic Fourier inversion on `K[X][Y]` jets of `Y`-degree `< n`. -/
lemma jet_fourier_inv {ζ : K} {n w : ℕ} (hn : 1 < n) (hζ : IsPrimitiveRoot ζ n)
    (hw1 : 1 ≤ w) (hwn : w < n) (U : K[X][X]) (hUn : U = 0 ∨ U.natDegree < n)
    (α : K) (V₀ : K[X]) :
    ∑ s ∈ Finset.range n, C (ζ ^ (s * w)) * Sup.jetN U α (C (ζ ^ s) * V₀) =
      C (n : K) * (U.coeff (n - w)).comp (X + C α) * V₀ ^ (n - w) := by
  have hn0 : 0 < n := by omega
  have hUsum : U = ∑ k ∈ Finset.range n, C (U.coeff k) * X ^ k := by
    rcases hUn with rfl | hlt
    · simp
    · exact (Polynomial.as_sum_range' U n hlt).trans
        (Finset.sum_congr rfl fun k _ ↦ (C_mul_X_pow_eq_monomial).symm)
  have hjetU : ∀ s, Sup.jetN U α (C (ζ ^ s) * V₀) =
      ∑ k ∈ Finset.range n, (U.coeff k).comp (X + C α) * C (ζ ^ (s * k)) * V₀ ^ k := fun s ↦ by
    conv_lhs => rw [hUsum]
    simp only [Sup.jetN, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      coe_compRingHom]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← C_pow, ← pow_mul]
    ring
  simp_rw [hjetU, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (n - w)]
  · trans ∑ s ∈ Finset.range n, (U.coeff (n - w)).comp (X + C α) * V₀ ^ (n - w)
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hmul_n : s * w + s * (n - w) = n * s := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hwn.le, mul_comm]
      have he1 : ζ ^ (s * w) * ζ ^ (s * (n - w)) = 1 := by
        rw [← pow_add, hmul_n, pow_mul, hζ.pow_eq_one, one_pow]
      have : C (ζ ^ (s * w)) * ((U.coeff (n - w)).comp (X + C α) * C (ζ ^ (s * (n - w))) *
          V₀ ^ (n - w)) =
          C (ζ ^ (s * w) * ζ ^ (s * (n - w))) * ((U.coeff (n - w)).comp (X + C α) *
            V₀ ^ (n - w)) := by
        rw [C_mul]; ring
      rw [this, he1, C_1, one_mul]
    · simp; ring
  · intro k hk hne
    have hkn : k < n := Finset.mem_range.mp hk
    have hsum0 : ∑ s ∈ Finset.range n, (ζ ^ (w + k)) ^ s = 0 := by
      have hndvd : ¬ n ∣ (w + k) := by
        rintro ⟨q, hq⟩
        rcases q with _ | _ | q'
        · omega
        · exact hne (by omega)
        · have : n * 2 ≤ n * (q' + 2) := Nat.mul_le_mul_left n (by omega)
          nlinarith
      have hne1 : ζ ^ (w + k) ≠ 1 := fun h1 ↦ hndvd (hζ.dvd_of_pow_eq_one _ h1)
      have hg := geom_sum_mul (ζ ^ (w + k)) n
      rw [← pow_mul, mul_comm (w + k) n, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at hg
      exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne1)
    have hpull : ∑ s ∈ Finset.range n,
        C (ζ ^ (s * w)) * ((U.coeff k).comp (X + C α) * C (ζ ^ (s * k)) * V₀ ^ k) =
        C (∑ s ∈ Finset.range n, (ζ ^ (w + k)) ^ s) *
          ((U.coeff k).comp (X + C α) * V₀ ^ k) := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← pow_mul, mul_comm (w + k) s, Nat.mul_add, pow_add, C_mul]
      ring
    rw [hpull, hsum0, C_0, zero_mul]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

lemma X_mul_deriv_X_pow_mul (m : ℕ) (g : K[X]) :
    X * derivative (X ^ m * g) = X ^ m * ((m : K[X]) * g + X * derivative g) := by
  rcases m with _ | k
  · simp
  · rw [derivative_mul, derivative_X_pow, Nat.add_sub_cancel, pow_succ]
    simp only [C_eq_natCast]
    ring

set_option maxHeartbeats 8000000 in
/-- **The superelliptic first-order Picard–Fuchs linear differential identity `(L_{n,w})`** for any
`PrincipalMulN` witness `W` on `yⁿ = A(x)` (`1 ≤ w < n`, `g_w = ⌊w · deg A / n⌋`). -/
theorem sup_multi {n d w : ℕ} (hn : 1 < n) (hw1 : 1 ≤ w) (hwn : w < n)
    (A : K[X]) (hAd : A.natDegree = d) (hd0 : 0 < d) (hcop : Nat.Coprime n d)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    {r : ℕ} (hr : 0 < r) (c b : Fin r → K) (hc : Function.Injective c)
    (hc' : ∀ l, (c l)′ = 0) (hb : ∀ l, b l ≠ 0 ∧ (b l) ^ n = A.eval (c l))
    (m : Fin r → Fin n → ℕ)
    (W : K[X][X]) (hW0 : W ≠ 0)
    (hWs : ∀ j a, (W.coeff j).coeff a ≠ 0 → j < n ∧ n * a + d * j ≤ ∑ l, ∑ s, m l s)
    (hWv : ∀ (l : Fin r) (s : Fin n),
      Sup.VanishAtN A n W (c l) (ζ ^ (s : ℕ) * b l) (m l s)) :
    let g := (w * d) / n
    ∃ S Q : K[X],
      S.natDegree < g + r ∧ Q.natDegree ≤ g ∧
      (n : K[X]) * A * dC S - (w : K[X]) * dC A * S =
        (∏ l, (X - C (c l))) *
          ((n : K[X]) * A * derivative Q - (w : K[X]) * derivative A * Q) ∧
      ∀ l : Fin r, S.eval (c l) =
        (∏ i ∈ Finset.univ.erase l, (c l - c i)) * (b l) ^ w *
          ∑ s : Fin n, (m l s : K) * ζ ^ ((s : ℕ) * w) := by
  classical
  intro g
  have hn0 : 0 < n := by omega
  have hA0 : A ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hAd; omega
  have hWn : ∀ j, n ≤ j → W.coeff j = 0 := fun j hj ↦ by
    ext a
    rw [coeff_zero]
    by_contra hnz
    exact absurd (hWs j a hnz).1 (by omega)
  set M_tot : ℕ := ∑ l : Fin r, ∑ s : Fin n, m l s
  set E_exp : Fin r → ℕ := fun l ↦ ∑ s : Fin n, m l s
  have hWwt : Wt n d M_tot W := fun j a hja ↦ (hWs j a hja).2
  set N0 : K[X] := normSup ζ n A W
  have hN0_ne : N0 ≠ 0 := normSup_ne_zero hn0 hζ hA0 hAd hcop hW0 hWn
  have hN0_deg : N0.natDegree ≤ M_tot := natDegree_normSup_le hn0 hAd.le hWwt
  -- Branch jets of precision `E_exp l + 2` at each abscissa `c l`
  have hnu : ∀ l, IsUnit ((n : K) * (b l) ^ (n - 1)) := fun l ↦
    IsUnit.mk0 _ (mul_ne_zero (Nat.cast_ne_zero.mpr hn0.ne') (pow_ne_zero _ (hb l).1))
  have hV0_ex : ∀ l, ∃ V₀ : K[X], Sup.IsBranchN A n (c l) (b l) (E_exp l + 2) V₀ :=
    fun l ↦ Sup.exists_branchN A hn0 (hnu l) (hb l).2 (E_exp l + 1)
  choose V₀ hV₀ using hV0_ex
  have hVs_br : ∀ (l : Fin r) (s : ℕ),
      Sup.IsBranchN A n (c l) (ζ ^ s * b l) (E_exp l + 2) (C (ζ ^ s) * V₀ l) := fun l s ↦ by
    refine ⟨?_, ?_⟩
    · rw [coeff_C_mul, (hV₀ l).1]
    · rw [mul_pow, ← C_pow, ← pow_mul, mul_comm s n, pow_mul, hζ.pow_eq_one, one_pow, C_1, one_mul]
      exact (hV₀ l).2
  have hw_dvd : ∀ (l : Fin r) (s : Fin n),
      X ^ (m l s) ∣ Sup.jetN W (c l) (C (ζ ^ (s : ℕ)) * V₀ l) := fun l s ↦ by
    obtain ⟨V', hV'br, hV'j⟩ := hWv l s
    have hm_le : m l s ≤ E_exp l + 2 :=
      (Finset.single_le_sum (f := fun x ↦ m l x) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ s)).trans (Nat.le_add_right _ 2)
    have hV_sub : Sup.IsBranchN A n (c l) (ζ ^ (s : ℕ) * b l) (m l s)
        (C (ζ ^ (s : ℕ)) * V₀ l) :=
      ⟨(hVs_br l s).1, (pow_dvd_pow X hm_le).trans (hVs_br l s).2⟩
    have hnu_s : IsUnit ((n : K) * (ζ ^ (s : ℕ) * b l) ^ (n - 1)) :=
      IsUnit.mk0 _ (mul_ne_zero (Nat.cast_ne_zero.mpr hn0.ne')
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hn0.ne')) (hb l).1)))
    have hcong := Sup.jetN_congr W (c l) (Sup.branchN_unique hn0 hnu_s hV_sub hV'br)
    have : Sup.jetN W (c l) (C (ζ ^ (s : ℕ)) * V₀ l) =
        (Sup.jetN W (c l) (C (ζ ^ (s : ℕ)) * V₀ l) - Sup.jetN W (c l) V') +
          Sup.jetN W (c l) V' := by ring
    rw [this]
    exact dvd_add hcong hV'j
  -- Divisibility `(X - C (c l))^{E_exp l} ∣ N0`
  have hN0_dvd_each : ∀ l : Fin r, (X - C (c l)) ^ (E_exp l) ∣ N0 := fun l ↦ by
    apply dvd_of_comp_shift
    have h1 : X ^ (E_exp l + 2) ∣
        Sup.jetN (prodTwist ζ n W) (c l) (V₀ l) - N0.comp (X + C (c l)) := by
      obtain ⟨H, hH⟩ := mod_dvd_prodTwist_sub_norm hn0 hζ A W
      have : Sup.jetN (prodTwist ζ n W) (c l) (V₀ l) - N0.comp (X + C (c l)) =
          Sup.jetN (X ^ n - C A) (c l) (V₀ l) * Sup.jetN H (c l) (V₀ l) := by
        rw [← jetN_C N0 (c l) (V₀ l), ← jetN_sub, hH, jetN_mul]
      rw [this, jetN_sub, jetN_X_pow, jetN_C]
      exact Dvd.dvd.mul_right (hV₀ l).2 _
    have h2 : X ^ (E_exp l) ∣ Sup.jetN (prodTwist ζ n W) (c l) (V₀ l) := by
      unfold prodTwist
      rw [jetN_prod, ← Fin.prod_univ_eq_prod_range]
      have hpow : X ^ (E_exp l) = ∏ s : Fin n, (X : K[X]) ^ (m l s) := by
        rw [Finset.prod_pow_eq_pow_sum]
      rw [hpow]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun s _ ↦ ?_
      rw [jetN_twistY]
      exact hw_dvd l s
    have h1' : X ^ (E_exp l) ∣
        Sup.jetN (prodTwist ζ n W) (c l) (V₀ l) - N0.comp (X + C (c l)) :=
      (pow_dvd_pow X (by omega)).trans h1
    have : N0.comp (X + C (c l)) =
        Sup.jetN (prodTwist ζ n W) (c l) (V₀ l) -
          (Sup.jetN (prodTwist ζ n W) (c l) (V₀ l) - N0.comp (X + C (c l))) := by ring
    rw [this]
    exact dvd_sub h2 h1'
  obtain ⟨hEdvd, _⟩ := prod_pow_dvd c hc E_exp N0 hN0_ne hN0_dvd_each
  obtain ⟨R_const, hR_const⟩ := hEdvd
  set E : K[X] := ∏ l : Fin r, (X - C (c l)) ^ (E_exp l)
  set T : K[X] := ∏ l : Fin r, (X - C (c l))
  have hE0 : E ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)
  have hT0 : T ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ X_sub_C_ne_zero _
  have hR0 : R_const ≠ 0 := fun h0 ↦ hN0_ne (by rw [hR_const, h0, mul_zero])
  have hEdeg : E.natDegree = M_tot := by
    rw [natDegree_prod_of_monic _ _ fun l _ ↦ (monic_X_sub_C (c l)).pow (E_exp l)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(monic_X_sub_C (c l)).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hRdeg : R_const.natDegree = 0 := by
    have := congrArg natDegree hR_const
    rw [natDegree_mul hE0 hR0, hEdeg] at this
    omega
  set κ : K := R_const.coeff 0
  have hR_eq_C : R_const = C κ := eq_C_of_natDegree_eq_zero hRdeg
  have hκ0 : κ ≠ 0 := fun h0 ↦ hR0 (by rw [hR_eq_C, h0, C_0])
  have hN0_eq : N0 = C κ * E := by rw [hR_const, hR_eq_C, mul_comm]
  -- Define `U₁`, `U₂`, and `k₀ = n - w`
  set k₀ : ℕ := n - w
  have hk0_pos : 0 < k₀ := by omega
  have hk0_lt : k₀ < n := by omega
  have hkw : k₀ + w = n := by omega
  set Wstar : K[X][X] := adjSup ζ n A W
  set P_mod : K[X][X] := X ^ n - C A
  have hPmon : P_mod.Monic := monic_X_pow_sub_C A hn0.ne'
  set U₁ : K[X][X] := (LOp n A dX W * Wstar) %ₘ P_mod
  set U₂ : K[X][X] := (LOp n A dC W * Wstar) %ₘ P_mod
  have hU1_deg : U₁ = 0 ∨ U₁.natDegree < n := natDegree_mod_X_pow_sub_C_lt hn0 A _
  have hU2_deg : U₂ = 0 ∨ U₂.natDegree < n := natDegree_mod_X_pow_sub_C_lt hn0 A _
  have hU1_dvd : P_mod ∣ LOp n A dX W * Wstar - U₁ :=
    ⟨(LOp n A dX W * Wstar) /ₘ P_mod, by
      have hdiv_eq := Polynomial.modByMonic_add_div (LOp n A dX W * Wstar) P_mod
      change LOp n A dX W * Wstar - (LOp n A dX W * Wstar) %ₘ P_mod = P_mod * _
      linear_combination -hdiv_eq⟩
  have hU2_dvd : P_mod ∣ LOp n A dC W * Wstar - U₂ :=
    ⟨(LOp n A dC W * Wstar) /ₘ P_mod, by
      have hdiv_eq := Polynomial.modByMonic_add_div (LOp n A dC W * Wstar) P_mod
      change LOp n A dC W * Wstar - (LOp n A dC W * Wstar) %ₘ P_mod = P_mod * _
      linear_combination -hdiv_eq⟩
  -- Local jet analysis of `U₁` and `U₂` at each `c l`
  have hloc : ∀ l : Fin r,
      let Rl : K[X] := C κ * ∏ i ∈ Finset.univ.erase l, (X + C (c l - c i)) ^ (E_exp i)
      (X - C (c l)) ^ (E_exp l) ∣ T * U₁.coeff k₀ ∧
      (X - C (c l)) ^ (E_exp l) ∣ U₂.coeff k₀ ∧
      X ^ (E_exp l + 1) ∣
        ((T * U₁.coeff k₀).comp (X + C (c l)) * (V₀ l) ^ k₀ -
          X ^ (E_exp l) * C (A.eval (c l) * Rl.coeff 0 *
            (∏ i ∈ Finset.univ.erase l, (c l - c i)) *
            ∑ s : Fin n, (m l s : K) * ζ ^ ((s : ℕ) * w))) := by
    intro l Rl
    have hN0_shift : N0.comp (X + C (c l)) = X ^ (E_exp l) * Rl := by
      rw [hN0_eq, mul_comp, C_comp]
      have hEsh : E.comp (X + C (c l)) =
          X ^ (E_exp l) * ∏ i ∈ Finset.univ.erase l, (X + C (c l - c i)) ^ (E_exp i) := by
        dsimp only [E]
        rw [prod_comp_aux, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
        congr 1
        · rw [pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [pow_comp, sub_comp, X_comp, C_comp, C_sub]; ring
      rw [hEsh]; dsimp only [Rl]; ring
    have hRl0 : Rl.coeff 0 = κ * ∏ i ∈ Finset.univ.erase l, (c l - c i) ^ (E_exp i) := by
      rw [coeff_zero_eq_eval_zero]
      dsimp only [Rl]
      rw [eval_mul, eval_C, eval_prod]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [eval_pow, eval_add, eval_X, eval_C, zero_add]
    have hRl_ne : Rl.coeff 0 ≠ 0 := by
      rw [hRl0]
      exact mul_ne_zero hκ0 (Finset.prod_ne_zero_iff.mpr fun i hi ↦
        pow_ne_zero _ (sub_ne_zero.mpr fun heq ↦ (Finset.mem_erase.mp hi).1 (hc heq.symm)))
    -- Product of `g_s` has unit constant term
    choose gs hgs using fun s : Fin n ↦ hw_dvd l s
    have hgs_unit : ∀ s : Fin n, IsUnit ((gs s).coeff 0) := by
      have hprod_jet : X ^ (E_exp l + 2) ∣
          (∏ s : Fin n, Sup.jetN W (c l) (C (ζ ^ (s : ℕ)) * V₀ l)) - X ^ (E_exp l) * Rl := by
        obtain ⟨H, hH⟩ := mod_dvd_prodTwist_sub_norm hn0 hζ A W
        have h1 : Sup.jetN (prodTwist ζ n W) (c l) (V₀ l) =
            ∏ s : Fin n, Sup.jetN W (c l) (C (ζ ^ (s : ℕ)) * V₀ l) := by
          unfold prodTwist
          rw [jetN_prod, ← Fin.prod_univ_eq_prod_range]
          exact Finset.prod_congr rfl fun s _ ↦ jetN_twistY ζ s W (c l) (V₀ l)
        rw [← h1, ← hN0_shift, ← jetN_C N0 (c l) (V₀ l), ← jetN_sub, hH, jetN_mul, jetN_sub,
          jetN_X_pow, jetN_C]
        exact Dvd.dvd.mul_right (hV₀ l).2 _
      have hprod_gs : ∏ s : Fin n, Sup.jetN W (c l) (C (ζ ^ (s : ℕ)) * V₀ l) =
          X ^ (E_exp l) * ∏ s : Fin n, gs s := by
        conv_lhs => enter [2, s]; rw [hgs s]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [hprod_gs, ← mul_sub, show E_exp l + 2 = E_exp l + 2 from rfl, pow_add] at hprod_jet
      have h2 := mul_dvd_mul_iff_left (pow_ne_zero (E_exp l) (X_ne_zero (R := K))) |>.mp hprod_jet
      have hX : (X : K[X]) ∣ (∏ s : Fin n, gs s) - Rl :=
        (dvd_pow_self (X : K[X]) (by decide : (2 : ℕ) ≠ 0)).trans h2
      have hc_eq : (∏ s : Fin n, gs s).coeff 0 = Rl.coeff 0 :=
        sub_eq_zero.mp (by rw [← coeff_sub]; exact X_dvd_iff.mp hX)
      have hprod_ne : (∏ s : Fin n, (gs s).coeff 0) ≠ 0 := by
        have : (∏ s : Fin n, gs s).coeff 0 = ∏ s : Fin n, (gs s).coeff 0 := by
          simp [coeff_zero_eq_eval_zero, eval_prod]
        rwa [← this, hc_eq]
      exact fun s ↦ IsUnit.mk0 _ ((Finset.prod_ne_zero_iff.mp hprod_ne) s (Finset.mem_univ s))
    -- Sheet-by-sheet divisibility of `U₁` and `U₂`
    have hsheet : ∀ s : Fin n,
        X ^ (E_exp l) ∣ Sup.jetN U₂ (c l) (C (ζ ^ (s : ℕ)) * V₀ l) ∧
        X ^ (E_exp l + 1) ∣
          X * Sup.jetN U₁ (c l) (C (ζ ^ (s : ℕ)) * V₀ l) -
            X ^ (E_exp l) * C ((n : K) * A.eval (c l) * (m l s : K) * Rl.coeff 0) := by
      intro s
      set Vs := C (ζ ^ (s : ℕ)) * V₀ l
      set ws_star := Sup.jetN Wstar (c l) Vs
      set ks := E_exp l - m l s
      have hmks : m l s + ks = E_exp l := Nat.add_sub_of_le
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s))
      have hWWs : X ^ (E_exp l + 2) ∣
          (X ^ (m l s) * gs s) * ws_star - X ^ (E_exp l) * Rl := by
        obtain ⟨M_q, hMq⟩ := mod_dvd_mul_adjSup hn0 hζ A W
        rw [← hgs s, ← hN0_shift, ← jetN_mul, ← jetN_C N0 (c l) Vs, ← jetN_sub, hMq, jetN_mul,
          jetN_sub, jetN_X_pow, jetN_C]
        exact Dvd.dvd.mul_right (hVs_br l s).2 _
      have hks2 : X ^ (ks + 2) ∣ gs s * ws_star - X ^ ks * Rl := by
        have h1 : (X ^ (m l s) * gs s) * ws_star - X ^ (E_exp l) * Rl =
            X ^ (m l s) * (gs s * ws_star - X ^ ks * Rl) := by
          rw [← hmks, pow_add]; ring
        have h2 : (X : K[X]) ^ (E_exp l + 2) = X ^ (m l s) * X ^ (ks + 2) := by
          rw [← pow_add, show m l s + (ks + 2) = E_exp l + 2 by omega]
        rw [h1, h2] at hWWs
        exact (mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero (R := K)))).mp hWWs
      have hws_dvd : X ^ ks ∣ ws_star := by
        have h1 : X ^ ks ∣ gs s * ws_star := by
          have : gs s * ws_star = (gs s * ws_star - X ^ ks * Rl) + X ^ ks * Rl := by ring
          rw [this]
          exact dvd_add ((pow_dvd_pow X (by omega)).trans hks2) (dvd_mul_right _ _)
        exact Jac.X_pow_dvd_of_mul (hgs_unit s) h1
      obtain ⟨hs_poly, hws_eq⟩ := hws_dvd
      have hgh_Rl : X ^ 2 ∣ gs s * hs_poly - Rl := by
        rw [hws_eq, show gs s * (X ^ ks * hs_poly) - X ^ ks * Rl =
          X ^ ks * (gs s * hs_poly - Rl) by ring, pow_add] at hks2
        exact (mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero (R := K)))).mp hks2
      have hgh0 : (gs s * hs_poly).coeff 0 = Rl.coeff 0 :=
        sub_eq_zero.mp (by
          rw [← coeff_sub]
          exact X_dvd_iff.mp ((dvd_pow_self (X : K[X]) (by decide : (2 : ℕ) ≠ 0)).trans hgh_Rl))
      -- `U₂` part
      have hU2_s : X ^ (E_exp l) ∣ Sup.jetN U₂ (c l) Vs := by
        obtain ⟨Q2, hQ2⟩ := hU2_dvd
        have hmod2 : X ^ (E_exp l + 2) ∣ Sup.jetN (LOp n A dC W * Wstar) (c l) Vs -
            Sup.jetN U₂ (c l) Vs := by
          rw [← jetN_sub, hQ2, jetN_mul, jetN_sub, jetN_X_pow, jetN_C]
          exact Dvd.dvd.mul_right (hVs_br l s).2 _
        have hch2 := jetN_LOp_dC A (hc' l) (hVs_br l s).2 W
        have hL2_dvd : X ^ (E_exp l) ∣ Sup.jetN (LOp n A dC W) (c l) Vs * ws_star := by
          have hA_dC : X ^ (m l s) ∣ (n : K[X]) * A.comp (X + C (c l)) *
              dC (Sup.jetN W (c l) Vs) := by
            rw [hgs s, Derivation.leibniz, dC_X_pow, smul_zero, add_zero, smul_eq_mul]
            exact ⟨(n : K[X]) * A.comp (X + C (c l)) * dC (gs s), by ring⟩
          have hL2_m : X ^ (m l s) ∣ Sup.jetN (LOp n A dC W) (c l) Vs := by
            have : Sup.jetN (LOp n A dC W) (c l) Vs =
                (n : K[X]) * A.comp (X + C (c l)) * dC (Sup.jetN W (c l) Vs) -
                  ((n : K[X]) * A.comp (X + C (c l)) * dC (Sup.jetN W (c l) Vs) -
                    Sup.jetN (LOp n A dC W) (c l) Vs) := by ring
            rw [this]
            exact dvd_sub hA_dC ((pow_dvd_pow X (by omega)).trans hch2)
          rw [hws_eq, ← hmks, pow_add]
          obtain ⟨T2, hT2⟩ := hL2_m
          exact ⟨T2 * hs_poly, by rw [hT2]; ring⟩
        rw [jetN_mul] at hmod2
        have : Sup.jetN U₂ (c l) Vs = Sup.jetN (LOp n A dC W) (c l) Vs * ws_star -
            (Sup.jetN (LOp n A dC W) (c l) Vs * ws_star - Sup.jetN U₂ (c l) Vs) := by ring
        rw [this]
        exact dvd_sub hL2_dvd ((pow_dvd_pow X (by omega)).trans hmod2)
      -- `U₁` part
      have hU1_s : X ^ (E_exp l + 1) ∣
          X * Sup.jetN U₁ (c l) Vs -
            X ^ (E_exp l) * C ((n : K) * A.eval (c l) * (m l s : K) * Rl.coeff 0) := by
        obtain ⟨Q1, hQ1⟩ := hU1_dvd
        have hmod1 : X ^ (E_exp l + 2) ∣
            Sup.jetN (LOp n A dX W) (c l) Vs * ws_star - Sup.jetN U₁ (c l) Vs := by
          rw [← jetN_mul, ← jetN_sub, hQ1, jetN_mul, jetN_sub, jetN_X_pow, jetN_C]
          exact Dvd.dvd.mul_right (hVs_br l s).2 _
        have hch1 : X ^ (E_exp l + 1) ∣
            (n : K[X]) * A.comp (X + C (c l)) * derivative (Sup.jetN W (c l) Vs) -
              Sup.jetN (LOp n A dX W) (c l) Vs :=
          jetN_LOp_dX A (c l) (hVs_br l s).2 W
        have hstep1 : X ^ (E_exp l + 1) ∣
            X * Sup.jetN U₁ (c l) Vs -
              X * ((n : K[X]) * A.comp (X + C (c l)) * derivative (Sup.jetN W (c l) Vs)) *
                ws_star := by
          have ha : X ^ (E_exp l + 1) ∣
              X * (Sup.jetN U₁ (c l) Vs - Sup.jetN (LOp n A dX W) (c l) Vs * ws_star) := by
            have := dvd_neg.mpr ((pow_dvd_pow X (by omega : E_exp l + 1 ≤ E_exp l + 2)).trans hmod1)
            rw [neg_sub] at this
            exact Dvd.dvd.mul_left this X
          have hb1 : X ^ (E_exp l + 1) ∣
              X * ws_star * (Sup.jetN (LOp n A dX W) (c l) Vs -
                (n : K[X]) * A.comp (X + C (c l)) * derivative (Sup.jetN W (c l) Vs)) := by
            have := dvd_neg.mpr hch1
            rw [neg_sub] at this
            exact Dvd.dvd.mul_left this _
          have hid : X * Sup.jetN U₁ (c l) Vs -
              X * ((n : K[X]) * A.comp (X + C (c l)) * derivative (Sup.jetN W (c l) Vs)) *
                ws_star =
              X * (Sup.jetN U₁ (c l) Vs - Sup.jetN (LOp n A dX W) (c l) Vs * ws_star) +
                X * ws_star * (Sup.jetN (LOp n A dX W) (c l) Vs -
                  (n : K[X]) * A.comp (X + C (c l)) * derivative (Sup.jetN W (c l) Vs)) := by
            ring
          rw [hid]; exact dvd_add ha hb1
        have hexpr : X * ((n : K[X]) * A.comp (X + C (c l)) * derivative (Sup.jetN W (c l) Vs)) *
            ws_star =
            X ^ (E_exp l) * ((n : K[X]) * A.comp (X + C (c l)) *
              ((m l s : K[X]) * (gs s * hs_poly) + X * derivative (gs s) * hs_poly)) := by
          have hd_eq := X_mul_deriv_X_pow_mul (m l s) (gs s)
          rw [hgs s, hws_eq]
          have : X * ((n : K[X]) * A.comp (X + C (c l)) * derivative (X ^ m l s * gs s)) *
              (X ^ ks * hs_poly) =
              (n : K[X]) * A.comp (X + C (c l)) * (X * derivative (X ^ m l s * gs s)) *
                (X ^ ks * hs_poly) := by ring
          rw [this, hd_eq]
          have hpow : (X : K[X]) ^ (m l s) * X ^ ks = X ^ (E_exp l) := by rw [← pow_add, hmks]
          linear_combination ((n : K[X]) * A.comp (X + C (c l)) *
            ((m l s : K[X]) * gs s + X * derivative (gs s)) * hs_poly) * hpow
        have hstep2 : X ^ (E_exp l + 1) ∣
            X ^ (E_exp l) * ((n : K[X]) * A.comp (X + C (c l)) *
              ((m l s : K[X]) * (gs s * hs_poly) + X * derivative (gs s) * hs_poly)) -
            X ^ (E_exp l) * C ((n : K) * A.eval (c l) * (m l s : K) * Rl.coeff 0) := by
          rw [← mul_sub, pow_succ]
          refine mul_dvd_mul_left (X ^ (E_exp l)) (X_dvd_iff.mpr ?_)
          have hgh_ev : (gs s).eval 0 * hs_poly.eval 0 = Rl.coeff 0 := by
            rw [← eval_mul, ← coeff_zero_eq_eval_zero]; exact hgh0
          rw [coeff_sub, coeff_C_zero, coeff_zero_eq_eval_zero]
          simp only [eval_mul, eval_add, eval_natCast, eval_comp, eval_X, eval_C, zero_add,
            zero_mul, add_zero]
          rw [hgh_ev]
          ring
        rw [hexpr] at hstep1
        have : X * Sup.jetN U₁ (c l) Vs -
            X ^ (E_exp l) * C ((n : K) * A.eval (c l) * (m l s : K) * Rl.coeff 0) =
            (X * Sup.jetN U₁ (c l) Vs -
              X ^ (E_exp l) * ((n : K[X]) * A.comp (X + C (c l)) *
                ((m l s : K[X]) * (gs s * hs_poly) + X * derivative (gs s) * hs_poly))) +
            (X ^ (E_exp l) * ((n : K[X]) * A.comp (X + C (c l)) *
                ((m l s : K[X]) * (gs s * hs_poly) + X * derivative (gs s) * hs_poly)) -
              X ^ (E_exp l) * C ((n : K) * A.eval (c l) * (m l s : K) * Rl.coeff 0)) := by ring
        rw [this]; exact dvd_add hstep1 hstep2
      exact ⟨hU2_s, hU1_s⟩
    -- Apply Fourier inversion to `U₂` and `U₁`
    have hV0_unit : IsUnit (((V₀ l) ^ k₀).coeff 0) := by
      rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, (hV₀ l).1]
      exact IsUnit.mk0 _ (pow_ne_zero _ (hb l).1)
    have hn_unit : IsUnit (n : K) := IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hn0.ne')
    have hU2_fourier : X ^ (E_exp l) ∣
        C (n : K) * (U₂.coeff k₀).comp (X + C (c l)) * (V₀ l) ^ k₀ := by
      rw [← jet_fourier_inv hn hζ hw1 hwn U₂ hU2_deg (c l) (V₀ l), ← Fin.sum_univ_eq_sum_range]
      exact Finset.dvd_sum fun s _ ↦ Dvd.dvd.mul_left (hsheet s).1 _
    have hU2_comp : X ^ (E_exp l) ∣ (U₂.coeff k₀).comp (X + C (c l)) := by
      have h1 : X ^ (E_exp l) ∣ (C (n : K) * (V₀ l) ^ k₀) * (U₂.coeff k₀).comp (X + C (c l)) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hU2_fourier
      refine Jac.X_pow_dvd_of_mul ?_ h1
      rw [coeff_C_mul]
      exact hn_unit.mul hV0_unit
    -- `T.comp (X + C (c l))`
    set Tl_rest : K[X] := ∏ i ∈ Finset.univ.erase l, (X + C (c l - c i))
    have hT_shift : T.comp (X + C (c l)) = X * Tl_rest := by
      dsimp only [T]
      rw [prod_comp_aux, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      congr 1
      · rw [sub_comp, X_comp, C_comp, add_sub_cancel_right]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [sub_comp, X_comp, C_comp, C_sub]; ring
    have hTl0 : Tl_rest.coeff 0 = ∏ i ∈ Finset.univ.erase l, (c l - c i) := by
      rw [coeff_zero_eq_eval_zero]
      dsimp only [Tl_rest]
      rw [eval_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [eval_add, eval_X, eval_C, zero_add]
    have hU1_fourier : X ^ (E_exp l + 1) ∣
        C (n : K) * ((T * U₁.coeff k₀).comp (X + C (c l)) * (V₀ l) ^ k₀ -
          X ^ (E_exp l) * C (A.eval (c l) * Rl.coeff 0 *
            (∏ i ∈ Finset.univ.erase l, (c l - c i)) *
            ∑ s : Fin n, (m l s : K) * ζ ^ ((s : ℕ) * w))) := by
      have hsum_s : X ^ (E_exp l + 1) ∣
          Tl_rest * ∑ s : Fin n, (C (ζ ^ ((s : ℕ) * w)) *
            (X * Sup.jetN U₁ (c l) (C (ζ ^ (s : ℕ)) * V₀ l) -
              X ^ (E_exp l) * C ((n : K) * A.eval (c l) * (m l s : K) * Rl.coeff 0))) :=
        Dvd.dvd.mul_left (Finset.dvd_sum fun s _ ↦ Dvd.dvd.mul_left (hsheet s).2 _) Tl_rest
      have hfourier := jet_fourier_inv hn hζ hw1 hwn U₁ hU1_deg (c l) (V₀ l)
      rw [← Fin.sum_univ_eq_sum_range] at hfourier
      have hrew : Tl_rest * ∑ s : Fin n, (C (ζ ^ ((s : ℕ) * w)) *
            (X * Sup.jetN U₁ (c l) (C (ζ ^ (s : ℕ)) * V₀ l) -
              X ^ (E_exp l) * C ((n : K) * A.eval (c l) * (m l s : K) * Rl.coeff 0))) =
          C (n : K) * ((T * U₁.coeff k₀).comp (X + C (c l)) * (V₀ l) ^ k₀) -
            Tl_rest * X ^ (E_exp l) * C ((n : K) * A.eval (c l) * Rl.coeff 0 *
              ∑ s : Fin n, (m l s : K) * ζ ^ ((s : ℕ) * w)) := by
        conv_lhs => simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        have hL : ∑ x : Fin n, Tl_rest * (C (ζ ^ ((x : ℕ) * w)) *
            (X * Sup.jetN U₁ (c l) (C (ζ ^ (x : ℕ)) * V₀ l))) =
            (X * Tl_rest) * ∑ x : Fin n, C (ζ ^ ((x : ℕ) * w)) *
              Sup.jetN U₁ (c l) (C (ζ ^ (x : ℕ)) * V₀ l) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
        have hR : ∑ x : Fin n, Tl_rest * (C (ζ ^ ((x : ℕ) * w)) *
            (X ^ (E_exp l) * C ((n : K) * A.eval (c l) * (m l x : K) * Rl.coeff 0))) =
            Tl_rest * X ^ (E_exp l) * C ((n : K) * A.eval (c l) * Rl.coeff 0 *
              ∑ s : Fin n, (m l s : K) * ζ ^ ((s : ℕ) * w)) := by
          have hc_eq : C ((n : K) * A.eval (c l) * Rl.coeff 0 *
              ∑ s : Fin n, (m l s : K) * ζ ^ ((s : ℕ) * w)) =
              ∑ x : Fin n, C (ζ ^ ((x : ℕ) * w)) *
                C ((n : K) * A.eval (c l) * (m l x : K) * Rl.coeff 0) := by
            rw [Finset.mul_sum, map_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← C_mul]; congr 1; ring
          rw [hc_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hL, hR, hfourier, mul_comp, hT_shift]
        dsimp only [k₀]
        ring
      rw [hrew] at hsum_s
      have hTl_diff : X ^ (E_exp l + 1) ∣
          (Tl_rest - C (Tl_rest.coeff 0)) * X ^ (E_exp l) *
            C ((n : K) * A.eval (c l) * Rl.coeff 0 *
              ∑ s : Fin n, (m l s : K) * ζ ^ ((s : ℕ) * w)) := by
        have hXd : X ∣ Tl_rest - C (Tl_rest.coeff 0) :=
          X_dvd_iff.mpr (by rw [coeff_sub, coeff_C_zero, sub_self])
        obtain ⟨Qt, hQt⟩ := hXd
        exact ⟨Qt * C ((n : K) * A.eval (c l) * Rl.coeff 0 *
          ∑ s : Fin n, (m l s : K) * ζ ^ ((s : ℕ) * w)), by rw [hQt, pow_succ']; ring⟩
      have hcomb := dvd_add hsum_s hTl_diff
      have hid : (C (n : K) * ((T * U₁.coeff k₀).comp (X + C (c l)) * (V₀ l) ^ k₀) -
          Tl_rest * X ^ (E_exp l) * C ((n : K) * A.eval (c l) * Rl.coeff 0 *
            ∑ s : Fin n, (m l s : K) * ζ ^ ((s : ℕ) * w))) +
          (Tl_rest - C (Tl_rest.coeff 0)) * X ^ (E_exp l) *
            C ((n : K) * A.eval (c l) * Rl.coeff 0 *
              ∑ s : Fin n, (m l s : K) * ζ ^ ((s : ℕ) * w)) =
          C (n : K) * ((T * U₁.coeff k₀).comp (X + C (c l)) * (V₀ l) ^ k₀ -
            X ^ (E_exp l) * C (A.eval (c l) * Rl.coeff 0 *
              (∏ i ∈ Finset.univ.erase l, (c l - c i)) *
              ∑ s : Fin n, (m l s : K) * ζ ^ ((s : ℕ) * w))) := by
        rw [hTl0]; simp only [C_mul]; ring
      rwa [hid] at hcomb
    have hU1_exact : X ^ (E_exp l + 1) ∣
        (T * U₁.coeff k₀).comp (X + C (c l)) * (V₀ l) ^ k₀ -
          X ^ (E_exp l) * C (A.eval (c l) * Rl.coeff 0 *
            (∏ i ∈ Finset.univ.erase l, (c l - c i)) *
            ∑ s : Fin n, (m l s : K) * ζ ^ ((s : ℕ) * w)) := by
      refine Jac.X_pow_dvd_of_mul ?_ hU1_fourier
      rw [coeff_C_zero]; exact hn_unit
    have hU1_comp : X ^ (E_exp l) ∣ (T * U₁.coeff k₀).comp (X + C (c l)) := by
      have h1 : X ^ (E_exp l) ∣ (T * U₁.coeff k₀).comp (X + C (c l)) * (V₀ l) ^ k₀ := by
        have hsub := (pow_dvd_pow X (by omega : E_exp l ≤ E_exp l + 1)).trans hU1_exact
        have : (T * U₁.coeff k₀).comp (X + C (c l)) * (V₀ l) ^ k₀ =
            ((T * U₁.coeff k₀).comp (X + C (c l)) * (V₀ l) ^ k₀ -
              X ^ (E_exp l) * C (A.eval (c l) * Rl.coeff 0 *
                (∏ i ∈ Finset.univ.erase l, (c l - c i)) *
                ∑ s : Fin n, (m l s : K) * ζ ^ ((s : ℕ) * w))) +
            X ^ (E_exp l) * C (A.eval (c l) * Rl.coeff 0 *
              (∏ i ∈ Finset.univ.erase l, (c l - c i)) *
              ∑ s : Fin n, (m l s : K) * ζ ^ ((s : ℕ) * w)) := by ring
        rw [this]; exact dvd_add hsub (dvd_mul_right _ _)
      rw [mul_comm] at h1
      exact Jac.X_pow_dvd_of_mul hV0_unit h1
    exact ⟨dvd_of_comp_shift _ _ _ hU1_comp, dvd_of_comp_shift _ _ _ hU2_comp, hU1_exact⟩
  -- Global divisibility by `N0 = C κ * E`: construct `S` and `Q`
  have hE_dvd_TU1 : E ∣ T * U₁.coeff k₀ := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) fun l _ ↦ (hloc l).1
    exact IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr fun h' ↦ hij (hc h')).isUnit)
  have hE_dvd_U2 : E ∣ U₂.coeff k₀ := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) fun l _ ↦ (hloc l).2.1
    exact IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr fun h' ↦ hij (hc h')).isUnit)
  obtain ⟨S₀, hS0⟩ := hE_dvd_TU1
  obtain ⟨Q₀, hQ0⟩ := hE_dvd_U2
  set S : K[X] := C κ⁻¹ * S₀
  set Q : K[X] := C κ⁻¹ * Q₀
  have hCκ : C κ * C κ⁻¹ = (1 : K[X]) := by rw [← C_mul, mul_inv_cancel₀ hκ0, C_1]
  have hS_eq : T * U₁.coeff k₀ = N0 * S := by
    rw [hS0, hN0_eq]
    dsimp only [S]
    linear_combination (-(E * S₀)) * hCκ
  have hQ_eq : U₂.coeff k₀ = N0 * Q := by
    rw [hQ0, hN0_eq]
    dsimp only [Q]
    linear_combination (-(E * Q₀)) * hCκ
  -- Weighted degree bounds on `U₁`, `U₂`, hence degree bounds on `S`, `Q`
  have hWstar_wt : Wt n d ((n - 1) * M_tot) Wstar := by
    have hcard : ((Finset.range n).erase 0).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hn0), Finset.card_range]
    have hp := Wt_prod ((Finset.range n).erase 0) (fun s ↦ twistY ζ s W) n d M_tot
      (fun s _ ↦ Wt_twistY ζ s n d M_tot hWwt)
    rw [hcard] at hp
    exact Wt_modByMonic hn0 hAd.le _ le_rfl hp
  have hU1_wt : Wt n d (n * M_tot + n * d - n) U₁ := by
    have h1 := Wt_mul (Wt_LOp_dX hn0 hAd.le hWwt) hWstar_wt
    have he : (M_tot + n * d - n) + (n - 1) * M_tot = n * M_tot + n * d - n := by
      have : 1 ≤ n := by omega
      have : 1 ≤ d := by omega
      have : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      have : M_tot + (n - 1) * M_tot = n * M_tot := by
        cases n with
        | zero => omega
        | succ m' => simp [Nat.succ_mul, add_comm]
      omega
    rw [he] at h1
    exact Wt_modByMonic hn0 hAd.le _ le_rfl h1
  have hU2_wt : Wt n d (n * M_tot + n * d) U₂ := by
    have h1 := Wt_mul (Wt_LOp_dC hAd.le hWwt) hWstar_wt
    have he : (M_tot + n * d) + (n - 1) * M_tot = n * M_tot + n * d := by
      cases n with
      | zero => omega
      | succ m' => simp [Nat.succ_mul]; ring
    rw [he] at h1
    exact Wt_modByMonic hn0 hAd.le _ le_rfl h1
  have hTdeg : T.natDegree = r := by
    rw [natDegree_prod_of_monic _ _ fun l _ ↦ monic_X_sub_C (c l)]
    simp
  have hN0_exact_deg : N0.natDegree = M_tot := by
    rw [hN0_eq, natDegree_C_mul hκ0, hEdeg]
  have hS_deg : S.natDegree < g + r := by
    by_cases hS_zero : S = 0
    · rw [hS_zero, natDegree_zero]; exact Nat.add_pos_right _ hr
    have hU1k_ne : U₁.coeff k₀ ≠ 0 := fun h0 ↦ hS_zero (by
      rw [h0, mul_zero] at hS_eq
      exact (mul_eq_zero.mp hS_eq.symm).resolve_left hN0_ne)
    have hwt1 := hU1_wt k₀ (U₁.coeff k₀).natDegree (leadingCoeff_ne_zero.mpr hU1k_ne)
    have hdeg_eq := congrArg natDegree hS_eq
    rw [natDegree_mul hT0 hU1k_ne, natDegree_mul hN0_ne hS_zero, hTdeg, hN0_exact_deg] at hdeg_eq
    have hn_le_nd : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
    have hwt1' : n * (U₁.coeff k₀).natDegree + d * k₀ + n ≤ n * M_tot + n * d :=
      (Nat.le_sub_iff_add_le (le_trans hn_le_nd (Nat.le_add_left _ _))).mp hwt1
    have hr1 : (r - 1) + 1 = r := Nat.sub_add_cancel hr
    have h1 : S.natDegree * n ≤ (r - 1) * n + w * d := by
      have : d * k₀ + w * d = n * d := by rw [← hkw]; ring
      rw [← hr1] at hdeg_eq
      nlinarith
    have h2 : S.natDegree ≤ (r - 1) + (w * d) / n :=
      calc S.natDegree = (S.natDegree * n) / n := (Nat.mul_div_cancel _ hn0).symm
        _ ≤ ((r - 1) * n + w * d) / n := Nat.div_le_div_right h1
        _ = (w * d) / n + (r - 1) := by rw [add_comm ((r - 1) * n), Nat.add_mul_div_right _ _ hn0]
        _ = (r - 1) + (w * d) / n := add_comm _ _
    dsimp only [g]
    omega
  have hQ_deg : Q.natDegree ≤ g := by
    by_cases hQ_zero : Q = 0
    · rw [hQ_zero, natDegree_zero]; exact Nat.zero_le _
    have hU2k_ne : U₂.coeff k₀ ≠ 0 := fun h0 ↦ hQ_zero (by
      rw [h0] at hQ_eq
      exact (mul_eq_zero.mp hQ_eq.symm).resolve_left hN0_ne)
    have hwt2 := hU2_wt k₀ (U₂.coeff k₀).natDegree (leadingCoeff_ne_zero.mpr hU2k_ne)
    have hdeg_eq := congrArg natDegree hQ_eq
    rw [natDegree_mul hN0_ne hQ_zero, hN0_exact_deg] at hdeg_eq
    have h1 : n * Q.natDegree ≤ w * d := by
      have : d * k₀ + w * d = n * d := by rw [← hkw]; ring
      nlinarith
    exact (Nat.le_div_iff_mul_le hn0).mpr (by linarith)
  -- Compatibility equation modulo `P_mod = X^n - C A`
  have hWW_mod : P_mod ∣ W * Wstar - C N0 := mod_dvd_mul_adjSup hn0 hζ A W
  have hrel1 : P_mod ∣ W * U₁ - C N0 * LOp n A dX W := by
    have : W * U₁ - C N0 * LOp n A dX W =
        LOp n A dX W * (W * Wstar - C N0) - W * (LOp n A dX W * Wstar - U₁) := by ring
    rw [this]
    exact dvd_sub (Dvd.dvd.mul_left hWW_mod _) (Dvd.dvd.mul_left hU1_dvd _)
  have hrel2 : P_mod ∣ W * U₂ - C N0 * LOp n A dC W := by
    have : W * U₂ - C N0 * LOp n A dC W =
        LOp n A dC W * (W * Wstar - C N0) - W * (LOp n A dC W * Wstar - U₂) := by ring
    rw [this]
    exact dvd_sub (Dvd.dvd.mul_left hWW_mod _) (Dvd.dvd.mul_left hU2_dvd _)
  have hd_rel1 := Dvd.dvd.mul_right (LOp_dvd_of_dvd dC hrel1) Wstar
  have hd_rel2 := Dvd.dvd.mul_right (LOp_dvd_of_dvd dX hrel2) Wstar
  simp only [map_sub, Derivation.leibniz, LOp_C, smul_eq_mul] at hd_rel1 hd_rel2
  set Diff : K[X][X] :=
    C N0 * (LOp n A dC U₁ - LOp n A dX U₂) -
      C ((n : K[X]) * A * dC N0) * U₁ + C ((n : K[X]) * A * dX N0) * U₂ -
      C N0 * (C ((n : K[X]) * dC A) * U₁ - C ((n : K[X]) * dX A) * U₂)
  have hDiff_dvd : P_mod ∣ Diff := by
    have hcomm := LOp_comm n A W
    have hid : Diff =
        ((W * LOp n A dC U₁ + U₁ * LOp n A dC W -
          (C N0 * LOp n A dC (LOp n A dX W) +
            LOp n A dX W * C ((n : K[X]) * A * dC N0))) * Wstar) -
        ((W * LOp n A dX U₂ + U₂ * LOp n A dX W -
          (C N0 * LOp n A dX (LOp n A dC W) +
            LOp n A dC W * C ((n : K[X]) * A * dX N0))) * Wstar) -
        (LOp n A dC U₁ - LOp n A dX U₂) * (W * Wstar - C N0) -
        U₁ * (LOp n A dC W * Wstar - U₂) +
        U₂ * (LOp n A dX W * Wstar - U₁) +
        C ((n : K[X]) * A * dC N0) * (LOp n A dX W * Wstar - U₁) -
        C ((n : K[X]) * A * dX N0) * (LOp n A dC W * Wstar - U₂) +
        C N0 * (LOp n A dC (LOp n A dX W) - LOp n A dX (LOp n A dC W) -
          (C ((n : K[X]) * dC A) * LOp n A dX W -
            C ((n : K[X]) * dX A) * LOp n A dC W)) * Wstar +
        C N0 * C ((n : K[X]) * dC A) * (LOp n A dX W * Wstar - U₁) -
        C N0 * C ((n : K[X]) * dX A) * (LOp n A dC W * Wstar - U₂) := by
      dsimp only [Diff]; ring
    rw [hid, hcomm, sub_self, mul_zero, zero_mul, add_zero]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add (dvd_add (dvd_sub (dvd_sub (dvd_sub hd_rel1 hd_rel2)
      (Dvd.dvd.mul_left hWW_mod _)) (Dvd.dvd.mul_left hU2_dvd _)) (Dvd.dvd.mul_left hU1_dvd _))
      (Dvd.dvd.mul_left hU1_dvd _)) (Dvd.dvd.mul_left hU2_dvd _)) (Dvd.dvd.mul_left hU1_dvd _))
      (Dvd.dvd.mul_left hU2_dvd _)
  have hDiff_lt : Diff = 0 ∨ Diff.natDegree < n := by
    have hlt_C : ∀ (p : K[X]) (F : K[X][X]), (F = 0 ∨ F.natDegree < n) →
        C p * F = 0 ∨ (C p * F).natDegree < n := fun p F hF ↦ by
      by_cases h0 : C p * F = 0
      · exact Or.inl h0
      · right
        rcases hF with rfl | hlt
        · simp at h0
        · exact lt_of_le_of_lt (natDegree_C_mul_le p F) hlt
    have hlt_add : ∀ (F G : K[X][X]), (F = 0 ∨ F.natDegree < n) → (G = 0 ∨ G.natDegree < n) →
        F + G = 0 ∨ (F + G).natDegree < n := fun F G hF hG ↦ by
      by_cases h0 : F + G = 0
      · exact Or.inl h0
      · right
        refine lt_of_le_of_lt (natDegree_add_le F G) (max_lt ?_ ?_)
        · rcases hF with rfl | h
          · rw [natDegree_zero]; exact hn0
          · exact h
        · rcases hG with rfl | h
          · rw [natDegree_zero]; exact hn0
          · exact h
    have hlt_sub : ∀ (F G : K[X][X]), (F = 0 ∨ F.natDegree < n) → (G = 0 ∨ G.natDegree < n) →
        F - G = 0 ∨ (F - G).natDegree < n := fun F G hF hG ↦ by
      rw [sub_eq_add_neg]
      refine hlt_add F (-G) hF ?_
      rcases hG with rfl | h
      · exact Or.inl neg_zero
      · exact Or.inr (by rwa [natDegree_neg])
    exact hlt_sub _ _
      (hlt_add _ _
        (hlt_sub _ _
          (hlt_C N0 _ (hlt_sub _ _ (natDegree_LOp_lt dC hU1_deg) (natDegree_LOp_lt dX hU2_deg)))
          (hlt_C _ _ hU1_deg))
        (hlt_C _ _ hU2_deg))
      (hlt_C N0 _ (hlt_sub _ _ (hlt_C _ _ hU1_deg) (hlt_C _ _ hU2_deg)))
  have hDiff_zero : Diff = 0 := by
    by_contra hnz
    have hlt := hDiff_lt.resolve_left hnz
    have hdeg_le := natDegree_le_of_dvd hDiff_dvd hnz
    rw [natDegree_X_pow_sub_C] at hdeg_le
    omega
  -- Extract `.coeff k₀` and deduce `(L_{n,w})`
  have hcoeff0 : Diff.coeff k₀ = 0 := by rw [hDiff_zero, coeff_zero]
  dsimp only [Diff] at hcoeff0
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_LOp, dX_apply] at hcoeff0
  have hδT : dC T = 0 := dC_prod_eq_zero _ _ fun l _ ↦ dC_X_sub_C (c l) (hc' l)
  have hdC_S : T * dC (U₁.coeff k₀) = dC N0 * S + N0 * dC S := by
    have := congrArg dC hS_eq
    rw [Derivation.leibniz, Derivation.leibniz, hδT] at this
    simp only [smul_eq_mul, mul_zero] at this
    linear_combination this
  have hdX_Q : derivative (U₂.coeff k₀) = derivative N0 * Q + N0 * derivative Q := by
    have := congrArg derivative hQ_eq
    rw [derivative_mul] at this
    linear_combination this
  have hL_eq : (n : K[X]) * A * dC S - (w : K[X]) * dC A * S =
      T * ((n : K[X]) * A * derivative Q - (w : K[X]) * derivative A * Q) := by
    have hnw_cast : ((n : K[X]) - (k₀ : K[X])) = (w : K[X]) := by
      have : (n : K[X]) = (k₀ : K[X]) + (w : K[X]) := by
        rw [← Nat.cast_add, hkw]
      linear_combination this
    have hN2 : N0 * N0 * ((n : K[X]) * A * dC S - ((n : K[X]) - (k₀ : K[X])) * dC A * S -
        T * ((n : K[X]) * A * derivative Q - ((n : K[X]) - (k₀ : K[X])) * derivative A * Q)) =
        0 := by
      linear_combination
        T * hcoeff0 - (n : K[X]) * A * N0 * hdC_S +
        ((n : K[X]) * A * dC N0 + ((n : K[X]) - (k₀ : K[X])) * dC A * N0) * hS_eq +
        (n : K[X]) * A * N0 * T * hdX_Q -
        T * ((n : K[X]) * A * derivative N0 +
          ((n : K[X]) - (k₀ : K[X])) * derivative A * N0) * hQ_eq
    rw [hnw_cast] at hN2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hN2).resolve_left (mul_ne_zero hN0_ne hN0_ne))
  -- Point evaluation `S.eval (c l)`
  refine ⟨S, Q, hS_deg, hQ_deg, hL_eq, fun l ↦ ?_⟩
  set Rl : K[X] := C κ * ∏ i ∈ Finset.univ.erase l, (X + C (c l - c i)) ^ (E_exp i)
  have hN0_shift : N0.comp (X + C (c l)) = X ^ (E_exp l) * Rl := by
    rw [hN0_eq, mul_comp, C_comp]
    have hEsh : E.comp (X + C (c l)) =
        X ^ (E_exp l) * ∏ i ∈ Finset.univ.erase l, (X + C (c l - c i)) ^ (E_exp i) := by
      dsimp only [E]
      rw [prod_comp_aux, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      congr 1
      · rw [pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [pow_comp, sub_comp, X_comp, C_comp, C_sub]; ring
    rw [hEsh]; dsimp only [Rl]; ring
  have hRl0 : Rl.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    dsimp only [Rl]
    rw [eval_mul, eval_C, eval_prod]
    exact mul_ne_zero hκ0 (Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
      rw [eval_pow, eval_add, eval_X, eval_C, zero_add]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun heq ↦ (Finset.mem_erase.mp hi).1 (hc heq.symm)))
  have hexact := (hloc l).2.2
  rw [hS_eq, mul_comp, hN0_shift] at hexact
  have hexact' : X ^ (E_exp l) * X ∣
      X ^ (E_exp l) * (Rl * S.comp (X + C (c l)) * (V₀ l) ^ k₀ -
        C (A.eval (c l) * Rl.coeff 0 *
          (∏ i ∈ Finset.univ.erase l, (c l - c i)) *
          ∑ s : Fin n, (m l s : K) * ζ ^ ((s : ℕ) * w))) := by
    rw [← pow_succ]
    convert hexact using 1
    ring
  have hXdvd := (mul_dvd_mul_iff_left (pow_ne_zero (E_exp l) (X_ne_zero (R := K)))).mp hexact'
  have hc0_0 := X_dvd_iff.mp hXdvd
  rw [coeff_sub] at hc0_0
  have hc0_eq := sub_eq_zero.mp hc0_0
  rw [coeff_C_zero, coeff_zero_eq_eval_zero] at hc0_eq
  simp only [eval_mul, eval_pow, eval_comp, eval_add, eval_X, eval_C, zero_add] at hc0_eq
  have hAe : A.eval (c l) = (b l) ^ k₀ * (b l) ^ w := by
    rw [← (hb l).2, ← hkw, pow_add]
  rw [← coeff_zero_eq_eval_zero Rl, ← coeff_zero_eq_eval_zero (V₀ l), (hV₀ l).1, hAe] at hc0_eq
  have hfac_ne : Rl.coeff 0 * (b l) ^ k₀ ≠ 0 :=
    mul_ne_zero hRl0 (pow_ne_zero _ (hb l).1)
  refine mul_left_cancel₀ hfac_ne ?_
  linear_combination hc0_eq

end Deriv

/-! ### Prolongation calculus `SupDer`, soundness, and executable code checker `supDChk` -/

section Cert

section Def

variable {C : Type*} [Field C] [CharZero C] [Differential C]

/-- Derivable linear rows `a` on the coefficients of `S` for the Picard–Fuchs system `(L_{n,w})`. -/
inductive SupDer (n w : ℕ) (P T : C[X]) (g ncol : ℕ) : (ℕ → C) → Prop
  | zero : SupDer n w P T g ncol fun _ ↦ 0
  | add (a b : ℕ → C) :
      SupDer n w P T g ncol a → SupDer n w P T g ncol b → SupDer n w P T g ncol fun k ↦ a k + b k
  | smul (f : C) (a : ℕ → C) :
      SupDer n w P T g ncol a → SupDer n w P T g ncol fun k ↦ f * a k
  | diff (a : ℕ → C) (wt : List C) :
      SupDer n w P T g ncol a →
      (∀ k < ncol, phiW wt ((n : C[X]) * P * X ^ k) = a k) →
      (∀ k < g + 1,
        phiW wt (T * ((n : C[X]) * P * derivative (X ^ k) - (w : C[X]) * X ^ k * derivative P)) =
          0) →
      SupDer n w P T g ncol fun k ↦ (a k)′ + phiW wt ((w : C[X]) * X ^ k * dC P)
  | congr (a b : ℕ → C) :
      SupDer n w P T g ncol a → (∀ k < ncol, a k = b k) → SupDer n w P T g ncol b

/-- First-order Picard–Fuchs Manin certificate on the `(n, w)`-eigenspace reading abscissa `c`. -/
def SupCertD (n w : ℕ) (P : C[X]) (g : ℕ) (ts : List C) (c : C) : Prop :=
  (∀ t ∈ ts, t′ = 0) ∧ ∃ (a : ℕ → C) (ν : C), ν ≠ 0 ∧
    SupDer n w P (ts.map fun t ↦ X - Polynomial.C t).prod g (g + ts.length) a ∧
    ∀ k < g + ts.length, a k = ν * c ^ k

end Def

section Sound

variable {C K : Type*} [Field C] [CharZero C] [Differential C]
variable [Field K] [CharZero K] [Differential K] [Algebra C K]

/-- **Soundness of `SupDer` rows**: every derivable row annihilates every solution `(S, Q)` of
`(L_{n,w})`. -/
theorem SupDer.sound (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    {n w : ℕ} {P T : C[X]} {g ncol : ℕ} {a : ℕ → C}
    (h : SupDer n w P T g ncol a) (S Q : K[X]) (hSd : S.natDegree < ncol) (hQd : Q.natDegree ≤ g)
    (hL : (n : K[X]) * P.map (algebraMap C K) * dC S -
        (w : K[X]) * dC (P.map (algebraMap C K)) * S =
      T.map (algebraMap C K) * ((n : K[X]) * P.map (algebraMap C K) * derivative Q -
        (w : K[X]) * derivative (P.map (algebraMap C K)) * Q)) :
    ∑ k ∈ Finset.range ncol, algebraMap C K (a k) * S.coeff k = 0 := by
  set φ₀ := algebraMap C K
  induction h with
  | zero => simp
  | add a b _ _ iha ihb =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, iha, ihb, add_zero]
  | smul f a _ ih =>
    simp only [map_mul, mul_assoc]
    rw [← Finset.mul_sum, ih, mul_zero]
  | congr a b _ hab ih =>
    rw [← ih]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hab k (Finset.mem_range.mp hk)]
  | diff a wt _ h0 hQ ih =>
    set φ := phiW (wt.map φ₀)
    set A := P.map φ₀
    have h0' : ∀ k < ncol, φ ((n : K[X]) * A * X ^ k) = φ₀ (a k) := fun k hk ↦ by
      have e : (n : K[X]) * A * X ^ k = ((n : C[X]) * P * X ^ k).map φ₀ := by
        simp only [A, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_natCast]
      rw [e, phiW_map, h0 k hk]
    have hQ' : ∀ k < g + 1,
        φ (T.map φ₀ * ((n : K[X]) * A * derivative (X ^ k) - (w : K[X]) * derivative A * X ^ k)) =
          0 := fun k hk ↦ by
      have e : T.map φ₀ *
          ((n : K[X]) * A * derivative (X ^ k) - (w : K[X]) * derivative A * X ^ k) =
          (T * ((n : C[X]) * P * derivative (X ^ k) -
            (w : C[X]) * X ^ k * derivative P)).map φ₀ := by
        have hdxk : (derivative (X ^ k : C[X])).map φ₀ = derivative (X ^ k : K[X]) := by
          rw [← derivative_map, Polynomial.map_pow, Polynomial.map_X]
        simp only [A, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_natCast, hdxk, ← derivative_map]
        ring
      rw [e, phiW_map, hQ k hk, map_zero]
    have hS' : ∀ k, φ ((w : K[X]) * dC A * X ^ k) = φ₀ (phiW wt ((w : C[X]) * X ^ k * dC P)) :=
      fun k ↦ by
        have e : (w : K[X]) * dC A * X ^ k = ((w : C[X]) * X ^ k * dC P).map φ₀ := by
          have hdA : dC A = (dC P).map φ₀ := dC_map hK P
          rw [hdA]
          simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_natCast]
          ring
        rw [e, phiW_map]
    have e1 : φ ((n : K[X]) * A * dC S) =
        ∑ k ∈ Finset.range ncol, (S.coeff k)′ * φ₀ (a k) := by
      have := lin_sum (φ ∘ₗ LinearMap.mulLeft K ((n : K[X]) * A)) (dC S) ncol
        (lt_of_le_of_lt (natDegree_dC_le S) hSd)
      change φ ((n : K[X]) * A * dC S) = _ at this
      rw [this]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      change (dC S).coeff k * φ ((n : K[X]) * A * X ^ k) = _
      rw [h0' k (Finset.mem_range.mp hk), coeff_dC]
    have e2 : φ ((w : K[X]) * dC A * S) =
        ∑ k ∈ Finset.range ncol, S.coeff k * φ₀ (phiW wt ((w : C[X]) * X ^ k * dC P)) := by
      have := lin_sum (φ ∘ₗ LinearMap.mulLeft K ((w : K[X]) * dC A)) S ncol hSd
      change φ ((w : K[X]) * dC A * S) = _ at this
      rw [this]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change S.coeff k * φ ((w : K[X]) * dC A * X ^ k) = _
      rw [hS' k]
    have e3 : φ (T.map φ₀ * ((n : K[X]) * A * derivative Q - (w : K[X]) * derivative A * Q)) =
        0 := by
      have := lin_sum (φ ∘ₗ LinearMap.mulLeft K (T.map φ₀) ∘ₗ
        (LinearMap.mulLeft K ((n : K[X]) * A) ∘ₗ derivative -
          LinearMap.mulLeft K ((w : K[X]) * derivative A))) Q (g + 1) (by omega)
      change φ (T.map φ₀ * ((n : K[X]) * A * derivative Q - (w : K[X]) * derivative A * Q)) = _
        at this
      rw [this]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      change Q.coeff k * φ (T.map φ₀ *
        ((n : K[X]) * A * derivative (X ^ k) - (w : K[X]) * derivative A * X ^ k)) = 0
      rw [hQ' k (Finset.mem_range.mp hk), mul_zero]
    have hφL := congrArg φ hL
    rw [map_sub, e1, e2, e3] at hφL
    have hd := congrArg (fun z : K ↦ z′) ih
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_zero, hK] at hd
    rw [Finset.sum_add_distrib] at hd
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    have e4 : ∑ k ∈ Finset.range ncol, φ₀ (a k) * (S.coeff k)′ =
        ∑ k ∈ Finset.range ncol, (S.coeff k)′ * φ₀ (a k) :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have e5 : ∑ k ∈ Finset.range ncol, S.coeff k * φ₀ (a k)′ =
        ∑ k ∈ Finset.range ncol, φ₀ (a k)′ * S.coeff k :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have e6 : ∑ k ∈ Finset.range ncol, S.coeff k * φ₀ (phiW wt ((w : C[X]) * X ^ k * dC P)) =
        ∑ k ∈ Finset.range ncol, φ₀ (phiW wt ((w : C[X]) * X ^ k * dC P)) * S.coeff k :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    linear_combination hd - e4 - e5 - hφL - e6

/-- **A passed `SupCertD` certificate forces the `ζ^w`-weighted multiplicity sum above `c l₀` to
vanish** for every `PrincipalMulN` witness. -/
theorem sup_principal_none (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    {n d w : ℕ} (hn : 1 < n) (hw1 : 1 ≤ w) (hwn : w < n)
    (P : C[X]) (hPd : P.natDegree = d) (hd0 : 0 < d) (hcop : Nat.Coprime n d)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    {r : ℕ} (c : Fin r → C) (b : Fin r → K) (hc : Function.Injective c)
    (hb : ∀ l, b l ≠ 0 ∧ (b l) ^ n = (P.map (algebraMap C K)).eval (algebraMap C K (c l)))
    (m : Fin r → Fin n → ℕ)
    (W : K[X][X]) (hW0 : W ≠ 0)
    (hWs : ∀ j a, (W.coeff j).coeff a ≠ 0 → j < n ∧ n * a + d * j ≤ ∑ l, ∑ s, m l s)
    (hWv : ∀ (l : Fin r) (s : Fin n),
      Sup.VanishAtN (P.map (algebraMap C K)) n W (algebraMap C K (c l))
        (ζ ^ (s : ℕ) * b l) (m l s))
    (l₀ : Fin r)
    (hcert : SupCertD n w P ((w * d) / n) (List.ofFn c) (c l₀)) :
    ∑ s : Fin n, (m l₀ s : K) * ζ ^ ((s : ℕ) * w) = 0 := by
  set φ₀ := algebraMap C K
  obtain ⟨hc', a, ν, hν, hder, ha⟩ := hcert
  rw [List.length_ofFn] at hder ha
  have hr : 0 < r := l₀.pos
  have hPK_deg : (P.map φ₀).natDegree = d := by rw [natDegree_map]; exact hPd
  have hcK_inj : Function.Injective (fun l ↦ φ₀ (c l)) := fun i j hij ↦ hc (φ₀.injective hij)
  have hcK' : ∀ l, (φ₀ (c l))′ = 0 := fun l ↦ by
    rw [hK, hc' (c l) (List.mem_ofFn.mpr ⟨l, rfl⟩), map_zero]
  obtain ⟨S, Q, hSd, hQd, hL, hv⟩ := sup_multi hn hw1 hwn (P.map φ₀) hPK_deg hd0 hcop hζ hr
    (fun l ↦ φ₀ (c l)) b hcK_inj hcK' hb m W hW0 hWs hWv
  have hT : ((List.ofFn c).map fun t ↦ X - Polynomial.C t).prod.map φ₀ =
      ∏ l, (X - Polynomial.C (φ₀ (c l))) := by
    rw [List.map_ofFn, List.prod_ofFn, Polynomial.map_prod]; simp
  have hsum := hder.sound hK S Q hSd hQd (by rw [hT]; exact hL)
  have hev : φ₀ ν * S.eval (φ₀ (c l₀)) = 0 := by
    rw [eval_eq_sum_range' hSd, Finset.mul_sum, ← hsum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ha k (Finset.mem_range.mp hk), map_mul, map_pow]
    ring
  rw [hv l₀] at hev
  have hprod : ∏ i ∈ Finset.univ.erase l₀, (φ₀ (c l₀) - φ₀ (c i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr fun h ↦
      (Finset.mem_erase.mp hi).1 (hcK_inj h).symm
  have hfac : φ₀ ν * (∏ i ∈ Finset.univ.erase l₀, (φ₀ (c l₀) - φ₀ (c i))) * (b l₀) ^ w ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero φ₀).mpr hν) hprod) (pow_ne_zero _ (hb l₀).1)
  exact (mul_eq_zero.mp (by linear_combination hev :
    (φ₀ ν * (∏ i ∈ Finset.univ.erase l₀, (φ₀ (c l₀) - φ₀ (c i))) * (b l₀) ^ w) *
      (∑ s : Fin n, (m l₀ s : K) * ζ ^ ((s : ℕ) * w)) = 0)).resolve_left hfac

end Sound

/-! ### Executable code-field checker `supDChk` and fast search `supDSearch` -/

section CodeCheck

variable {α : Type*} (O : COps α)

/-- `n A Xᵏ` on codes. -/
def supEq0 (n : ℕ) (A : GPoly α) (k : ℕ) : GPoly α :=
  GPoly.mul O (GPoly.smul O (O.natCast n) A) (xpow O k)

/-- `T (n A (Xᵏ)′ − w Xᵏ A′)` on codes. -/
def supEqQT (n w : ℕ) (A T : GPoly α) (k : ℕ) : GPoly α :=
  GPoly.mul O T
    (GPoly.sub O (GPoly.mul O (GPoly.smul O (O.natCast n) A) (GPoly.derivX O (xpow O k)))
      (GPoly.mul O (GPoly.smul O (O.natCast w) (xpow O k)) (GPoly.derivX O A)))

/-- `w Xᵏ δA` on codes. -/
def supEqS (w : ℕ) (A : GPoly α) (k : ℕ) : GPoly α :=
  GPoly.mul O (GPoly.smul O (O.natCast w) (xpow O k)) (GPoly.mapD O A)

/-- One `diff` step on codes for the `(n, w)`-eigenspace. -/
def supStepD (n w : ℕ) (A T : GPoly α) (g ncol : ℕ) (rows : List (List α)) (s : StepD α) :
    Option (List α) :=
  if (List.range ncol).all (fun k ↦
      O.isZero (O.add (phiC O s.2.1 (supEq0 O n A k)) (O.neg (comb O s.1 rows k)))) &&
    (List.range (g + 1)).all (fun k ↦ O.isZero (phiC O s.2.1 (supEqQT O n w A T k))) &&
    (List.range ncol).all (fun k ↦ O.isZero (O.add
      (O.add (O.deriv (comb O s.1 rows k)) (phiC O s.2.1 (supEqS O w A k)))
      (O.neg (s.2.2.getD k O.zero)))) then
    some s.2.2
  else none

/-- Execute a list of prolongation steps on codes. -/
def supRunD (n w : ℕ) (A T : GPoly α) (g ncol : ℕ) :
    List (StepD α) → List (List α) → Option (List (List α))
  | [], rows => some rows
  | s :: ss, rows =>
    match supStepD O n w A T g ncol rows s with
    | none => none
    | some r => supRunD n w A T g ncol ss (rows ++ [r])

/-- **Verified Boolean checker for `SupCertD n w`** on codes. -/
def supDChk (n w : ℕ) (A : GPoly α) (g : ℕ) (ts : List α) (c : α)
    (steps : List (StepD α)) (mu : List α) : Bool :=
  ts.all (fun t ↦ O.isZero (O.deriv t)) &&
  match supRunD O n w A (prodT O ts) g (g + ts.length) steps [] with
  | none => false
  | some rows =>
    !O.isZero (comb O mu rows 0) &&
    (List.range (g + ts.length)).all fun k ↦
      O.isZero (O.add (comb O mu rows k) (O.neg (O.mul (comb O mu rows 0) (powC O c k))))

section Search

variable (nrm : α → α) (sz : α → ℕ) (cap : ℕ)

/-- Null-basis preparation of weights killing the `Q`-operator on `(n, w)`. -/
def supPrepD (n w : ℕ) (A T : GPoly α) (g ncol wl : ℕ) : Option (List (List α) × List (List α)) :=
  let pad := fun (p : List α) ↦ (List.range wl).map fun i ↦ nrm (p.getD i O.zero)
  (nullBasisB O nrm sz cap wl ((List.range (g + 1)).map fun k ↦ pad (supEqQT O n w A T k))).map
    fun nq ↦ (nq, nq.map fun b ↦ (List.range ncol).map fun k ↦ nrm (phiC O b (supEq0 O n A k)))

/-- One prolongation round on `(n, w)`. -/
def supRoundD (w : ℕ) (A : GPoly α) (ncol wl : ℕ) (pq : List (List α) × List (List α))
    (st : List (StepD α) × List (List α)) : Option (List (StepD α) × List (List α)) :=
  let rows := st.2
  let d := pq.1.length
  let ρ := rows.length
  let eqs := (List.range ncol).map fun k ↦
    rows.map (fun r ↦ O.neg (r.getD k O.zero)) ++ pq.2.map (fun t ↦ t.getD k O.zero)
  (nullBasisB O nrm sz cap (ρ + d) eqs).bind fun nb ↦
    nb.foldlM (fun acc v ↦
      if !rows.isEmpty && (v.take ρ).all O.isZero then some acc else
      if ncol ≤ acc.2.length then some acc else
      let wt := (List.range wl).map fun i ↦ nrm (comb O (v.drop ρ) pq.1 i)
      let r := (List.range ncol).map fun k ↦
        nrm (O.add (O.deriv (comb O (v.take ρ) rows k)) (phiC O wt (supEqS O w A k)))
      if bigRow sz cap wt || bigRow sz cap r then none else
      (rankD O nrm sz cap ncol (acc.2 ++ [r])).map fun k1 ↦
        if acc.2.length < k1 then (acc.1 ++ [(v.take ρ, wt, r)], acc.2 ++ [r]) else acc) st

/-- Bounded prolongation loop on `(n, w)`. -/
def supLoopD (w : ℕ) (A : GPoly α) (ncol wl : ℕ) (pq : List (List α) × List (List α)) (c : α) :
    ℕ → List (StepD α) × List (List α) → Option (List (StepD α) × List α)
  | 0, _ => none
  | k + 1, st =>
    match supRoundD O nrm sz cap w A ncol wl pq st with
    | none => none
    | some st' =>
      match finalD O nrm sz cap ncol c st'.2 with
      | some mu => some (st'.1, mu)
      | none => if st'.2.length = st.2.length then none else supLoopD w A ncol wl pq c k st'

/-- **Untrusted prolongation search for `SupCertD n w`** (verified by `supDChk`). -/
def supDSearch (n w : ℕ) (A : GPoly α) (g : ℕ) (ts : List α) (c : α) (rounds maxw : ℕ) :
    Option (List (StepD α) × List α) :=
  let wl := g + A.length + ts.length + 2
  if maxw < wl then none else
  (supPrepD O nrm sz cap n w A (prodT O ts) g (g + ts.length) wl).bind fun pq ↦
    supLoopD O nrm sz cap w A (g + ts.length) wl pq c rounds ([], [])

end Search

variable {O}
variable {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)

lemma supDer_comb {n w : ℕ} {P T : K[X]} {g ncol : ℕ} (lam : List α) (rows : List (List α))
    (h : ∀ r ∈ rows, SupDer n w P T g ncol fun k ↦ M.sem (r.getD k O.zero)) :
    SupDer n w P T g ncol fun k ↦ M.sem (comb O lam rows k) := by
  induction lam generalizing rows with
  | nil =>
    simp only [comb, M.sem_zero]
    exact SupDer.zero
  | cons l lam ih =>
    cases rows with
    | nil =>
      simp only [comb, M.sem_zero]
      exact SupDer.zero
    | cons r rows =>
      simp only [comb, M.sem_add, M.sem_mul]
      exact SupDer.add _ _ (SupDer.smul _ _ (h r List.mem_cons_self))
        (ih rows fun r' hr' ↦ h r' (List.mem_cons_of_mem _ hr'))

lemma supDer_stepD (n w : ℕ) (A T : GPoly α) (g ncol : ℕ) (rows : List (List α))
    (s : StepD α) (r : List α)
    (h : ∀ r ∈ rows, SupDer n w (GPoly.toPoly M A) (GPoly.toPoly M T) g ncol
      fun k ↦ M.sem (r.getD k O.zero))
    (hs : supStepD O n w A T g ncol rows s = some r) :
    SupDer n w (GPoly.toPoly M A) (GPoly.toPoly M T) g ncol fun k ↦ M.sem (r.getD k O.zero) := by
  unfold supStepD at hs
  split_ifs at hs with hc
  simp only [Option.some.injEq] at hs
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨h0, hQ⟩, hr⟩ := hc
  have hd := SupDer.diff (fun k ↦ M.sem (comb O s.1 rows k)) (s.2.1.map M.sem)
    (supDer_comb M s.1 rows h)
    (fun k hk ↦ by
      have := (M.isZero_iff _).mp (h0 k hk)
      rw [M.sem_add, M.sem_neg, sem_phiC, supEq0, GPoly.toPoly_mul, GPoly.toPoly_smul,
        toPoly_xpow, M.sem_natCast, C_eq_natCast] at this
      linear_combination this)
    (fun k hk ↦ by
      have := (M.isZero_iff _).mp (hQ k hk)
      rw [sem_phiC, supEqQT] at this
      simp only [GPoly.toPoly_mul, GPoly.toPoly_sub, GPoly.toPoly_smul, GPoly.toPoly_derivX,
        toPoly_xpow, M.sem_natCast, C_eq_natCast] at this
      exact this)
  refine SupDer.congr _ _ hd fun k hk ↦ ?_
  have := (M.isZero_iff _).mp (hr k hk)
  rw [M.sem_add, M.sem_add, M.sem_neg, M.sem_deriv, sem_phiC, supEqS, GPoly.toPoly_mul,
    GPoly.toPoly_smul, toPoly_xpow, GPoly.toPoly_mapD, M.sem_natCast, C_eq_natCast,
    ← dC_eq_mapCoeffs, hs] at this
  linear_combination this

lemma supDer_runD (n w : ℕ) (A T : GPoly α) (g ncol : ℕ) (steps : List (StepD α))
    (rows rows' : List (List α))
    (h : ∀ r ∈ rows, SupDer n w (GPoly.toPoly M A) (GPoly.toPoly M T) g ncol
      fun k ↦ M.sem (r.getD k O.zero))
    (hs : supRunD O n w A T g ncol steps rows = some rows') :
    ∀ r ∈ rows', SupDer n w (GPoly.toPoly M A) (GPoly.toPoly M T) g ncol
      fun k ↦ M.sem (r.getD k O.zero) := by
  induction steps generalizing rows with
  | nil =>
    simp only [supRunD, Option.some.injEq] at hs
    rw [← hs]; exact h
  | cons s ss ih =>
    simp only [supRunD] at hs
    split at hs
    · cases hs
    · rename_i r hr
      refine ih (rows ++ [r]) (fun r' hr' ↦ ?_) hs
      rcases List.mem_append.mp hr' with h1 | h1
      · exact h r' h1
      · rw [List.mem_singleton.mp h1]
        exact supDer_stepD M n w A T g ncol rows s r h hr

/-- **Soundness of the executable code-field verifier `supDChk`.** -/
theorem supDChk_sound (n w : ℕ) (A : GPoly α) (g : ℕ) (ts : List α) (c : α)
    (steps : List (StepD α)) (mu : List α)
    (h : supDChk O n w A g ts c steps mu = true) :
    SupCertD n w (GPoly.toPoly M A) g (ts.map M.sem) (M.sem c) := by
  unfold supDChk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hts, h⟩ := h
  split at h
  · cases h
  rename_i rows hrun
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at h hts
  obtain ⟨hν, hfin⟩ := h
  have hν' : M.sem (comb O mu rows 0) ≠ 0 := fun h0' ↦ by
    rw [(M.isZero_iff _).mpr h0'] at hν
    exact Bool.noConfusion hν
  have hrows := supDer_runD M n w A (prodT O ts) g (g + ts.length) steps [] rows
    (fun r hr ↦ absurd hr List.not_mem_nil) hrun
  refine ⟨fun t ht ↦ ?_, fun k ↦ M.sem (comb O mu rows k), M.sem (comb O mu rows 0), hν', ?_,
    fun k hk ↦ ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    rw [← M.sem_deriv]
    exact (M.isZero_iff _).mp (hts t' ht')
  · rw [List.length_map, ← toPoly_prodT]
    exact supDer_comb M mu rows hrows
  · rw [List.length_map] at hk
    have := (M.isZero_iff _).mp (hfin k hk)
    rw [M.sem_add, M.sem_neg, M.sem_mul, sem_powC] at this
    linear_combination this

end CodeCheck

end Cert

end SupManin

/-! ### Mixed-tower superelliptic independence certificate & unconditional soundness -/

namespace Curves.MT

open Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX PellManin SupManin

section CertTower

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)

/-- Fast untrusted search for `SupCertD n w` over level `m` codes (using `PellManin.Fast.ops` over
`ℚ(x)` at level `0`, verified by `supDChk`). -/
def supDFind (n w : ℕ) : (m : ℕ) → GPoly (LC m) → ℕ → List (LC m) → LC m →
    Option (List (StepD (LC m)) × List (LC m))
  | 0, A, g, ts, c =>
    match A.mapM (toFR Fc), ts.mapM (toFR Fc), toFR Fc c with
    | some AF, some tsF, some cF =>
      (supDSearch Fast.ops id Fast.szFR 400 n w AF g tsF cF 16 64).map fun p ↦
        (p.1.map fun s ↦ (s.1.map ofFR, s.2.1.map ofFR, s.2.2.map ofFR), p.2.map ofFR)
    | _, _, _ => supDSearch (MO Fc ks 0) (normC Fc 0) (szLC 0) 300 n w A g ts c 14 50
  | m + 1, A, g, ts, c =>
    supDSearch (MO Fc ks (m + 1)) (normC Fc (m + 1)) (szLC (m + 1)) 300 n w A g ts c 14 50

/-- Verified check that `SupCertD n w` holds at pole `q₁` (`0 ≤ q₁ < cs.length`). -/
def kySupD1 (m n w : ℕ) (A : GPoly (LC m)) (cs : List (LC m)) (q1 : ℕ) : Bool :=
  let g := (w * degG (MO Fc ks m) A) / n
  match supDFind Fc ks n w m A g (kxPellTs Fc ks m cs) (kqC Fc ks m cs q1) with
  | none => false
  | some p => supDChk (MO Fc ks m) n w A g (kxPellTs Fc ks m cs) (kqC Fc ks m cs q1) p.1 p.2

/-- Cyclotomic character sum `∑_{s < n} kyMult(f, q*n + s) · ζ^{s w}` in `NFM Fc m M`. -/
def kyCharSum (m n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    (zN : CPoly ℚ) (gs : List (CPoly ℚ)) (r f q w : ℕ) : NFM Fc m M :=
  if hq : q < r then
    if hn : 0 < n then
      ∑ s : Fin n,
        (kyMult n j M zN gs r f ⟨q * n + (s : ℕ), by nlinarith [s.2]⟩ : NFM Fc m M) *
          ofQ Fc m M zN ^ ((s : ℕ) * w)
    else 0
  else 0

/-- Non-vanishing of the `w`-eigenspace character sum at pole `q` in `NFM Fc m M`. -/
def kyCharNZ (m n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    (zN : CPoly ℚ) (gs : List (CPoly ℚ)) (r f q w : ℕ) : Bool :=
  decide (kyCharSum Fc m n j M zN gs r f q w ≠ 0)

/-- **Higher-order superelliptic Picard–Fuchs independence certificate** for residue component `f`:
checks that for some eigenspace `1 ≤ w < n` and some pole `q < cs.length`, the `ζ^w`-weighted
multiplicity sum is non-zero in `Kₘ ⊗ N` and the Picard–Fuchs prolongation certificate `kySupD1`
passes. Note: independent of `z` and `g0` over `t = 0`. -/
def kySupIndepCert (m n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (zN : CPoly ℚ)
    (gs : List (CPoly ℚ)) (f : ℕ) : Bool :=
  decide (1 < n) && decide (0 < j) && decide (j < n) && decide (Nat.Coprime j n) &&
  kxOK Fc ks m A B kt l cs &&
  kyConst Fc ks m n j g A B kt l cs &&
  kyFieldOK Fc ks m n j g A B kt l cs M zN gs &&
  ((List.range (n - 1)).map (· + 1)).any fun w ↦
    (List.range cs.length).any fun q ↦
      kyCharNZ Fc m n j M zN gs cs.length f q w &&
      kySupD1 Fc ks m n w A cs q

end CertTower

/-- **Named `Prop` hypothesis for conditional Manin-kernel completeness (`MKTsup`, never an
axiom)**: whenever a residue divisor component `D_f` on a non-isotrivial (`dC A ≠ 0` / non-constant)
superelliptic curve `yⁿ = A(t)` has no Mordell–Weil relation with the fibre over `t = 0`, some
eigenspace `1 ≤ w < n` and active pole pass `kySupIndepCert`. -/
def MKTsup (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m) : Prop :=
  ∀ (m n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (zN : CPoly ℚ)
    (gs : List (CPoly ℚ)) (z : LC m) (g0 : CPoly ℚ) (f : ℕ),
    1 < n → 0 < j → j < n → Nat.Coprime j n →
    kxOK Fc ks m A B kt l cs = true →
    kyConst Fc ks m n j g A B kt l cs = true →
    kyFieldOK Fc ks m n j g A B kt l cs M zN gs = true →
    !(A.all fun c ↦ (MO Fc ks m).isZero ((MO Fc ks m).deriv c)) = true →
    (∀ N av, 1 ≤ N →
      ¬ PrincipalMulN (toPoly (kyFA Fc m M A)) n ((kyFA Fc m M A).length - 1)
        (kyRAl Fc ks m n M cs) (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0)
        (kyRMult m n j M cs zN gs f N av) 1) →
    kySupIndepCert Fc ks m n j M g A B kt l cs zN gs f = true

namespace MTower

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- Root of `M` in `AlgebraicClosure (T.F m)`. -/
private noncomputable def psiAlgClos (m : ℕ) (M : CPoly ℚ)
    (htrim : CPoly.trim M = M) (hlen : 1 < M.length) :
    { ρ : AlgebraicClosure (T.F m) // aeval ρ (toPoly M) = 0 } := by
  have hMne : M ≠ [] := fun h ↦ by rw [h] at hlen; simp at hlen
  have hMdeg : 0 < (toPoly M).natDegree := by
    have := CPoly.length_trim (p := M) (by rw [htrim]; exact hMne)
    rw [htrim] at this; omega
  have hne0 : (toPoly M).map (algebraMap ℚ (AlgebraicClosure (T.F m))) ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff (algebraMap ℚ _).injective]
    intro h0; rw [h0, natDegree_zero] at hMdeg; omega
  have hdegK : 0 < ((toPoly M).map (algebraMap ℚ (AlgebraicClosure (T.F m)))).degree := by
    rw [Polynomial.degree_eq_natDegree hne0, natDegree_map]
    exact_mod_cast hMdeg
  exact ⟨Classical.choose (IsAlgClosed.exists_root _ hdegK.ne'),
    by
      have := Classical.choose_spec (IsAlgClosed.exists_root _ hdegK.ne')
      rwa [Polynomial.IsRoot, eval_map, ← aeval_def] at this⟩

private noncomputable def homNFM_AlgClos (m : ℕ) (hTm : T.Tr m) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    (ρ : AlgebraicClosure (T.F m)) (hρ : aeval ρ (toPoly M) = 0) :
    NFM Fc m M →+* AlgebraicClosure (T.F m) :=
  (AdjoinRoot.lift ((algebraMap (T.F m) (AlgebraicClosure (T.F m))).comp (T.psiF m hTm)) ρ (by
    rw [toPoly_liftQ, eval₂_map]
    have hcomp : ((algebraMap (T.F m) (AlgebraicClosure (T.F m))).comp (T.psiF m hTm)).comp
        (algebraMap ℚ (KF Fc m)) = algebraMap ℚ (AlgebraicClosure (T.F m)) :=
      RingHom.ext_rat _ _
    rw [hcomp, ← aeval_def, hρ])).comp (NFK.toARHom _)

private lemma homNFM_AlgClos_mk (m : ℕ) (hTm : T.Tr m) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    (ρ : AlgebraicClosure (T.F m)) (hρ : aeval ρ (toPoly M) = 0) (l : CPoly (KF Fc m)) :
    T.homNFM_AlgClos m hTm M ρ hρ (NFK.mk _ l) =
      (toPoly l).eval₂ ((algebraMap (T.F m) (AlgebraicClosure (T.F m))).comp (T.psiF m hTm)) ρ := by
  simp only [homNFM_AlgClos, RingHom.comp_apply]
  change AdjoinRoot.lift _ _ _ (NFK.toAR _ (NFK.mk _ l)) = _
  rw [NFK.toAR_mk, AdjoinRoot.lift_mk]

private lemma homNFM_AlgClos_embM (m : ℕ) (hTm : T.Tr m) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    (ρ : AlgebraicClosure (T.F m)) (hρ : aeval ρ (toPoly M) = 0) (a : KF Fc m) :
    T.homNFM_AlgClos m hTm M ρ hρ (embM Fc m M a) =
      algebraMap (T.F m) (AlgebraicClosure (T.F m)) (T.psiF m hTm a) := by
  rw [embM, T.homNFM_AlgClos_mk]; simp

private lemma homNFM_AlgClos_ofQ (m : ℕ) (hTm : T.Tr m) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    (ρ : AlgebraicClosure (T.F m)) (hρ : aeval ρ (toPoly M) = 0) (l : CPoly ℚ) :
    T.homNFM_AlgClos m hTm M ρ hρ (ofQ Fc m M l) = aeval ρ (toPoly l) := by
  rw [ofQ, T.homNFM_AlgClos_mk]
  have hmap : ∀ l : List ℚ, toPoly (List.map (fun q : ℚ ↦ (Rat.cast q : KF Fc m)) l) =
      (toPoly l).map (algebraMap ℚ _) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, toPoly_cons, toPoly_cons, ih, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, eq_ratCast]
  rw [hmap, eval₂_map,
    show ((algebraMap (T.F m) (AlgebraicClosure (T.F m))).comp (T.psiF m hTm)).comp
      (algebraMap ℚ (KF Fc m)) = algebraMap ℚ (AlgebraicClosure (T.F m)) from RingHom.ext_rat _ _,
    ← aeval_def]

private lemma mul_add_lt_mul {q len n s : ℕ} (hq : q < len) (hs : s < n) :
    q * n + s < len * n := by
  have h1 : (q + 1) * n ≤ len * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hq)
  rw [Nat.succ_mul] at h1
  omega

set_option maxHeartbeats 8000000 in
-- tower specialization + PrincipalMulN lift + Picard-Fuchs certificate soundness
open Classical in
/-- **Unconditional soundness of `kySupIndepCert` for `PrincipalMulN`**: if `kySupIndepCert`
passes on component `f0`, then `D_{f0}` has no Mordell–Weil relation with the fibre over `t = 0`. -/
theorem kySupIndepCert_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m}
    (hk : ks m = .exp g) (n j : ℕ) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (z : LC m) (hz : krZ Fc ks lv m n A = some z) (g0 : CPoly ℚ)
    (hg0 : powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z])
    (f0 : ℕ)
    (hcert : kySupIndepCert Fc ks m n j M g A B kt l cs zN gs f0 = true) :
    ∀ N av, 1 ≤ N →
      ¬ PrincipalMulN (toPoly (kyFA Fc m M A)) n ((kyFA Fc m M A).length - 1)
        (kyRAl Fc ks m n M cs) (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0)
        (kyRMult m n j M cs zN gs f0 N av) 1 := by
  intro N av hN hpm
  unfold kySupIndepCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_map,
    List.mem_range] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨hn1, hj0⟩, hjn⟩, hjc⟩, hok⟩, hcst⟩, hF⟩, w, ⟨w0, hw0, rfl⟩, q1, hq1, hchar,
    hsup⟩ := hcert
  set w := w0 + 1
  have hn0 : 0 < n := by omega
  have hw1 : 1 ≤ w := by omega
  have hwn : w < n := by omega
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hMhyp : T.MixHyp (m + 1) := MS.hyp
  have hok0 := T.kxOK_spec m hTm A B kt l cs hok
  have ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false := by
    cases h : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero)
    · rfl
    · exact absurd (((T.MP m hTm).isZero_iff _).mp h) hok0.1
  obtain ⟨-, -, hκ0⟩ := T.kr_z_facts hmon hdeg m n hn0 hn hc A ha0 z hz
  obtain ⟨hZ0, hzκ⟩ := T.kr_zsem hmon hdeg m n hn0 hn hc hTm A ha0 z hz
  have hD0 : ∀ q < cs.length, (T.MP m hTm).sem (kxD Fc ks m g cs q) ≠ 0 := fun q hq ↦
    T.kxD_ne m hMhyp hk cs q (hok0.2 q hq).1
  obtain ⟨hvR, -⟩ := T.ky_rel_ptsM m hTm M n j hn0 hjc g A B kt l cs zN gs z g0
    (kyKap Fc ks m n A z) hκ0 hok hcst hF hD0 hZ0 hzκ hg0
  obtain ⟨htrim, hlen, hzNn, hzNprim, -, -⟩ := kyFieldOK_spec hF
  -- Differential algebraic closure `K = AlgebraicClosure (T.F m)`
  set K := AlgebraicClosure (T.F m)
  have hK : ∀ a : T.F m, (algebraMap (T.F m) K a)′ = algebraMap (T.F m) K a′ :=
    fun a ↦ deriv_algebraMap a
  obtain ⟨ρ, hρ⟩ := T.psiAlgClos m M htrim hlen
  set ψ := T.homNFM_AlgClos m hTm M ρ hρ
  set P : (T.F m)[X] := GPoly.toPoly (T.MP m hTm) A
  have hPd : P.natDegree = degG (MO Fc ks m) A :=
    (degG_eq (T.MP m hTm) A).symm
  have hPsq : Squarefree P := GPoly.squarefreeCheck_sound (T.MP m hTm) hsqc
  have hpf : (toPoly (kyFA Fc m M A)).map ψ = P.map (algebraMap (T.F m) K) := by
    rw [kyFA, toPoly_trim, ← toPoly_map', List.map_map, List.map_map]
    dsimp only [P]
    rw [gtoPoly_eq, ← toPoly_map', List.map_map]
    congr 1
    refine List.map_congr_left fun c _ ↦ ?_
    simp only [Function.comp_apply, ψ, T.homNFM_AlgClos_embM m hTm M ρ hρ, T.psiF_trC m hTm]
    rfl
  have hPK_ne : P.map (algebraMap (T.F m) K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap (T.F m) K).injective).mpr hPsq.ne_zero
  have hd_eq : (kyFA Fc m M A).length - 1 = degG (MO Fc ks m) A := by
    have h1 : ((toPoly (kyFA Fc m M A)).map ψ).natDegree = degG (MO Fc ks m) A := by
      rw [hpf, natDegree_map]; exact hPd
    rw [natDegree_map] at h1
    have hne : kyFA Fc m M A ≠ [] := fun h0 ↦ by
      rw [h0] at hpf; simp [CPoly.toPoly] at hpf; exact hPK_ne hpf.symm
    have htr : CPoly.trim (kyFA Fc m M A) = kyFA Fc m M A := CPoly.trim_trim _
    have hL := CPoly.length_trim (p := kyFA Fc m M A) (by rw [htr]; exact hne)
    rw [htr, h1] at hL; omega
  -- Primitive root of unity `ζ = ψ (ofQ Fc m M zN)`
  set ζ : K := ψ (ofQ Fc m M zN)
  have hζ : IsPrimitiveRoot ζ n := by
    have hM0 : toPoly M ≠ 0 := fun h0 ↦ by
      have := (CPoly.trim_eq_nil_iff M).mpr h0
      rw [htrim] at this; rw [this] at hlen; simp at hlen
    have hmin : ∀ Q : ℚ[X], Q ≠ 0 → Q.degree < (toPoly M).degree → aeval ρ Q ≠ 0 :=
      hmin_of_irr M ρ hρ (K := KF Fc m) (by rw [← toPoly_liftQ]; exact Fact.out)
    have h1 := zeta_prim M ρ hρ hmin hM0 n hn0 zN hzNn hzNprim
    rwa [show ζ = aeval ρ (toPoly zN) from T.homNFM_AlgClos_ofQ m hTm M ρ hρ zN]
  -- Group the `cs.length * n + n` points into `r = cs.length + 1` abscissae `0, c_0, ..., c_{r-1}`
  set r := cs.length + 1
  set c_arr : Fin r → T.F m := fun l_idx ↦
    if (l_idx : ℕ) = 0 then 0
    else (T.MP m hTm).sem (kqC Fc ks m cs ((l_idx : ℕ) - 1))
  have hc_list : List.ofFn c_arr = (kxPellTs Fc ks m cs).map (T.MP m hTm).sem := by
    rw [kxPellTs, List.map_cons, List.map_ofFn, (T.MP m hTm).sem_zero]
    apply List.ext_getElem
    · simp [r]
    · intro idx h1 h2
      rw [List.getElem_ofFn]
      cases idx with
      | zero => simp [c_arr]
      | succ k => simp [c_arr]
  have hcinj := T.kx_cinj m hTm A B kt l cs hok
  have hc_inj : Function.Injective c_arr := by
    intro i1 i2 heq
    by_cases h1 : (i1 : ℕ) = 0 <;> by_cases h2 : (i2 : ℕ) = 0
    · exact Fin.ext (by omega)
    · simp only [c_arr, if_pos h1, if_neg h2] at heq
      exact absurd heq.symm (hok0.2 ((i2 : ℕ) - 1) (by omega)).1
    · simp only [c_arr, if_neg h1, if_pos h2] at heq
      exact absurd heq (hok0.2 ((i1 : ℕ) - 1) (by omega)).1
    · simp only [c_arr, if_neg h1, if_neg h2] at heq
      have := congrArg Fin.val (hcinj (a₁ := ⟨(i1 : ℕ) - 1, by omega⟩)
        (a₂ := ⟨(i2 : ℕ) - 1, by omega⟩) heq)
      exact Fin.ext (by dsimp only at this; omega)
  set b_arr : Fin r → K := fun l_idx ↦
    if (l_idx : ℕ) = 0 then ψ (kyZB Fc m M zN z g0 0)
    else ψ (kyBeta Fc ks m n j M g A B kt l cs gs ((l_idx : ℕ) - 1))
  have hb_on : ∀ l_idx : Fin r,
      b_arr l_idx ≠ 0 ∧
        (b_arr l_idx) ^ n =
          (P.map (algebraMap (T.F m) K)).eval (algebraMap (T.F m) K (c_arr l_idx)) := by
    intro l_idx
    by_cases h0 : (l_idx : ℕ) = 0
    · simp only [b_arr, c_arr, if_pos h0, map_zero]
      set idx0 : Fin (cs.length * n + n) := ⟨cs.length * n, by omega⟩
      have hbe0 : kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 idx0 = kyZB Fc m M zN z g0 0 := by
        simp [kyRBe, idx0]
      have hal0 : kyRAl Fc ks m n M cs idx0 = 0 := by simp [kyRAl, idx0]
      refine ⟨by rw [← hbe0]; exact (_root_.map_ne_zero ψ).mpr (hvR idx0).1, ?_⟩
      have hpw := congrArg ψ (hvR idx0).2
      rw [hbe0, hal0, map_pow, ← eval₂_at_apply, ← eval_map, hpf, map_zero] at hpw
      exact hpw
    · simp only [b_arr, c_arr, if_neg h0]
      set q := (l_idx : ℕ) - 1
      have hq_lt : q < cs.length := by omega
      have hlt : q * n < cs.length * n := Nat.mul_lt_mul_of_pos_right hq_lt hn0
      set idxq : Fin (cs.length * n + n) := ⟨q * n, by omega⟩
      have hdivq : q * n / n = q := Nat.mul_div_cancel q hn0
      have hbeq : kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 idxq =
          kyBeta Fc ks m n j M g A B kt l cs gs q := by
        simp only [kyRBe, idxq, dif_pos hlt, kyBe, hdivq, Nat.mul_mod_left, pow_zero, one_mul]
      have halq : ψ (kyRAl Fc ks m n M cs idxq) =
          algebraMap (T.F m) K ((T.MP m hTm).sem (kqC Fc ks m cs q)) := by
        simp only [kyRAl, idxq, dif_pos hlt, kyAl, hdivq, ψ,
          T.homNFM_AlgClos_embM m hTm M ρ hρ, T.psiF_trC m hTm]
        rfl
      refine ⟨by rw [← hbeq]; exact (_root_.map_ne_zero ψ).mpr (hvR idxq).1, ?_⟩
      have hpw := congrArg ψ (hvR idxq).2
      rw [hbeq, map_pow, ← eval₂_at_apply, ← eval_map, hpf, halq] at hpw
      exact hpw
  set mult_arr : Fin r → Fin n → ℕ := fun l_idx s ↦
    if h0 : (l_idx : ℕ) = 0 then av.getD (s : ℕ) 0
    else N * kyMult n j M zN gs cs.length f0
      ⟨((l_idx : ℕ) - 1) * n + (s : ℕ), mul_add_lt_mul (by omega) s.2⟩
  -- Unpack `PrincipalMulN.map ψ`
  have hpmK := hpm.map ψ
  rw [hpf, hd_eq] at hpmK
  obtain ⟨W, hW0, hWs, hWv⟩ := hpmK
  -- Total multiplicity sum matches
  have hsum_eq : (1 * ∑ i : Fin (cs.length * n + n),
      kyRMult m n j M cs zN gs f0 N av i) = ∑ l_idx : Fin r, ∑ s : Fin n, mult_arr l_idx s := by
    rw [one_mul]
    have hR_sum : ∑ l_idx : Fin r, ∑ s : Fin n, mult_arr l_idx s =
        (∑ s : Fin n, av.getD (s : ℕ) 0) +
          ∑ q : Fin cs.length, ∑ s : Fin n,
            N * kyMult n j M zN gs cs.length f0
              ⟨(q : ℕ) * n + (s : ℕ), mul_add_lt_mul q.2 s.2⟩ := by
      rw [Fin.sum_univ_succ]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [mult_arr, Fin.val_zero, ↓reduceDIte]
      · refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [mult_arr, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    have hprod_sum : (∑ q : Fin cs.length, ∑ s : Fin n,
        N * kyMult n j M zN gs cs.length f0 ⟨(q : ℕ) * n + (s : ℕ), mul_add_lt_mul q.2 s.2⟩) =
        ∑ i : Fin (cs.length * n), N * kyMult n j M zN gs cs.length f0 i := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun (qs : Fin cs.length × Fin n) _ ↦
          (⟨(qs.1 : ℕ) * n + (qs.2 : ℕ), mul_add_lt_mul qs.1.2 qs.2.2⟩ : Fin (cs.length * n)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun qs1 _ qs2 _ h ↦ by
          have hv := congrArg Fin.val h
          dsimp only at hv
          have hq : (qs1.1 : ℕ) = (qs2.1 : ℕ) := by
            have h1 : ((qs1.1 : ℕ) * n + (qs1.2 : ℕ)) / n = qs1.1 := by
              rw [mul_comm (qs1.1 : ℕ) n, Nat.mul_add_div hn0,
                Nat.div_eq_zero_iff.mpr (Or.inr qs1.2.2), add_zero]
            have h2 : ((qs2.1 : ℕ) * n + (qs2.2 : ℕ)) / n = qs2.1 := by
              rw [mul_comm (qs2.1 : ℕ) n, Nat.mul_add_div hn0,
                Nat.div_eq_zero_iff.mpr (Or.inr qs2.2.2), add_zero]
            rw [← h1, ← h2, hv]
          exact Prod.ext (Fin.ext hq) (Fin.ext (by rw [hq] at hv; exact Nat.add_left_cancel hv)))
        (fun i _ ↦ ⟨(⟨(i : ℕ) / n, (Nat.div_lt_iff_lt_mul hn0).mpr i.2⟩,
            ⟨(i : ℕ) % n, Nat.mod_lt _ hn0⟩),
          Finset.mem_univ _, Fin.ext (by dsimp only; rw [mul_comm, Nat.div_add_mod])⟩)
        (fun _ _ ↦ rfl)
    conv_rhs => rw [hR_sum, hprod_sum, add_comm]
    conv_lhs =>
      rw [show (∑ i : Fin (cs.length * n + n), kyRMult m n j M cs zN gs f0 N av i) =
        ∑ i : Fin (cs.length * n + n),
          (if h : (i : ℕ) < cs.length * n then N * kyMult n j M zN gs cs.length f0 ⟨i, h⟩
           else av.getD ((i : ℕ) - cs.length * n) 0) from rfl]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦
        if h : i < cs.length * n then N * kyMult n j M zN gs cs.length f0 ⟨i, h⟩
        else av.getD (i - cs.length * n) 0),
      Finset.sum_range_add]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ dif_pos i.2
    · rw [Fin.sum_univ_eq_sum_range (fun s ↦ av.getD s 0)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [dif_neg (by omega), Nat.add_sub_cancel_left]
  -- Vanishing at each `(c_arr l_idx, ζ^s * b_arr l_idx)`
  have hWv' : ∀ (l_idx : Fin r) (s : Fin n),
      Sup.VanishAtN (P.map (algebraMap (T.F m) K)) n W
        (algebraMap (T.F m) K (c_arr l_idx)) (ζ ^ (s : ℕ) * b_arr l_idx) (mult_arr l_idx s) := by
    intro l_idx s
    by_cases h0 : (l_idx : ℕ) = 0
    · set idx : Fin (cs.length * n + n) := ⟨cs.length * n + (s : ℕ), by omega⟩
      have hv := hWv idx
      dsimp only at hv
      have hnlt : ¬ cs.length * n + (s : ℕ) < cs.length * n := by omega
      have hal : ψ (kyRAl Fc ks m n M cs idx) = algebraMap (T.F m) K (c_arr l_idx) := by
        simp only [kyRAl, idx, dif_neg hnlt, c_arr, if_pos h0, map_zero]
      have hbe : ψ (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 idx) =
          ζ ^ (s : ℕ) * b_arr l_idx := by
        simp only [kyRBe, idx, dif_neg hnlt, Nat.add_sub_cancel_left, kyZB, b_arr, if_pos h0,
          pow_zero, one_mul, map_mul, map_pow, ζ]
      have hmu : 1 * kyRMult m n j M cs zN gs f0 N av idx = mult_arr l_idx s := by
        simp only [one_mul, kyRMult, idx, dif_neg hnlt, Nat.add_sub_cancel_left,
          mult_arr, dif_pos h0]
      rwa [hal, hbe, hmu] at hv
    · set q := (l_idx : ℕ) - 1
      have hq_lt : q < cs.length := by omega
      have hlt : q * n + (s : ℕ) < cs.length * n := mul_add_lt_mul hq_lt s.2
      set idx : Fin (cs.length * n + n) := ⟨q * n + (s : ℕ), by omega⟩
      have hdiv : (q * n + (s : ℕ)) / n = q := by
        rw [mul_comm q n, Nat.mul_add_div hn0, Nat.div_eq_zero_iff.mpr (Or.inr s.2), add_zero]
      have hmod : (q * n + (s : ℕ)) % n = (s : ℕ) := by
        rw [mul_comm q n, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
      have hv := hWv idx
      dsimp only at hv
      have hal : ψ (kyRAl Fc ks m n M cs idx) = algebraMap (T.F m) K (c_arr l_idx) := by
        simp only [kyRAl, idx, dif_pos hlt, kyAl, hdiv, c_arr, if_neg h0, ψ,
          T.homNFM_AlgClos_embM m hTm M ρ hρ, T.psiF_trC m hTm, q]
        rfl
      have hbe : ψ (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 idx) =
          ζ ^ (s : ℕ) * b_arr l_idx := by
        simp only [kyRBe, idx, dif_pos hlt, kyBe, hdiv, hmod, b_arr, if_neg h0,
          map_mul, map_pow, ζ, q]
      have hmu : 1 * kyRMult m n j M cs zN gs f0 N av idx = mult_arr l_idx s := by
        simp only [one_mul, kyRMult, idx, dif_pos hlt, mult_arr, dif_neg h0, q]
      rwa [hal, hbe, hmu] at hv
  -- Extract `SupCertD` from `kySupD1`
  unfold kySupD1 at hsup
  dsimp only at hsup
  split at hsup
  · cases hsup
  rename_i p_cert hp_cert
  have hcertD := supDChk_sound (T.MP m hTm) n w A ((w * degG (MO Fc ks m) A) / n)
    (kxPellTs Fc ks m cs) (kqC Fc ks m cs q1) p_cert.1 p_cert.2 hsup
  set l₀ : Fin r := ⟨q1 + 1, by omega⟩
  have hcl0 : c_arr l₀ = (T.MP m hTm).sem (kqC Fc ks m cs q1) := by
    simp [c_arr, l₀]
  rw [← hc_list, ← hcl0] at hcertD
  -- Apply `sup_principal_none`!
  have hzero := sup_principal_none hK hn1 hw1 hwn P hPd hdegpos hcop hζ c_arr b_arr hc_inj hb_on
    mult_arr W hW0 (fun j' a' h ↦ by rw [← hsum_eq]; exact hWs j' a' h) hWv' l₀ hcertD
  have hl0_nz : (l₀ : ℕ) ≠ 0 := by simp [l₀]
  have hzero' : (N : K) * ∑ s : Fin n,
      (kyMult n j M zN gs cs.length f0 ⟨q1 * n + (s : ℕ), mul_add_lt_mul hq1 s.2⟩ : K) *
        ζ ^ ((s : ℕ) * w) = 0 := by
    rw [Finset.mul_sum, ← hzero]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [mult_arr, dif_neg hl0_nz, show (l₀ : ℕ) - 1 = q1 by simp [l₀]]
    rw [Nat.cast_mul]
    ring
  -- `kyCharNZ` certifies that the character sum is non-zero in `NFM Fc m M`, hence in `K`!
  unfold kyCharNZ at hchar
  rw [decide_eq_true_eq] at hchar
  have hchar_psi : ψ (kyCharSum Fc m n j M zN gs cs.length f0 q1 w) ≠ 0 :=
    (_root_.map_ne_zero ψ).mpr hchar
  unfold kyCharSum at hchar_psi
  rw [dif_pos hq1, dif_pos hn0, map_sum] at hchar_psi
  have hsum_same : (∑ s : Fin n,
      (kyMult n j M zN gs cs.length f0 ⟨q1 * n + (s : ℕ), mul_add_lt_mul hq1 s.2⟩ : K) *
        ζ ^ ((s : ℕ) * w)) =
      ∑ x : Fin n, ψ ((kyMult n j M zN gs cs.length f0
        ⟨q1 * n + (x : ℕ), mul_add_lt_mul hq1 x.2⟩ : NFM Fc m M) *
        ofQ Fc m M zN ^ ((x : ℕ) * w)) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, map_natCast, map_pow]
  rw [hsum_same] at hzero'
  have hN0 : (N : K) = 0 := (mul_eq_zero.mp hzero').resolve_right hchar_psi
  exact absurd (Nat.cast_eq_zero.mp hN0) (by omega)

set_option maxHeartbeats 8000000 in
-- Liouville lift + ky_nontors_free + algebraic-closure fiber above t = 0 + sup_principal_none
open Classical in
/-- **Direct non-elementarity from `kySupIndepCert` without requiring `krZ` or `g0` over `t = 0`**:
since `AlgebraicClosure (T.F m)` always supplies an `n`-th root of `A(0) ≠ 0`, a passed
`kySupIndepCert` refutes `HasElementaryIntegral` even when `A(0)` is only partially split over
`Kₘ ⊗ N` (`n = 4, 6`). -/
theorem kySupIndep_not_elementary (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m}
    (hk : ks m = .exp g) (n j : ℕ) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (f0 : ℕ)
    (hf0 : f0 ∈ ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)))
    (hcert : kySupIndepCert Fc ks m n j M g A B kt l cs zN gs f0 = true) :
    ¬ HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) := by
  intro hf
  unfold kySupIndepCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_map,
    List.mem_range] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨hn1, hj0⟩, hjn⟩, hjc⟩, hok⟩, hcst⟩, hF⟩, w, ⟨w0, hw0, rfl⟩, q1, hq1, hchar,
    hsup⟩ := hcert
  set w := w0 + 1
  have hn0 : 0 < n := by omega
  have hw1 : 1 ≤ w := by omega
  have hwn : w < n := by omega
  obtain ⟨htrim, hlen, -, -, -, -⟩ := kyFieldOK_spec hF
  have hMne : M ≠ [] := fun h ↦ by rw [h] at hlen; simp at hlen
  have hMdegpos : 0 < (toPoly M).natDegree := by
    have := CPoly.length_trim (p := M) (by rw [htrim]; exact hMne)
    rw [htrim] at this; omega
  -- Lift Liouville witness to a realization `TE` containing a constant root `ρ` of `M`
  obtain ⟨E, _, _, _, TE, θE, -, ρE, ι, sI, c_liouv, u, v, hTEn, hθE, -, -, hρE, hρd, hcd, hu, hv,
    heq⟩ := T.ky_lift m hn n hn0 A θ hθ hgen _ j hf 1 one_ne_zero (toPoly M) hMdegpos
  obtain ⟨hTrE, hsqE, hdegAE, hcopAE, hME, -, -⟩ :=
    TE.kr_setup (lv := lv) hmon hdeg m hTEn hc n j A hsqc hdegpos hcop
  have hTmE : TE.Tr m := hTrE.of_succ
  obtain ⟨ρ, hρ, hζ⟩ := TE.ky_rootF m hTmE n j hn0 g A B kt l cs M zN gs hF ρE hρE hρd
  set S := TE.krS m hTrE A hsqE hdegAE n hn0 θE hθE
  set K := AlgebraicClosure (TE.F m)
  have hK : ∀ a : TE.F m, (algebraMap (TE.F m) K a)′ = algebraMap (TE.F m) K a′ :=
    fun a ↦ deriv_algebraMap a
  set comps := (List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)
  have hmin : ∀ Q : ℚ[X], Q ≠ 0 → Q.degree < (toPoly M).degree → aeval ρ Q ≠ 0 :=
    hmin_of_irr M ρ hρ (K := KF Fc m) (by rw [← toPoly_liftQ]; exact Fact.out)
  have hok' := TE.kxOK_spec m hTmE A B kt l cs hok
  have hD0 : ∀ q < cs.length, (TE.MP m hTmE).sem (kxD Fc ks m g cs q) ≠ 0 := fun q hq ↦
    TE.kxD_ne m hME hk cs q (hok'.2 q hq).1
  obtain ⟨-, hβf, hresf⟩ :=
    TE.ky_points m hTmE n j hn0 hjc g A B kt l cs M ρ hρ zN gs hok hcst hF hmin hD0
  set ψ := TE.psiNFM m hTmE M ρ hρ
  have hx := TE.krS_hx m hTrE A hsqE hdegAE n hn0 θE hθE (by omega) hk
  obtain ⟨hb, hbm, hDR, hDoff, hbP⟩ := TE.ky_data m hTrE A hsqE hdegAE n hn0 θE hθE B kt l cs j
  set cq : Fin cs.length → TE.F m := fun q ↦ (TE.MP m hTmE).sem (kqC Fc ks m cs q)
  set βq : Fin cs.length → TE.F m := fun q ↦ ψ (kyBeta Fc ks m n j M g A B kt l cs gs q)
  set ν : Fin comps.length → TE.F m := fun t ↦ ρ ^ comps[(t : ℕ)]
  set rr : Fin cs.length → ℕ → Fin comps.length → ℚ := fun q kk t ↦
    kyR n j M zN gs comps[(t : ℕ)] (q * n + kk % n)
  have hc0 : ∀ q : Fin cs.length, cq q ≠ 0 := fun q ↦ (hok'.2 q q.2).1
  have hRne : ∀ q : Fin cs.length, (X ^ kt * GPoly.toPoly (TE.MP m hTmE)
      (prodLinG Fc ks m (cs.eraseIdx q))).eval (cq q) ≠ 0 :=
    fun q ↦ TE.kx_Rne m hTmE A B kt l cs hok q
  have hβq' : ∀ q : Fin cs.length, βq q ≠ 0 ∧ βq q ^ S.n = S.p.eval (cq q) := fun q ↦ hβf q q.2
  have hMdeg : (toPoly M).natDegree = M.length - 1 := by
    have := CPoly.length_trim (p := M) (by rw [htrim]; exact hMne)
    rw [htrim] at this; omega
  have hres : ∀ (q : Fin cs.length) (kk : ℕ), (GPoly.toPoly (TE.MP m hTmE) B).eval (cq q) *
      (aeval ρ (toPoly zN) ^ kk * βq q) ^ j =
      (∑ t, (rr q kk t : TE.F m) * ν t) * (((TE.val m g)′ * cq q - (cq q)′) *
        (X ^ kt * GPoly.toPoly (TE.MP m hTmE) (prodLinG Fc ks m (cs.eraseIdx q)) *
          S.p ^ l).eval (cq q)) := by
    intro q kk
    have h1 := hresf q q.2 kk
    have hi : (q : ℕ) * n + kk % n < cs.length * n := mul_add_lt_mul q.2 (Nat.mod_lt kk hn0)
    rw [hMdeg, ky_res_comps n j M zN gs cs.length (fun f ↦ (ρ : TE.F m) ^ f) _ hi] at h1
    rw [h1, TE.sem_kxD m hTmE, TE.sem_kxR m hTmE, TE.sem_eq_val m hTmE g]
    congr 1
    have hSp : S.p = GPoly.toPoly (TE.MP m hTmE) A := rfl
    rw [hSp]; simp only [eval_mul, eval_pow, eval_X]; ring
  have hnd : comps.Nodup := List.nodup_range.filter _
  have hlt : ∀ t : Fin comps.length, comps[(t : ℕ)] < (toPoly M).natDegree := fun t ↦ by
    have := List.mem_filter.mp (List.getElem_mem t.2)
    rw [hMdeg]; exact List.mem_range.mp this.1
  have hνi : ∀ tt : Fin comps.length → ℚ, ∑ e, (tt e : TE.F m) * ν e = 0 → ∀ e, tt e = 0 := by
    intro tt htt e
    set t' : ℕ → ℚ := fun f ↦ ∑ e' : Fin comps.length, if comps[(e' : ℕ)] = f then tt e' else 0
    have hsum : ∑ f ∈ Finset.range (toPoly M).natDegree, (t' f : TE.F m) * ρ ^ f = 0 := by
      rw [← htt]
      simp only [t', Rat.cast_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      rw [Finset.sum_eq_single comps[(e' : ℕ)]
        (fun f _ hne ↦ by rw [if_neg (Ne.symm hne)]; simp)
        (fun h ↦ absurd (Finset.mem_range.mpr (hlt e')) h), if_pos rfl]
    have := pow_indep M ρ hmin (fun h ↦ hMne (by
      have := (CPoly.trim_eq_nil_iff M).mpr h; rwa [htrim] at this)) t' hsum _ (hlt e)
    simp only [t'] at this
    rwa [Finset.sum_eq_single e (fun e' _ he' ↦ by
        rw [if_neg]; intro h; exact he' (Fin.ext (hnd.getElem_inj_iff.mp h)))
      (fun h ↦ absurd (Finset.mem_univ e) h), if_pos rfl] at this
  obtain ⟨e0, he0l, he0⟩ := List.mem_iff_getElem.mp hf0
  have hu' : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ (TE.F m)⟮S.x⟯⟮S.y⟯ :=
    fun i hi ↦ ⟨(hu i hi).1, TE.krS_mem m hTrE A hsqE hdegAE n hn0 θE hθE _ (hu i hi).2⟩
  obtain ⟨V, hV0, Mv, hMv, hVo, hVz⟩ := S.ky_nontors_free (K := K)
    _ hx (aeval ρ (toPoly zN)) hζ ⟨j, hjn⟩ hK (TE.keS_good m hME hk)
    (TE.keS_constC m) cq hc0 (GPoly.toPoly (TE.MP m hTmE) B) l _ hb _ _ hDR hRne hDoff hbP βq
    hβq' ν rr hres hj0 hbm hνi sI c_liouv u hcd hu' v
    (TE.krS_mem m hTrE A hsqE hdegAE n hn0 θE hθE _ hv) heq ⟨e0, he0l⟩
  -- Pick ANY `n`-th root `b₀ ∈ K` of `S.p.eval 0 ≠ 0` in the algebraic closure `K`!
  have hA0_ne : S.p.eval 0 ≠ 0 := by
    have : S.p.eval 0 = (TE.MP m hTmE).sem (A.getD 0 (MO Fc ks m).zero) := by
      change (GPoly.toPoly (TE.MP m hTmE) A).eval 0 = _
      cases A <;> simp [GPoly.toPoly, (TE.MP m hTmE).sem_zero]
    rw [this]; exact hok'.1
  have hdeg_b0 : 0 < (X ^ n - C (algebraMap (TE.F m) K (S.p.eval 0)) : K[X]).degree := by
    rw [Polynomial.degree_eq_natDegree (monic_X_pow_sub_C _ hn0.ne').ne_zero, natDegree_X_pow_sub_C]
    exact_mod_cast hn0
  set b₀ : K := Classical.choose (IsAlgClosed.exists_root _ hdeg_b0.ne')
  have hb₀_pow : b₀ ^ n = algebraMap (TE.F m) K (S.p.eval 0) := by
    have hr0 := Classical.choose_spec (IsAlgClosed.exists_root _ hdeg_b0.ne')
    rw [Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hr0
    exact sub_eq_zero.mp hr0
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hn0.ne'] at hb₀_pow
    exact hA0_ne ((algebraMap (TE.F m) K).injective (by rw [← hb₀_pow, map_zero]))
  set ζK : K := algebraMap (TE.F m) K (aeval ρ (toPoly zN))
  have hζK : IsPrimitiveRoot ζK n := hζ.map_of_injective (algebraMap (TE.F m) K).injective
  have hSn : S.n = n := rfl
  haveI : NeZero n := ⟨hn0.ne'⟩
  -- Construct integral element `G = V^{Lf} * ∏ (x - c_q)^{Mv * sh_q} * x^s` in `(TE.F m)⟮S.x⟯⟮S.y⟯`
  set Lf : ℕ := kyDen n j M zN gs cs.length f0
  set ov : ℕ → ℤ := fun k ↦ (Lf : ℤ) * S.ordAt K V 0 (ζK ^ k * b₀)
  set s_sh : ℕ := ∑ k ∈ Finset.range n, (ov k).natAbs
  have hovs : ∀ k < n, 0 ≤ ov k + s_sh := fun k hk ↦ by
    have h1 : (ov k).natAbs ≤ s_sh :=
      Finset.single_le_sum (f := fun k ↦ (ov k).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr hk)
    have h2 : -(ov k) ≤ ((ov k).natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs _
    omega
  set sh_q : ℕ → ℤ := fun q ↦ kySh n j M zN gs cs.length f0 q
  set U : (TE.F m)⟮S.x⟯⟮S.y⟯ :=
    ∏ q : Fin cs.length, S.polyX (X - Polynomial.C (cq q)) ^ ((Mv : ℤ) * sh_q q)
  have hU0 : U ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ ↦
    zpow_ne_zero _ (S.polyX_ne_zero (X_sub_C_ne_zero _))
  have hVL : V ^ (Lf : ℤ) ≠ 0 := zpow_ne_zero _ hV0
  have hxE0 : S.xE ^ (s_sh : ℤ) ≠ 0 := zpow_ne_zero _ S.xE_ne
  set G_el : (TE.F m)⟮S.x⟯⟮S.y⟯ := V ^ (Lf : ℤ) * U * S.xE ^ (s_sh : ℤ)
  have hG0 : G_el ≠ 0 := mul_ne_zero (mul_ne_zero hVL hU0) hxE0
  -- Group abscissae `0, cq 0, ..., cq (cs.length - 1)`
  set r := cs.length + 1
  set c_arr : Fin r → TE.F m := fun l_idx ↦
    if h0 : (l_idx : ℕ) = 0 then 0 else cq ⟨(l_idx : ℕ) - 1, by omega⟩
  set b_arr : Fin r → K := fun l_idx ↦
    if h0 : (l_idx : ℕ) = 0 then b₀
    else algebraMap (TE.F m) K (βq ⟨(l_idx : ℕ) - 1, by omega⟩)
  set mult_arr : Fin r → Fin n → ℕ := fun l_idx s ↦
    if h0 : (l_idx : ℕ) = 0 then (ov (s : ℕ) + s_sh).toNat
    else Mv * kyMult n j M zN gs cs.length f0
      ⟨((l_idx : ℕ) - 1) * n + (s : ℕ), mul_add_lt_mul (by omega) s.2⟩
  have hcinj := TE.kx_cinj m hTmE A B kt l cs hok
  have hc_inj : Function.Injective c_arr := by
    intro i1 i2 heq'
    by_cases h1 : (i1 : ℕ) = 0 <;> by_cases h2 : (i2 : ℕ) = 0
    · exact Fin.ext (by omega)
    · simp only [c_arr, dif_pos h1, dif_neg h2] at heq'
      exact absurd heq'.symm (hc0 ⟨(i2 : ℕ) - 1, by omega⟩)
    · simp only [c_arr, dif_neg h1, dif_pos h2] at heq'
      exact absurd heq' (hc0 ⟨(i1 : ℕ) - 1, by omega⟩)
    · simp only [c_arr, dif_neg h1, dif_neg h2] at heq'
      have := congrArg Fin.val (hcinj heq')
      exact Fin.ext (by dsimp only at this; omega)
  have hb_on : ∀ l_idx : Fin r,
      b_arr l_idx ≠ 0 ∧
        (b_arr l_idx) ^ n =
          (S.p.map (algebraMap (TE.F m) K)).eval (algebraMap (TE.F m) K (c_arr l_idx)) := by
    intro l_idx
    by_cases h0 : (l_idx : ℕ) = 0
    · simp only [b_arr, c_arr, dif_pos h0, map_zero]
      refine ⟨hb₀_ne, ?_⟩
      rw [hb₀_pow, eval_map, ← map_zero (algebraMap (TE.F m) K), eval₂_at_apply]
    · simp only [b_arr, c_arr, dif_neg h0]
      obtain ⟨h1, h2⟩ := hβq' ⟨(l_idx : ℕ) - 1, by omega⟩
      rw [hSn] at h2
      refine ⟨(_root_.map_ne_zero _).mpr h1, ?_⟩
      rw [← map_pow, h2, eval_map, eval₂_at_apply]
  -- Compute `ordAt` of `U` and `G_el` at all finite points of `yⁿ = S.p(x)` over `K`
  have hordU : ∀ a b : K, b ^ S.n = (S.p.map (algebraMap (TE.F m) K)).eval a →
      S.ordAt K U a b =
        ∑ q : Fin cs.length, (Mv : ℤ) * sh_q q *
          (if a = algebraMap (TE.F m) K (cq q) then (if b = 0 then (S.n : ℤ) else 1) else 0) := by
    intro a b hv_pt
    rw [S.ordAt_prod hv_pt _ _ (fun q _ ↦ zpow_ne_zero _
      (S.polyX_ne_zero (X_sub_C_ne_zero _)))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [S.ordAt_zpow hv_pt, S.ordAt_X_sub _ a b hv_pt]
  set pts_fin : Finset (K × K) :=
    Finset.univ.biUnion fun l_idx : Fin r ↦
      Finset.univ.image fun s : Fin n ↦
        (algebraMap (TE.F m) K (c_arr l_idx), ζK ^ (s : ℕ) * b_arr l_idx)
  have hord_G : ∀ (a b : K), b ^ S.n = (S.p.map (algebraMap (TE.F m) K)).eval a →
      S.ordAt K G_el a b =
        if ha0 : a = 0 then
          if hs_ex : ∃ s : Fin n, b = ζK ^ (s : ℕ) * b₀ then
            (mult_arr ⟨0, by omega⟩ (Classical.choose hs_ex) : ℤ)
          else 0
        else if hq_ex : ∃ q : Fin cs.length, a = algebraMap (TE.F m) K (cq q) then
          let q := Classical.choose hq_ex
          if hs_ex : ∃ s : Fin n, b = ζK ^ (s : ℕ) * algebraMap (TE.F m) K (βq q) then
            (mult_arr ⟨(q : ℕ) + 1, by omega⟩ (Classical.choose hs_ex) : ℤ)
          else 0
        else 0 := by
    intro a b hv_pt
    dsimp only [G_el]
    rw [S.ordAt_mul hv_pt (mul_ne_zero hVL hU0) hxE0,
      S.ordAt_mul hv_pt hVL hU0, S.ordAt_zpow hv_pt, hordU a b hv_pt,
      S.ordAt_zpow hv_pt, S.ordAt_xE a b hv_pt]
    by_cases ha0 : a = 0
    · rw [dif_pos ha0]
      subst ha0
      have hb_ratio : (b / b₀) ^ n = 1 := by
        have hv1 : b ^ n = (S.p.map (algebraMap (TE.F m) K)).eval 0 := hv_pt
        rw [div_pow, hv1, eval_map, ← map_zero (algebraMap (TE.F m) K), eval₂_at_apply,
          ← hb₀_pow, div_self (pow_ne_zero _ hb₀_ne)]
      obtain ⟨s_nat, hs_lt, hs_eq⟩ := hζK.eq_pow_of_pow_eq_one hb_ratio
      have hs_ex : ∃ s : Fin n, b = ζK ^ (s : ℕ) * b₀ :=
        ⟨⟨s_nat, hs_lt⟩, by dsimp only; rw [hs_eq, div_mul_cancel₀ _ hb₀_ne]⟩
      rw [dif_pos hs_ex]
      set s := Classical.choose hs_ex
      have hbs : b = ζK ^ (s : ℕ) * b₀ := Classical.choose_spec hs_ex
      have hb_ne : b ≠ 0 := by
        rw [hbs]; exact mul_ne_zero (pow_ne_zero _ (hζK.ne_zero hn0.ne')) hb₀_ne
      have hu_ord0 : (∑ q : Fin cs.length, (Mv : ℤ) * sh_q q *
          (if (0 : K) = algebraMap (TE.F m) K (cq q) then (if b = 0 then (S.n : ℤ) else 1)
           else 0)) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by
          rw [if_neg (fun h ↦ hc0 q
            ((map_eq_zero_iff _ (algebraMap (TE.F m) K).injective).mp h.symm)), mul_zero]
      rw [hu_ord0, add_zero, if_pos rfl, if_neg hb_ne, mul_one, hbs]
      have hm_eq : (mult_arr ⟨0, by omega⟩ s : ℤ) = ov (s : ℕ) + s_sh := by
        simp only [mult_arr, ↓reduceDIte]
        exact Int.toNat_of_nonneg (hovs (s : ℕ) s.2)
      rw [hm_eq]
    · rw [dif_neg ha0, if_neg ha0, mul_zero, add_zero]
      by_cases hq_ex : ∃ q : Fin cs.length, a = algebraMap (TE.F m) K (cq q)
      · rw [dif_pos hq_ex]
        set q := Classical.choose hq_ex
        have haq : a = algebraMap (TE.F m) K (cq q) := Classical.choose_spec hq_ex
        have hβq_K_ne : algebraMap (TE.F m) K (βq q) ≠ 0 :=
          (_root_.map_ne_zero _).mpr (hβq' q).1
        have hb_ratio : (b / algebraMap (TE.F m) K (βq q)) ^ n = 1 := by
          rw [div_pow]
          have h1 : b ^ n = (S.p.map (algebraMap (TE.F m) K)).eval a := hv_pt
          have h2q : (βq q) ^ n = S.p.eval (cq q) := by rw [← hSn]; exact (hβq' q).2
          rw [haq, eval_map, eval₂_at_apply, ← h2q, map_pow] at h1
          rw [h1, div_self (pow_ne_zero _ hβq_K_ne)]
        obtain ⟨s_nat, hs_lt, hs_eq⟩ := hζK.eq_pow_of_pow_eq_one hb_ratio
        have hs_ex : ∃ s : Fin n, b = ζK ^ (s : ℕ) * algebraMap (TE.F m) K (βq q) :=
          ⟨⟨s_nat, hs_lt⟩, by dsimp only; rw [hs_eq, div_mul_cancel₀ _ hβq_K_ne]⟩
        rw [dif_pos hs_ex]
        set s := Classical.choose hs_ex
        have hbs : b = ζK ^ (s : ℕ) * algebraMap (TE.F m) K (βq q) :=
          Classical.choose_spec hs_ex
        have hb_ne : b ≠ 0 := by
          rw [hbs]; exact mul_ne_zero (pow_ne_zero _ (hζK.ne_zero hn0.ne')) hβq_K_ne
        have hu_ord_q : (∑ q' : Fin cs.length, (Mv : ℤ) * sh_q q' *
            (if a = algebraMap (TE.F m) K (cq q') then (if b = 0 then (S.n : ℤ) else 1)
             else 0)) = (Mv : ℤ) * sh_q q := by
          rw [Finset.sum_eq_single q]
          · rw [if_pos haq, if_neg hb_ne, mul_one]
          · intro q' _ hqq'
            rw [if_neg, mul_zero]
            intro heq_c
            rw [haq] at heq_c
            exact hqq' (hcinj ((algebraMap (TE.F m) K).injective heq_c)).symm
          · intro h0; exact absurd (Finset.mem_univ q) h0
        rw [hu_ord_q]
        have hpq1 : (Differential.SuperData.pq (K := K) (aeval ρ (toPoly zN)) cq βq q s).1 = a := by
          simp [Differential.SuperData.pq, haq]
        have hpq2 : (Differential.SuperData.pq (K := K) (aeval ρ (toPoly zN)) cq βq q s).2 = b := by
          simp [Differential.SuperData.pq, hbs, ζK]
        have hVo_qs := hVo q s
        rw [hpq1, hpq2] at hVo_qs
        set i0 : Fin (cs.length * n) := ⟨(q : ℕ) * n + (s : ℕ), mul_add_lt_mul q.2 s.2⟩
        have hdiv_q : ((q : ℕ) * n + (s : ℕ)) / n = q := by
          rw [mul_comm (q : ℕ) n, Nat.mul_add_div hn0,
            Nat.div_eq_zero_iff.mpr (Or.inr s.2), add_zero]
        have hzc := Differential.SuperData.rat_mul_den_int (kyR n j M zN gs f0 i0) Lf
          (dvd_lcmL (List.mem_map.mpr ⟨(i0 : ℕ), List.mem_range.mpr i0.2, rfl⟩))
        have hshq : -kyZc n j M zN gs cs.length f0 i0 ≤ kySh n j M zN gs cs.length f0 q := by
          simp only [kySh]
          refine foldr_max_ge _ _ (List.mem_map.mpr ⟨(s : ℕ), List.mem_range.mpr s.2, ?_⟩)
          simp only [i0]
        have hmult : (kyMult n j M zN gs cs.length f0 i0 : ℤ) =
            kyZc n j M zN gs cs.length f0 i0 + kySh n j M zN gs cs.length f0 q := by
          rw [kyMult]
          simp only [i0, hdiv_q]
          rw [Int.toNat_of_nonneg (by simp only [i0] at hshq; omega)]
        have hrrq : rr q (s : ℕ) ⟨e0, he0l⟩ = kyR n j M zN gs f0 i0 := by
          simp only [rr, he0, i0, Nat.mod_eq_of_lt s.2]
        rw [hrrq] at hVo_qs
        have hfin : ((Lf : ℤ) * S.ordAt K V a b : ℚ) =
            Mv * kyZc n j M zN gs cs.length f0 i0 := by
          push_cast; rw [hVo_qs, kyZc, ← hzc]; ring
        have hfin' : (Lf : ℤ) * S.ordAt K V a b = Mv * kyZc n j M zN gs cs.length f0 i0 := by
          exact_mod_cast hfin
        simp only [mult_arr, Nat.add_sub_cancel]
        push_cast
        change (Lf : ℤ) * S.ordAt K V a b + (Mv : ℤ) * sh_q q =
          (Mv : ℤ) * (kyMult n j M zN gs cs.length f0 i0 : ℤ)
        rw [hfin', hmult]
        dsimp only [sh_q]
        ring
      · rw [dif_neg hq_ex]
        have hV_z : S.ordAt K V a b = 0 :=
          hVz a b hv_pt ha0 fun q haq ↦ hq_ex ⟨q, haq⟩
        have hu_z : (∑ q : Fin cs.length, (Mv : ℤ) * sh_q q *
            (if a = algebraMap (TE.F m) K (cq q) then (if b = 0 then (S.n : ℤ) else 1)
             else 0)) = 0 :=
          Finset.sum_eq_zero fun q _ ↦ by
            rw [if_neg (fun haq ↦ hq_ex ⟨q, haq⟩), mul_zero]
        rw [hV_z, mul_zero, hu_z, add_zero]
  -- `G_el` is integral and has exact pole order `M_tot = ∑ l, ∑ s, mult_arr l s` at `∞`!
  have hG_int : S.IsIntegralS K G_el := by
    intro a b hv_pt
    rw [hord_G a b hv_pt]
    dsimp only
    split_ifs <;> exact Nat.cast_nonneg _
  set M_tot : ℕ := ∑ l_idx : Fin r, ∑ s : Fin n, mult_arr l_idx s
  have hG_inf : -((M_tot : ℕ) : ℤ) ≤ S.ordInf K G_el := by
    have hsum0 := S.degree_eq' K hcopAE G_el hG0 hG_int pts_fin
      (fun Q hQ ↦ by
        obtain ⟨l_idx, _, hQ'⟩ := Finset.mem_biUnion.mp hQ
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hQ'
        dsimp only
        rw [mul_pow, ← pow_mul, mul_comm (s : ℕ) S.n, pow_mul,
          show S.n = n from rfl, hζK.pow_eq_one, one_pow, one_mul]
        exact (hb_on l_idx).2)
      (fun a b hv_pt hnot ↦ by
        rw [hord_G a b hv_pt]
        by_cases ha0 : a = 0
        · rw [dif_pos ha0]
          by_cases hs_ex : ∃ s : Fin n, b = ζK ^ (s : ℕ) * b₀
          · exfalso; apply hnot
            refine Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨Classical.choose hs_ex, Finset.mem_univ _, ?_⟩⟩
            simp only [c_arr, b_arr, ↓reduceDIte, map_zero]
            exact Prod.ext ha0.symm (Classical.choose_spec hs_ex).symm
          · rw [dif_neg hs_ex]
        · rw [dif_neg ha0]
          by_cases hq_ex : ∃ q : Fin cs.length, a = algebraMap (TE.F m) K (cq q)
          · rw [dif_pos hq_ex]
            set q := Classical.choose hq_ex
            by_cases hs_ex : ∃ s : Fin n, b = ζK ^ (s : ℕ) * algebraMap (TE.F m) K (βq q)
            · exfalso; apply hnot
              refine Finset.mem_biUnion.mpr ⟨⟨(q : ℕ) + 1, by omega⟩, Finset.mem_univ _,
                Finset.mem_image.mpr ⟨Classical.choose hs_ex, Finset.mem_univ _, ?_⟩⟩
              simp only [c_arr, b_arr, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
              exact Prod.ext (Classical.choose_spec hq_ex).symm (Classical.choose_spec hs_ex).symm
            · rw [dif_neg hs_ex]
          · rw [dif_neg hq_ex])
    have hpts_sum : ∑ Q ∈ pts_fin, S.ordAt K G_el Q.1 Q.2 = (M_tot : ℤ) := by
      rw [Finset.sum_biUnion]
      · simp only [M_tot, Nat.cast_sum]
        refine Finset.sum_congr rfl fun l_idx _ ↦ ?_
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hv_ls : (ζK ^ (s : ℕ) * b_arr l_idx) ^ S.n =
              (S.p.map (algebraMap (TE.F m) K)).eval (algebraMap (TE.F m) K (c_arr l_idx)) := by
            rw [mul_pow, show S.n = n from rfl, ← pow_mul, mul_comm (s : ℕ) n, pow_mul,
              hζK.pow_eq_one, one_pow, one_mul, (hb_on l_idx).2]
          rw [hord_G _ _ hv_ls]
          by_cases h0 : (l_idx : ℕ) = 0
          · have hc0_eq : algebraMap (TE.F m) K (c_arr l_idx) = 0 := by
              simp only [c_arr, dif_pos h0, map_zero]
            have hb0_eq : b_arr l_idx = b₀ := by simp only [b_arr, dif_pos h0]
            rw [dif_pos hc0_eq, hb0_eq]
            have hs_ex : ∃ s' : Fin n, ζK ^ (s : ℕ) * b₀ = ζK ^ (s' : ℕ) * b₀ := ⟨s, rfl⟩
            rw [dif_pos hs_ex]
            have hs_eq : Classical.choose hs_ex = s := by
              have h1 := mul_right_cancel₀ hb₀_ne (Classical.choose_spec hs_ex).symm
              exact Fin.ext (hζK.pow_inj (Classical.choose hs_ex).2 s.2 h1)
            have hl_eq : (⟨0, by omega⟩ : Fin r) = l_idx := Fin.ext h0.symm
            rw [hs_eq, hl_eq]
          · have hc_nz : algebraMap (TE.F m) K (c_arr l_idx) ≠ 0 := by
              simp only [c_arr, dif_neg h0]
              exact (_root_.map_ne_zero _).mpr (hc0 ⟨(l_idx : ℕ) - 1, by omega⟩)
            rw [dif_neg hc_nz]
            have hq_ex : ∃ q : Fin cs.length,
                algebraMap (TE.F m) K (c_arr l_idx) = algebraMap (TE.F m) K (cq q) :=
              ⟨⟨(l_idx : ℕ) - 1, by omega⟩, by simp only [c_arr, dif_neg h0]⟩
            rw [dif_pos hq_ex]
            have hq_eq : Classical.choose hq_ex = ⟨(l_idx : ℕ) - 1, by omega⟩ := by
              have h1 : cq ⟨(l_idx : ℕ) - 1, by omega⟩ = cq (Classical.choose hq_ex) := by
                rw [← show c_arr l_idx = cq ⟨(l_idx : ℕ) - 1, by omega⟩ by
                  simp only [c_arr, dif_neg h0]]
                exact (algebraMap (TE.F m) K).injective (Classical.choose_spec hq_ex)
              exact (hcinj h1).symm
            have hb_eq : b_arr l_idx = algebraMap (TE.F m) K (βq (Classical.choose hq_ex)) := by
              rw [hq_eq]; simp only [b_arr, dif_neg h0]
            rw [hb_eq]
            have hs_ex : ∃ s' : Fin n,
                ζK ^ (s : ℕ) * algebraMap (TE.F m) K (βq (Classical.choose hq_ex)) =
                  ζK ^ (s' : ℕ) * algebraMap (TE.F m) K (βq (Classical.choose hq_ex)) := ⟨s, rfl⟩
            rw [dif_pos hs_ex]
            have hβ_ne : algebraMap (TE.F m) K (βq (Classical.choose hq_ex)) ≠ 0 :=
              (_root_.map_ne_zero _).mpr (hβq' _).1
            have hs_eq : Classical.choose hs_ex = s := by
              have h1 := mul_right_cancel₀ hβ_ne (Classical.choose_spec hs_ex).symm
              exact Fin.ext (hζK.pow_inj (Classical.choose hs_ex).2 s.2 h1)
            have hl_eq : (⟨(Classical.choose hq_ex).val + 1, by omega⟩ : Fin r) = l_idx := by
              apply Fin.ext; dsimp only; rw [hq_eq]; dsimp only; omega
            rw [hs_eq, hl_eq]
        · intro s1 _ s2 _ h12
          have := mul_right_cancel₀ (hb_on l_idx).1 (Prod.ext_iff.mp h12).2
          exact Fin.ext (hζK.pow_inj s1.2 s2.2 this)
      · intro l1 _ l2 _ hne
        simp only [Finset.disjoint_left, Finset.mem_image]
        rintro _ ⟨s1, _, rfl⟩ ⟨s2, _, h12⟩
        exact hne (hc_inj ((algebraMap (TE.F m) K).injective (Prod.ext_iff.mp h12).1)).symm
    linarith
  -- Represent `G_el` by `W_base ∈ (TE.F m)[X][X]`, then map to `K[X][X]`
  obtain ⟨W_base, hWG, hW0, hWs_base⟩ := S.elem_repr (K := K) hcopAE G_el hG0 hG_int M_tot hG_inf
  have hWW_base : ∀ i, S.n ≤ i → W_base.coeff i = 0 := fun i hi ↦ by
    apply Polynomial.ext; intro a'; rw [coeff_zero]
    by_contra hnz; exact absurd (hWs_base i a' hnz).1 (by omega)
  set WK : K[X][X] := W_base.map (mapRingHom (algebraMap (TE.F m) K))
  have hWK0 : WK ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ (algebraMap (TE.F m) K).injective)).mpr
      hW0
  have hSp_deg : S.p.natDegree = degG (MO Fc ks m) A :=
    (degG_eq (TE.MP m hTmE) A).symm
  have hWKs : ∀ j' a', (WK.coeff j').coeff a' ≠ 0 →
      j' < n ∧ n * a' + degG (MO Fc ks m) A * j' ≤ M_tot := by
    intro j' a' hnz
    have hbase : (W_base.coeff j').coeff a' ≠ 0 := fun h0 ↦ hnz (by simp [WK, h0])
    have := hWs_base j' a' hbase
    rw [show S.n = n from rfl, hSp_deg] at this
    exact this
  have hWKv : ∀ (l_idx : Fin r) (s : Fin n),
      Sup.VanishAtN (S.p.map (algebraMap (TE.F m) K)) n WK
        (algebraMap (TE.F m) K (c_arr l_idx)) (ζK ^ (s : ℕ) * b_arr l_idx) (mult_arr l_idx s) := by
    intro l_idx s
    have hβ_ls_ne : ζK ^ (s : ℕ) * b_arr l_idx ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (hζK.ne_zero hn0.ne')) (hb_on l_idx).1
    have hv_ls : (ζK ^ (s : ℕ) * b_arr l_idx) ^ S.n =
        (S.p.map (algebraMap (TE.F m) K)).eval (algebraMap (TE.F m) K (c_arr l_idx)) := by
      rw [mul_pow, show S.n = n from rfl, ← pow_mul, mul_comm (s : ℕ) n, pow_mul,
        hζK.pow_eq_one, one_pow, one_mul, (hb_on l_idx).2]
    have hord_ge : ((mult_arr l_idx s : ℕ) : ℤ) ≤
        S.ordAt K (S.elemW W_base) (algebraMap (TE.F m) K (c_arr l_idx))
          (ζK ^ (s : ℕ) * b_arr l_idx) := by
      rw [hWG, hord_G _ _ hv_ls]
      by_cases h0 : (l_idx : ℕ) = 0
      · have hc0_eq : algebraMap (TE.F m) K (c_arr l_idx) = 0 := by
          simp only [c_arr, dif_pos h0, map_zero]
        have hb0_eq : b_arr l_idx = b₀ := by simp only [b_arr, dif_pos h0]
        rw [dif_pos hc0_eq, hb0_eq]
        have hs_ex : ∃ s' : Fin n, ζK ^ (s : ℕ) * b₀ = ζK ^ (s' : ℕ) * b₀ := ⟨s, rfl⟩
        rw [dif_pos hs_ex]
        have hs_eq : Classical.choose hs_ex = s := by
          have h1 := mul_right_cancel₀ hb₀_ne (Classical.choose_spec hs_ex).symm
          exact Fin.ext (hζK.pow_inj (Classical.choose hs_ex).2 s.2 h1)
        have hl_eq : (⟨0, by omega⟩ : Fin r) = l_idx := Fin.ext h0.symm
        rw [hs_eq, hl_eq]
      · have hc_nz : algebraMap (TE.F m) K (c_arr l_idx) ≠ 0 := by
          simp only [c_arr, dif_neg h0]
          exact (_root_.map_ne_zero _).mpr (hc0 ⟨(l_idx : ℕ) - 1, by omega⟩)
        rw [dif_neg hc_nz]
        have hq_ex : ∃ q : Fin cs.length,
            algebraMap (TE.F m) K (c_arr l_idx) = algebraMap (TE.F m) K (cq q) :=
          ⟨⟨(l_idx : ℕ) - 1, by omega⟩, by simp only [c_arr, dif_neg h0]⟩
        rw [dif_pos hq_ex]
        have hq_eq : Classical.choose hq_ex = ⟨(l_idx : ℕ) - 1, by omega⟩ := by
          have h1 : cq ⟨(l_idx : ℕ) - 1, by omega⟩ = cq (Classical.choose hq_ex) := by
            rw [← show c_arr l_idx = cq ⟨(l_idx : ℕ) - 1, by omega⟩ by
              simp only [c_arr, dif_neg h0]]
            exact (algebraMap (TE.F m) K).injective (Classical.choose_spec hq_ex)
          exact (hcinj h1).symm
        have hb_eq : b_arr l_idx = algebraMap (TE.F m) K (βq (Classical.choose hq_ex)) := by
          rw [hq_eq]; simp only [b_arr, dif_neg h0]
        rw [hb_eq]
        have hs_ex : ∃ s' : Fin n,
            ζK ^ (s : ℕ) * algebraMap (TE.F m) K (βq (Classical.choose hq_ex)) =
              ζK ^ (s' : ℕ) * algebraMap (TE.F m) K (βq (Classical.choose hq_ex)) := ⟨s, rfl⟩
        rw [dif_pos hs_ex]
        have hβ_ne : algebraMap (TE.F m) K (βq (Classical.choose hq_ex)) ≠ 0 :=
          (_root_.map_ne_zero _).mpr (hβq' _).1
        have hs_eq : Classical.choose hs_ex = s := by
          have h1 := mul_right_cancel₀ hβ_ne (Classical.choose_spec hs_ex).symm
          exact Fin.ext (hζK.pow_inj (Classical.choose hs_ex).2 s.2 h1)
        have hl_eq : (⟨(Classical.choose hq_ex).val + 1, by omega⟩ : Fin r) = l_idx := by
          apply Fin.ext; dsimp only; rw [hq_eq]; dsimp only; omega
        rw [hs_eq, hl_eq]
    exact (S.le_ordAt_iff_vanish W_base hWW_base (by rw [hWG]; exact hG0) _ _ hβ_ls_ne hv_ls
      (mult_arr l_idx s)).mp hord_ge
  -- Extract `SupCertD` and derive contradiction `Mv = 0`!
  unfold kySupD1 at hsup
  dsimp only at hsup
  split at hsup
  · cases hsup
  rename_i p_cert _
  have hcertD := supDChk_sound (TE.MP m hTmE) n w A ((w * degG (MO Fc ks m) A) / n)
    (kxPellTs Fc ks m cs) (kqC Fc ks m cs q1) p_cert.1 p_cert.2 hsup
  have hc_list : List.ofFn c_arr = (kxPellTs Fc ks m cs).map (TE.MP m hTmE).sem := by
    rw [kxPellTs, List.map_cons, List.map_ofFn, (TE.MP m hTmE).sem_zero]
    apply List.ext_getElem
    · simp [r]
    · intro idx _ _
      rw [List.getElem_ofFn]
      cases idx with
      | zero => simp [c_arr]
      | succ k => simp [c_arr, cq]
  set l₀ : Fin r := ⟨q1 + 1, by omega⟩
  have hcl0 : c_arr l₀ = (TE.MP m hTmE).sem (kqC Fc ks m cs q1) := by simp [c_arr, cq, l₀]
  rw [← hc_list, ← hcl0] at hcertD
  have hzero := sup_principal_none hK hn1 hw1 hwn S.p hSp_deg hdegpos hcop hζK c_arr b_arr hc_inj
    hb_on mult_arr WK hWK0 hWKs hWKv l₀ hcertD
  have hl0_nz : (l₀ : ℕ) ≠ 0 := by simp [l₀]
  have hzero' : (Mv : K) * ∑ s : Fin n,
      (kyMult n j M zN gs cs.length f0 ⟨q1 * n + (s : ℕ), mul_add_lt_mul hq1 s.2⟩ : K) *
        ζK ^ ((s : ℕ) * w) = 0 := by
    rw [Finset.mul_sum, ← hzero]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [mult_arr, dif_neg hl0_nz, show (l₀ : ℕ) - 1 = q1 by simp [l₀]]
    rw [Nat.cast_mul]
    ring
  unfold kyCharNZ at hchar
  rw [decide_eq_true_eq] at hchar
  have hchar_psi : algebraMap (TE.F m) K (ψ (kyCharSum Fc m n j M zN gs cs.length f0 q1 w)) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero ψ).mpr hchar)
  unfold kyCharSum at hchar_psi
  rw [dif_pos hq1, dif_pos hn0, map_sum, map_sum] at hchar_psi
  have hsum_same : (∑ s : Fin n,
      (kyMult n j M zN gs cs.length f0 ⟨q1 * n + (s : ℕ), mul_add_lt_mul hq1 s.2⟩ : K) *
        ζK ^ ((s : ℕ) * w)) =
      ∑ x : Fin n, (algebraMap (TE.F m) K) (ψ ((kyMult n j M zN gs cs.length f0
        ⟨q1 * n + (x : ℕ), mul_add_lt_mul hq1 x.2⟩ : NFM Fc m M) *
        ofQ Fc m M zN ^ ((x : ℕ) * w))) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, map_mul, map_natCast, map_natCast, map_pow, map_pow]
    congr 2
    rw [TE.psiNFM_ofQ]
  rw [hsum_same] at hzero'
  have hMv0 : (Mv : K) = 0 := (mul_eq_zero.mp hzero').resolve_right hchar_psi
  exact absurd (Nat.cast_eq_zero.mp hMv0) (by omega)

end MTower

end Curves.MT
