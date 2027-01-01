import RischTragerBronstein.Mixed.RadHom285
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta

/-!
# Elements without a `q`-th root, along a tower (a287)

`Mixed/RadHom285.lean` needs, for a radical `Yᵖ = E` over the formal field `K`, that `E` has no
`p`-th root in `K`. It proves this for one class of radicands (a squarefree polynomial over `ℚ`
in one generator that is transcendental over everything before it, no radical since). Here are
the field-theoretic steps for the other cases, each of the form "no `q`-th root below ⇒ no
`q`-th root above":

* in `K(T)` (`noRoot_ratFunc_eval`, `_lead`, `_deg`): a polynomial `P(T)` over `K` has no `q`-th
  root if a value `P(r)`, `r ∈ K`, has none in `K`, or its leading coefficient has none, or `q`
  does not divide its degree; a quotient `N/D` is treated through `N·D^(q−1)`
  (`NoRoot.of_mul_pow`);
* in `K[Y]/(Yᵖ − E)` (`noRoot_adjoin_coprime`): an element of `K` without `q`-th root in `K`
  has none above when `q` is prime to `p` (the norm);
* in `K[Y]/(Y² − E)` (`noRoot_adjoin_two`): an element `a` of `K` has no square root above when
  neither `a` nor `a·E` has one in `K`; (`noRoot_adjoin_norm`): `u + vY` has no `q`-th root
  above when its norm `u² − v²E` has none in `K`;
* in `K[Y]/(Yⁿ − E)` (`noRoot_adjoin_lin`): `u + vY`, `v ≠ 0`, has no `q`-th root above when
  its norm `uⁿ − (−v)ⁿE` has none in `K` (a change of generator and the norm of a generator);
* in `ℚ` (`ratNoRoot_spec`): a negative number has no root of even degree; `n/d` in lowest
  terms has no `q`-th root when `|n|` or `d` lies strictly between two consecutive `q`-th
  powers.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace GenAnti

section Gen

variable {K : Type*} [Field K]

lemma NoRoot.ne_zero {q : ℕ} (hq : 0 < q) {a : K} (h : NoRoot K q a) : a ≠ 0 := fun h0 ↦
  h 0 (by rw [h0, zero_pow hq.ne'])

/-- `n/d` has no `q`-th root when `n·d^(q−1)` has none. -/
lemma NoRoot.of_mul_pow {q : ℕ} (hq : 0 < q) {n d : K} (hd : d ≠ 0)
    (h : NoRoot K q (n * d ^ (q - 1))) : NoRoot K q (n / d) := by
  intro s hs
  refine h (s * d) ?_
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rw [mul_pow, hs, Nat.add_sub_cancel, pow_succ]
  field_simp

/-- A value of the polynomial without `q`-th root. -/
lemma noRoot_ratFunc_eval {q : ℕ} (hq : 0 < q) (P : K[X]) (r : K) (h : NoRoot K q (P.eval r)) :
    NoRoot (RatFunc K) q (algebraMap K[X] (RatFunc K) P) := by
  intro s hs
  obtain ⟨R, hR⟩ := ratFunc_root_poly hq P s hs
  exact h (R.eval r) (by rw [← eval_pow, hR])

/-- The leading coefficient without `q`-th root. -/
lemma noRoot_ratFunc_lead {q : ℕ} (hq : 0 < q) (P : K[X]) (h : NoRoot K q P.leadingCoeff) :
    NoRoot (RatFunc K) q (algebraMap K[X] (RatFunc K) P) := by
  intro s hs
  obtain ⟨R, hR⟩ := ratFunc_root_poly hq P s hs
  exact h R.leadingCoeff (by rw [← leadingCoeff_pow, hR])

/-- A degree that `q` does not divide. -/
lemma noRoot_ratFunc_deg {q : ℕ} (hq : 0 < q) (P : K[X]) (h : ¬ q ∣ P.natDegree) :
    NoRoot (RatFunc K) q (algebraMap K[X] (RatFunc K) P) := by
  intro s hs
  obtain ⟨R, hR⟩ := ratFunc_root_poly hq P s hs
  exact h ⟨R.natDegree, by rw [← hR, natDegree_pow]⟩

/-- `a^p` a `q`-th power, `p` and `q` coprime: `a` is a `q`-th power. -/
lemma root_of_pow_coprime {p q : ℕ} (hq : q ≠ 0) (hpq : Nat.Coprime p q) {a n : K}
    (h : n ^ q = a ^ p) : ∃ b : K, b ^ q = a := by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, zero_pow hq]⟩
  have hn : n ≠ 0 := fun hn ↦ by
    rw [hn, zero_pow hq] at h
    exact pow_ne_zero p ha h.symm
  have hb : (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q = 1 := by
    have := Nat.gcd_eq_gcd_ab p q
    rw [hpq] at this
    exact_mod_cast this.symm
  refine ⟨n ^ Nat.gcdA p q * a ^ Nat.gcdB p q, ?_⟩
  have e1 : (n ^ Nat.gcdA p q) ^ q = a ^ ((p : ℤ) * Nat.gcdA p q) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, ← zpow_natCast,
      ← zpow_mul]
  have e2 : (a ^ Nat.gcdB p q) ^ q = a ^ ((q : ℤ) * Nat.gcdB p q) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  rw [mul_pow, e1, e2, ← zpow_add₀ ha, hb, zpow_one]

end Gen

/-! ### A radical extension -/

section Adjoin

variable {K : Type*} [Field K]

/-- An element of `K` without `q`-th root in `K` has none in `K[Y]/(G)`, `G` irreducible of
degree prime to `q` (the norm). -/
lemma noRoot_adjoin_coprime {G : K[X]} [Fact (Irreducible G)] {q : ℕ} (hq : q ≠ 0)
    (hpq : Nat.Coprime G.natDegree q) {a : K} (h : NoRoot K q a) :
    NoRoot (AdjoinRoot G) q (algebraMap K (AdjoinRoot G) a) := by
  intro b hb
  have hG : G ≠ 0 := (Fact.out : Irreducible G).ne_zero
  have : FiniteDimensional K (AdjoinRoot G) := (AdjoinRoot.powerBasis hG).finite
  have hfr : Module.finrank K (AdjoinRoot G) = G.natDegree := by
    rw [(AdjoinRoot.powerBasis hG).finrank, AdjoinRoot.powerBasis_dim]
  have h1 : (Algebra.norm K b) ^ q = a ^ G.natDegree := by
    rw [← map_pow, hb, Algebra.norm_algebraMap, hfr]
  obtain ⟨c, hc⟩ := root_of_pow_coprime hq hpq h1
  exact h c hc

/-- **The norm of `u + vY` over a radical of any degree**: in `K[Y]/(Yⁿ − E)` the element
`u + vY`, `v ≠ 0`, is a root of `(X − u)ⁿ − vⁿE`, so its norm is `uⁿ − (−v)ⁿE`; when that has no
`q`-th root in `K`, `u + vY` has none above. -/
lemma noRoot_adjoin_lin {G : K[X]} [Fact (Irreducible G)] {E : K} {n : ℕ} (hn : 0 < n)
    (hG : G = X ^ n - C E) {q : ℕ} {u v : K} (hv : v ≠ 0)
    (h : NoRoot K q (u ^ n - (-v) ^ n * E)) :
    NoRoot (AdjoinRoot G) q (algebraMap K (AdjoinRoot G) u +
      algebraMap K (AdjoinRoot G) v * AdjoinRoot.root G) := by
  intro b hb
  have h1 : ((X - C u) ^ n : K[X]).Monic := (monic_X_sub_C u).pow n
  have hd : (C (v ^ n * E) : K[X]).natDegree < ((X - C u) ^ n : K[X]).natDegree := by
    rw [natDegree_C, natDegree_pow, natDegree_X_sub_C, mul_one]
    exact hn
  obtain ⟨G', hG'⟩ : ∃ G' : K[X], G' = (X - C u) ^ n - C (v ^ n * E) := ⟨_, rfl⟩
  have hmon : G'.Monic := by
    rw [hG']
    exact h1.sub_of_left (degree_lt_degree hd)
  have hdeg : G'.natDegree = n := by
    rw [hG', natDegree_sub_eq_left_of_natDegree_lt hd, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hc0 : G'.coeff 0 = (-u) ^ n - v ^ n * E := by
    rw [hG', coeff_zero_eq_eval_zero]
    simp
  have hne : G' ≠ 0 := hmon.ne_zero
  have hρ : (AdjoinRoot.root G' - algebraMap K (AdjoinRoot G') u) ^ n =
      algebraMap K (AdjoinRoot G') (v ^ n * E) := by
    have h0 := AdjoinRoot.eval₂_root G'
    rw [congrArg (eval₂ (AdjoinRoot.of G') (AdjoinRoot.root G')) hG'] at h0
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0
    rw [AdjoinRoot.algebraMap_eq]
    exact sub_eq_zero.mp h0
  obtain ⟨y, hyd⟩ : ∃ y : AdjoinRoot G', y = algebraMap K (AdjoinRoot G') v⁻¹ *
      (AdjoinRoot.root G' - algebraMap K (AdjoinRoot G') u) := ⟨_, rfl⟩
  have hy : G.eval₂ (algebraMap K (AdjoinRoot G')) y = 0 := by
    rw [congrArg (eval₂ (algebraMap K (AdjoinRoot G')) y) hG, eval₂_sub, eval₂_pow, eval₂_X,
      eval₂_C, hyd, mul_pow, hρ, ← map_pow, ← map_mul, sub_eq_zero]
    congr 1
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hv, one_pow, one_mul]
  let φ : AdjoinRoot G →+* AdjoinRoot G' :=
    AdjoinRoot.lift (algebraMap K (AdjoinRoot G')) y hy
  have hφa : ∀ a : K, φ (algebraMap K (AdjoinRoot G) a) = algebraMap K (AdjoinRoot G') a :=
    fun a ↦ by
      rw [AdjoinRoot.algebraMap_eq]
      exact AdjoinRoot.lift_of hy
  have hφY : φ (AdjoinRoot.root G) = y := AdjoinRoot.lift_root hy
  have h2 := congrArg φ hb
  simp only [map_pow, map_add, map_mul, hφa, hφY] at h2
  have h3 : algebraMap K (AdjoinRoot G') u + algebraMap K (AdjoinRoot G') v * y =
      AdjoinRoot.root G' := by
    rw [hyd, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hv, map_one, one_mul]
    ring
  rw [h3] at h2
  have h4 := congrArg (Algebra.norm K) h2
  rw [map_pow] at h4
  have h5 : Algebra.norm K (AdjoinRoot.root G') = (-1) ^ n * G'.coeff 0 := by
    have h6 := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis hne)
    rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.powerBasis_dim, AdjoinRoot.minpoly_root hne, hdeg,
      hmon.leadingCoeff] at h6
    simpa using h6
  refine h (Algebra.norm K (φ b)) ?_
  have e1 : (-1 : K) ^ n * (-u) ^ n = u ^ n := by
    rw [← mul_pow]
    simp
  have e2 : (-1 : K) ^ n * v ^ n = (-v) ^ n := by
    rw [← mul_pow]
    simp
  rw [h4, h5, hc0, mul_sub, e1, ← mul_assoc, e2]

variable [CharZero K]

/-- Every element of `K[Y]/(Y² − E)` is `c + dY`. -/
lemma adjoin_two_rep {G : K[X]} {E : K} (hG : G = X ^ 2 - C E) (b : AdjoinRoot G) :
    ∃ c d : K, b = algebraMap K (AdjoinRoot G) c +
      algebraMap K (AdjoinRoot G) d * AdjoinRoot.root G := by
  have hm : G.Monic := by
    rw [hG]
    exact monic_X_pow_sub_C E (by norm_num)
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective b
  have hdeg : (P %ₘ G).natDegree < 2 := by
    have h2 : G.natDegree = 2 := by
      rw [hG]
      exact natDegree_X_pow_sub_C
    have hne : G ≠ 1 := fun h ↦ by
      rw [h, natDegree_one] at h2
      omega
    have := natDegree_modByMonic_lt P hm hne
    omega
  have hP : AdjoinRoot.mk G P = AdjoinRoot.mk G (P %ₘ G) := by
    rw [AdjoinRoot.mk_eq_mk]
    refine ⟨P /ₘ G, ?_⟩
    have := modByMonic_add_div P G
    linear_combination -this
  refine ⟨(P %ₘ G).coeff 0, (P %ₘ G).coeff 1, ?_⟩
  rw [hP]
  conv_lhs => rw [(P %ₘ G).as_sum_range' 2 hdeg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
    map_add, map_mul, AdjoinRoot.mk_X, ← C_mul_X_pow_eq_monomial, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]

/-- `Y² = E` in `K[Y]/(Y² − E)`. -/
lemma adjoin_two_sq {G : K[X]} {E : K} (hG : G = X ^ 2 - C E) :
    AdjoinRoot.root G ^ 2 = algebraMap K (AdjoinRoot G) E := by
  have h : AdjoinRoot.mk G (X ^ 2 - C E) = 0 := by
    rw [← hG]
    exact AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  rw [AdjoinRoot.algebraMap_eq]
  exact h

/-- `c + dY = 0` only for `c = d = 0`. -/
lemma adjoin_two_zero {G : K[X]} {E : K} (hG : G = X ^ 2 - C E) {c d : K}
    (h : algebraMap K (AdjoinRoot G) c +
      algebraMap K (AdjoinRoot G) d * AdjoinRoot.root G = 0) : c = 0 ∧ d = 0 := by
  have h2 : G.natDegree = 2 := by
    rw [hG]
    exact natDegree_X_pow_sub_C
  have h' : AdjoinRoot.mk G (C c + C d * X) = 0 := by
    rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C,
      ← AdjoinRoot.algebraMap_eq]
    exact h
  rw [AdjoinRoot.mk_eq_zero] at h'
  have h0 : C c + C d * X = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt h' (by
    rw [h2]
    refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
    rw [natDegree_C]
    have := (natDegree_C_mul_le d (X : K[X])).trans natDegree_X_le
    omega)
  have hc := congrArg (fun P : K[X] ↦ P.coeff 0) h0
  have hd := congrArg (fun P : K[X] ↦ P.coeff 1) h0
  simp at hc hd
  exact ⟨hc, hd⟩

/-- **An element of `K` in `K[Y]/(Y² − E)`**: no square root above when neither `a` nor `a·E`
has one in `K`. -/
lemma noRoot_adjoin_two {G : K[X]} [Fact (Irreducible G)] {E : K} (hG : G = X ^ 2 - C E)
    {a : K} (h1 : NoRoot K 2 a) (h2 : NoRoot K 2 (a * E)) :
    NoRoot (AdjoinRoot G) 2 (algebraMap K (AdjoinRoot G) a) := by
  intro b hb
  obtain ⟨c, d, rfl⟩ := adjoin_two_rep hG b
  have hY := adjoin_two_sq hG
  have e : algebraMap K (AdjoinRoot G) (c ^ 2 + d ^ 2 * E - a) +
      algebraMap K (AdjoinRoot G) (2 * c * d) * AdjoinRoot.root G = 0 := by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    linear_combination hb - (algebraMap K (AdjoinRoot G) d) ^ 2 * hY
  obtain ⟨e1, e2⟩ := adjoin_two_zero hG e
  have hcd : c = 0 ∨ d = 0 := by
    rcases mul_eq_zero.mp e2 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h two_ne_zero
      · exact Or.inl h
    · exact Or.inr h
  rcases hcd with rfl | rfl
  · refine h2 (d * E) ?_
    linear_combination E * e1
  · refine h1 c ?_
    linear_combination e1

/-- **The norm**: `u + vY` has no `q`-th root in `K[Y]/(Y² − E)` when `u² − v²E` has none in
`K`. -/
lemma noRoot_adjoin_norm {G : K[X]} [Fact (Irreducible G)] {E : K} (hG : G = X ^ 2 - C E)
    {q : ℕ} {u v : K} (h : NoRoot K q (u ^ 2 - v ^ 2 * E)) :
    NoRoot (AdjoinRoot G) q (algebraMap K (AdjoinRoot G) u +
      algebraMap K (AdjoinRoot G) v * AdjoinRoot.root G) := by
  intro b hb
  have hY := adjoin_two_sq hG
  have hroot : G.eval₂ (algebraMap K (AdjoinRoot G)) (-AdjoinRoot.root G) = 0 := by
    rw [congrArg (eval₂ (algebraMap K (AdjoinRoot G)) (-AdjoinRoot.root G)) hG, eval₂_sub,
      eval₂_pow, eval₂_X, eval₂_C, neg_sq, hY, sub_self]
  let σ : AdjoinRoot G →+* AdjoinRoot G :=
    AdjoinRoot.lift (algebraMap K (AdjoinRoot G)) (-AdjoinRoot.root G) hroot
  have hσa : ∀ a : K, σ (algebraMap K (AdjoinRoot G) a) = algebraMap K (AdjoinRoot G) a :=
    fun a ↦ by
      rw [AdjoinRoot.algebraMap_eq]
      exact AdjoinRoot.lift_of hroot
  have hσY : σ (AdjoinRoot.root G) = -AdjoinRoot.root G := AdjoinRoot.lift_root hroot
  obtain ⟨c, d, rfl⟩ := adjoin_two_rep hG b
  have h1 := congrArg σ hb
  simp only [map_pow, map_add, map_mul, hσa, hσY] at h1
  have h2 : (algebraMap K (AdjoinRoot G) (c ^ 2 - d ^ 2 * E)) ^ q =
      algebraMap K (AdjoinRoot G) (u ^ 2 - v ^ 2 * E) := by
    have e1 : algebraMap K (AdjoinRoot G) (c ^ 2 - d ^ 2 * E) =
        (algebraMap K (AdjoinRoot G) c + algebraMap K (AdjoinRoot G) d * AdjoinRoot.root G) *
          (algebraMap K (AdjoinRoot G) c +
            algebraMap K (AdjoinRoot G) d * -AdjoinRoot.root G) := by
      simp only [map_sub, map_mul, map_pow]
      linear_combination (algebraMap K (AdjoinRoot G) d) ^ 2 * hY
    have e2 : algebraMap K (AdjoinRoot G) (u ^ 2 - v ^ 2 * E) =
        (algebraMap K (AdjoinRoot G) u + algebraMap K (AdjoinRoot G) v * AdjoinRoot.root G) *
          (algebraMap K (AdjoinRoot G) u +
            algebraMap K (AdjoinRoot G) v * -AdjoinRoot.root G) := by
      simp only [map_sub, map_mul, map_pow]
      linear_combination (algebraMap K (AdjoinRoot G) v) ^ 2 * hY
    rw [e1, e2, mul_pow, hb, h1]
  rw [← map_pow] at h2
  exact h (c ^ 2 - d ^ 2 * E) ((algebraMap K (AdjoinRoot G)).injective h2)

end Adjoin

/-! ### Degree four -/

/-- **`X⁴ − a` is irreducible when neither `a` nor `−a` is a square** (a factor of degree one
gives a fourth root of `a`; two factors `X² ± bX + c`, `X² ∓ bX + c′` give `a = c²` when
`b = 0` and `−a = c²` otherwise). -/
theorem X_pow_four_sub_C_irreducible {K : Type*} [Field K] {a : K} (h1 : NoRoot K 2 a)
    (h2 : NoRoot K 2 (-a)) : Irreducible (X ^ 4 - C a : K[X]) := by
  have hm : (X ^ 4 - C a : K[X]).Monic := monic_X_pow_sub_C a (by norm_num)
  have hd : (X ^ 4 - C a : K[X]).natDegree = 4 := natDegree_X_pow_sub_C
  rw [hm.irreducible_iff_natDegree']
  refine ⟨fun h ↦ ?_, fun f g hf hg hfg hmem ↦ ?_⟩
  · have := congrArg natDegree h
    rw [hd, natDegree_one] at this
    omega
  · rw [hd] at hmem
    simp only [Finset.mem_Ioc] at hmem
    have hfd : f.natDegree + g.natDegree = 4 := by rw [← hf.natDegree_mul hg, hfg, hd]
    rcases (by omega : g.natDegree = 1 ∨ g.natDegree = 2) with h | h
    · have hg1 : g = X + C (g.coeff 0) := hg.eq_X_add_C h
      have hr : (X ^ 4 - C a : K[X]).eval (-(g.coeff 0)) = 0 := by
        rw [← hfg, eval_mul, hg1]
        simp
      simp only [eval_sub, eval_pow, eval_X, eval_C] at hr
      exact h1 (g.coeff 0 ^ 2) (by linear_combination hr)
    · have hf2 : f.natDegree = 2 := by omega
      have ef : f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
        have := eq_quadratic_of_degree_le_two (p := f) (by
          rw [degree_eq_natDegree hf.ne_zero, hf2]
          rfl)
        have hl : f.coeff 2 = 1 := by
          have := hf.leadingCoeff
          rwa [leadingCoeff, hf2] at this
        rw [hl, C_1, one_mul] at this
        exact this
      have eg : g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
        have := eq_quadratic_of_degree_le_two (p := g) (by
          rw [degree_eq_natDegree hg.ne_zero, h]
          rfl)
        have hl : g.coeff 2 = 1 := by
          have := hg.leadingCoeff
          rwa [leadingCoeff, h] at this
        rw [hl, C_1, one_mul] at this
        exact this
      obtain ⟨b, hb⟩ : ∃ b, b = f.coeff 1 := ⟨_, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c, c = f.coeff 0 := ⟨_, rfl⟩
      obtain ⟨b', hb'⟩ : ∃ b', b' = g.coeff 1 := ⟨_, rfl⟩
      obtain ⟨c', hc'⟩ : ∃ c', c' = g.coeff 0 := ⟨_, rfl⟩
      rw [← hb, ← hc] at ef
      rw [← hb', ← hc'] at eg
      have hexp : X ^ 4 + C (b + b') * X ^ 3 + C (c + c' + b * b') * X ^ 2 +
          C (b * c' + b' * c) * X ^ 1 + C (c * c') = (X ^ 4 - C a : K[X]) := by
        rw [← hfg, ef, eg]
        simp only [C_add, C_mul]
        ring
      have e3 := congrArg (fun p : K[X] ↦ p.coeff 3) hexp
      have e2 := congrArg (fun p : K[X] ↦ p.coeff 2) hexp
      have e1 := congrArg (fun p : K[X] ↦ p.coeff 1) hexp
      have e0 := congrArg (fun p : K[X] ↦ p.coeff 0) hexp
      simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_X_pow, coeff_C] at e3 e2 e1 e0
      norm_num at e3 e2 e1 e0
      have hbb : b' = -b := by linear_combination e3
      subst hbb
      have hz : b * (c' - c) = 0 := by linear_combination e1
      rcases mul_eq_zero.mp hz with hb0 | hcc
      · refine h1 c ?_
        have : c' = -c := by
          rw [hb0] at e2
          linear_combination e2
        rw [this] at e0
        linear_combination -e0
      · refine h2 c ?_
        have : c' = c := by linear_combination hcc
        rw [this] at e0
        linear_combination e0

/-! ### Rational numbers -/

/-- A lower bound of the `q`-th root by bisection (not trusted: `natNoRoot` tests its value). -/
def rootBin (q n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else if ((lo + hi) / 2) ^ q ≤ n then rootBin q n f ((lo + hi) / 2) hi
    else rootBin q n f lo ((lo + hi) / 2)

/-- `n` lies strictly between two consecutive `q`-th powers. -/
def natNoRoot (q n : ℕ) : Bool :=
  decide (rootBin q n (n.log2 + 2) 0 (n + 1) ^ q < n) &&
    decide (n < (rootBin q n (n.log2 + 2) 0 (n + 1) + 1) ^ q)

lemma natNoRoot_spec {q n : ℕ} (h : natNoRoot q n = true) (m : ℕ) : m ^ q ≠ n := by
  simp only [natNoRoot, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  intro hm
  by_cases hle : m ≤ rootBin q n (n.log2 + 2) 0 (n + 1)
  · have := Nat.pow_le_pow_left hle q
    omega
  · have := Nat.pow_le_pow_left (show rootBin q n (n.log2 + 2) 0 (n + 1) + 1 ≤ m by omega) q
    omega

/-- **A rational number without `q`-th root**: negative with `q` even, or a numerator or a
denominator that is not a `q`-th power. -/
def ratNoRoot (q : ℕ) (c : ℚ) : Bool :=
  (decide (c < 0) && decide (q % 2 = 0)) || natNoRoot q c.num.natAbs || natNoRoot q c.den

lemma ratNoRoot_spec {q : ℕ} {c : ℚ} (h : ratNoRoot q c = true) : NoRoot ℚ q c := by
  intro b hb
  simp only [ratNoRoot, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨h1, h2⟩ | h) | h
  · have he : Even q := Nat.even_iff.mpr h2
    have := he.pow_nonneg b
    rw [hb] at this
    exact absurd h1 (not_lt.mpr this)
  · refine natNoRoot_spec h b.num.natAbs ?_
    rw [← hb, Rat.num_pow, Int.natAbs_pow]
  · refine natNoRoot_spec h b.den ?_
    rw [← hb, Rat.den_pow]

end GenAnti
