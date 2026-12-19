import RischTragerBronstein.Mixed.EigRes
import RischTragerBronstein.Liouville.Strong
import RischTragerBronstein.Elementary.CommonExt

/-!
# The eigenfunction theorem on `yⁿ = G(x)`, `G` with multiplicities (a181)

For the data `EigCurve.Hyp n G P Θ fs` (`Mixed/EigCurve.lean`: `y′/y = Θ/P`, the character of `y`
faithful, `n ∤ deg G`) and `k ≥ 1`:

* `exists_Q`: if `B y/Pᵏ = v′` with `v ∈ C⟮x⟯⟮y⟯`, then `B/Pᵏ = Q′ + (Θ/P) Q` for some
  `Q ∈ C⟮x⟯` (the `y`-coordinate of `v`; the powers of `y` are independent, `EigCurve.li`);
* `exists_poly_sol`: then `P S′ + (Θ − (k−1) P′) S = B` has a polynomial solution over the
  algebraic closure of the constants (`EigPoly.den_dvd`);
* **`eig_decides`**: `∫ B y / Pᵏ dx` is elementary **iff** the remainder `Rem` of a reduction
  `B = P S′ + (Θ − (k−1)P′) S + Rem`, `deg Rem < deg P − 1`, vanishes; then the integral is
  `S y / Pᵏ⁻¹`. The reduction `(S, Rem)` is not trusted: any pair with the identity and the
  degree bound decides.

So for `n > 2` (and `n = 2`) an integrand `R(x) y` in the eigenspace of a faithful character,
without residues, is elementary iff it is the derivative of some `Q(x) y`: no logarithm can
appear, no torsion question, for any `gcd(n, deg G)` with `n ∤ deg G` and any multiplicities.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial Differential IntermediateField

namespace EigCurve

section L

variable {Cc L : Type*} [Field Cc] [CharZero Cc] [Field L] [CharZero L] [Algebra Cc L]
variable [Differential Cc] [Differential L] [DifferentialAlgebra Cc L]
variable {n : ℕ} {G P Θ : Cc[X]} {fs : List (Cc[X] × ℕ)}

/-- **The `y`-coordinate of an antiderivative** solves the Risch equation in `C⟮x⟯`. -/
theorem exists_Q (h : Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) (x y : L) (hx : x′ = 1)
    (hy : y ^ n = aeval x G) (B : Cc[X]) (k : ℕ) (v : L) (hv : v ∈ Cc⟮x⟯⟮y⟯)
    (hex : aeval x B * y / aeval x P ^ k = v′) :
    ∃ Q ∈ Cc⟮x⟯, Q′ + aeval x Θ / aeval x P * Q = aeval x B / aeval x P ^ k := by
  classical
  set S := curve h hC x y hx hy with hS
  have hN : S.F.natDegree = n := natDegree_X_pow_sub_C
  have hcl : DerivClosed Cc⟮x⟯ := derivClosed_adjoin_simple x 1 (by rw [hx, map_one])
  set η : L := aeval x Θ / aeval x P with hη
  have hηm : η ∈ Cc⟮x⟯ := div_mem (aeval_mem_adj x Θ) (aeval_mem_adj x P)
  set R : L := aeval x B / aeval x P ^ k with hR
  have hRm : R ∈ Cc⟮x⟯ := div_mem (aeval_mem_adj x B) (pow_mem (aeval_mem_adj x P) k)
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
    simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      AdjoinSimple.coe_gen] at h1
    rw [← hN, ← Fin.sum_univ_eq_sum_range (fun i ↦ a i * y ^ i)]
    refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [ha, dif_pos i.2]
    rfl
  -- differentiate
  have hv' : v′ = ∑ i ∈ Finset.range n, ((a i)′ + (i : L) * η * a i) * y ^ i := by
    rw [hvsum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ deriv_term h hC hx hy (a i) i
  have h1n : 1 ∈ Finset.range n := Finset.mem_range.mpr (by have := h.hn; omega)
  have hRy : R * y = ∑ i ∈ Finset.range n, (if i = 1 then R else 0) * y ^ i := by
    rw [Finset.sum_eq_single 1 (fun j _ hj ↦ by rw [if_neg hj, zero_mul])
      (fun hn ↦ absurd h1n hn), if_pos rfl, pow_one]
  have hsum : ∑ i ∈ Finset.range n,
      ((a i)′ + (i : L) * η * a i - (if i = 1 then R else 0)) * y ^ i = 0 := by
    have e : aeval x B * y / aeval x P ^ k = R * y := by rw [hR]; ring
    have hex' : ∑ i ∈ Finset.range n, ((a i)′ + (i : L) * η * a i) * y ^ i -
        ∑ i ∈ Finset.range n, (if i = 1 then R else 0) * y ^ i = 0 := by
      rw [← hv', ← hRy, ← e, hex, sub_self]
    rw [← Finset.sum_sub_distrib] at hex'
    exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans hex'
  have hz := li h hC hx hy (Finset.range n)
    (fun i ↦ (a i)′ + (i : L) * η * a i - (if i = 1 then R else 0))
    (fun i hi ↦ Finset.mem_range.mp hi)
    (fun i ↦ sub_mem (add_mem (hcl _ (ham i)) (mul_mem (mul_mem (IntermediateField.natCast_mem _ _) hηm) (ham i)))
      (by split_ifs; exacts [hRm, zero_mem _])) hsum 1 h1n
  refine ⟨a 1, ham 1, ?_⟩
  simp only [if_pos, Nat.cast_one, one_mul] at hz
  linear_combination hz

/-- **A rational solution gives a polynomial solution** of the reduced equation. -/
theorem exists_poly_sol (h : Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) (x : L) (hx : x′ = 1)
    (B : Cc[X]) (k : ℕ) (hk : 1 ≤ k) (Q : L) (hQm : Q ∈ Cc⟮x⟯)
    (hQ : Q′ + aeval x Θ / aeval x P * Q = aeval x B / aeval x P ^ k) :
    ∃ S₁ : (AlgebraicClosure Cc)[X],
      P.map (algebraMap Cc (AlgebraicClosure Cc)) * derivative S₁ +
        (Θ.map (algebraMap Cc (AlgebraicClosure Cc)) - C ((k : AlgebraicClosure Cc) - 1) *
          derivative (P.map (algebraMap Cc (AlgebraicClosure Cc)))) * S₁ =
      B.map (algebraMap Cc (AlgebraicClosure Cc)) := by
  have htr : Transcendental Cc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hinj := transcendental_iff_injective.mp htr
  have hPx : aeval x P ≠ 0 := aeval_ne_zero_of_tr x htr h.hsq.ne_zero
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨U, V, rfl⟩ := (mem_adjoin_simple_iff Cc Q).mp hQm
  set φ := algebraMap Cc (AlgebraicClosure Cc) with hφ
  by_cases hQ0 : aeval x U / aeval x V = 0
  · -- `Q = 0`, hence `B = 0`
    rw [hQ0, map_zero, mul_zero, add_zero] at hQ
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
      aeval x B / aeval x P ^ (k + 1) - aeval x Θ / aeval x P * (aeval x U / aeval x V) := by
    linear_combination hQ
  have hpoly : aeval x (P ^ (k + 1) * (derivative U * V - U * derivative V) +
      Θ * U * V * P ^ k - B * V ^ 2) = 0 := by
    simp only [map_sub, map_add, map_mul, map_pow]
    rw [← hd, hQ']
    field_simp
    ring
  have hpoly' := sub_eq_zero.mp (hinj (hpoly.trans (map_zero _).symm))
  have hK := h.map φ
  have hUK : U.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hU
  have hVK : V.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hV
  have hPK : P.map φ ≠ 0 := hK.hsq.ne_zero
  have hI : (P.map φ) ^ (k + 1) * (derivative (U.map φ) * V.map φ -
      U.map φ * derivative (V.map φ)) + Θ.map φ * U.map φ * V.map φ * (P.map φ) ^ (k + 1 - 1) =
      B.map φ * (V.map φ) ^ 2 := by
    have := congrArg (Polynomial.map φ) hpoly'
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      ← derivative_map] at this
    rw [Nat.add_sub_cancel]
    exact this
  obtain ⟨S₁, hS₁⟩ := EigPoly.den_dvd (P.map φ) (Θ.map φ) (B.map φ) (U.map φ) (V.map φ) (k + 1)
    (by omega) hK.hsq hUK hVK (fun a ha z ↦ hK.nonint ha z) hI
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
      (P.map φ * derivative S₁ + (Θ.map φ - C (k : AlgebraicClosure Cc) *
        derivative (P.map φ)) * S₁ - B.map φ) = 0 := by
    linear_combination (-(V.map φ * (P.map φ) ^ k * (P.map φ) ^ 2)) * hD1 +
      (-(V.map φ * (P.map φ) ^ k * P.map φ * (Θ.map φ - C (k : AlgebraicClosure Cc) *
        derivative (P.map φ)) - derivative (V.map φ) * (P.map φ) ^ k * (P.map φ) ^ 2)) * hS₁ +
      (V.map φ * (P.map φ) ^ k * P.map φ * U.map φ) * hpp + ((P.map φ) ^ k * P.map φ) * hI
  have hne : (V.map φ) ^ 2 * (P.map φ) ^ k * P.map φ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hVK) (pow_ne_zero _ hPK)) hPK
  have := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hne)
  rw [← this]
  push_cast
  ring

end L

universe u

/-- **The eigenfunction theorem, as a decision**: on `yⁿ = G(x)` with the data `Hyp`,
`∫ B y / Pᵏ dx` is elementary iff the reduced remainder vanishes. -/
theorem eig_decides {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) {n : ℕ} {G P Θ : ℚ[X]}
    {fs : List (ℚ[X] × ℕ)} (h : Hyp n G P Θ fs) (hy : y ^ n = aeval x G)
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (B S Rem : ℚ[X]) (k : ℕ) (hk : 1 ≤ k)
    (hd : 1 ≤ P.natDegree)
    (hΘk : (Θ - C ((k : ℚ) - 1) * derivative P).natDegree ≤ P.natDegree - 1)
    (hlead : ∀ s : ℕ, (s : ℚ) * P.leadingCoeff +
      (Θ - C ((k : ℚ) - 1) * derivative P).coeff (P.natDegree - 1) ≠ 0)
    (hred : B = P * derivative S + (Θ - C ((k : ℚ) - 1) * derivative P) * S + Rem)
    (hRem : Rem = 0 ∨ Rem.natDegree + 2 ≤ P.natDegree) :
    HasElementaryIntegral (aeval x B * y / aeval x P ^ k) ↔ Rem = 0 := by
  classical
  constructor
  · intro hel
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
            simp only [Set.mem_setOf_eq, map_mul] at ha hb ⊢; exact mul_mem ha hb
          one_mem' := by simp only [Set.mem_setOf_eq, map_one]; exact one_mem _
          add_mem' := fun {a b} ha hb ↦ by
            simp only [Set.mem_setOf_eq, map_add] at ha hb ⊢; exact add_mem ha hb
          zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]; exact zero_mem _
          algebraMap_mem' := fun c ↦ by
            simp only [Set.mem_setOf_eq]
            rw [← hφL]
            exact IntermediateField.algebraMap_mem _ _
          inv_mem' := fun a ha ↦ by
            simp only [Set.mem_setOf_eq, map_inv₀] at ha ⊢; exact inv_mem ha }
      have hle : Kc⟮x⟯ ≤ T := by
        rw [adjoin_simple_le_iff]
        exact mem_adjoin_simple_self Cc (jE x)
      exact fun w hw ↦ hle hw
    have hEs : ∀ e : E, jE e ∈ Cc⟮jE x⟯⟮jE y⟯ := by
      let T : IntermediateField Kc⟮x⟯ E :=
        { carrier := {w | jE w ∈ Cc⟮jE x⟯⟮jE y⟯}
          mul_mem' := fun {a b} ha hb ↦ by
            simp only [Set.mem_setOf_eq, map_mul] at ha hb ⊢; exact mul_mem ha hb
          one_mem' := by simp only [Set.mem_setOf_eq, map_one]; exact one_mem _
          add_mem' := fun {a b} ha hb ↦ by
            simp only [Set.mem_setOf_eq, map_add] at ha hb ⊢; exact add_mem ha hb
          zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]; exact zero_mem _
          algebraMap_mem' := fun c ↦ by
            simp only [Set.mem_setOf_eq]
            exact IntermediateField.algebraMap_mem (Cc⟮jE x⟯⟮jE y⟯)
              (⟨jE c, hKx c c.2⟩ : Cc⟮jE x⟯)
          inv_mem' := fun a ha ↦ by
            simp only [Set.mem_setOf_eq, map_inv₀] at ha ⊢; exact inv_mem ha }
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
    have heq' : aeval (jE x) (B.map ψ) * jE y / aeval (jE x) (P.map ψ) ^ k =
        v′ + ∑ i ∈ sL, cL i * logDeriv (u i) := by
      rw [hae, hae, add_comm, ← heq]
      simp only [map_div₀, map_mul, map_pow, hjdef]
    have hex := eig_second_kind hH hCc (jE x) (jE y) hxL hyL hconst (B.map ψ) k v (hcf v hv) sL
      cL u (fun i hi ↦ (hdata i hi).1) (fun i hi ↦ ⟨(hdata i hi).2.2, hcf _ (hdata i hi).2.1⟩)
      heq'
    obtain ⟨Q, hQm, hQ⟩ := exists_Q hH hCc (jE x) (jE y) hxL hyL (B.map ψ) k v (hcf v hv) hex
    obtain ⟨S₁, hS₁⟩ := exists_poly_sol hH hCc (jE x) hxL (B.map ψ) k hk Q hQm hQ
    set χ := algebraMap Cc (AlgebraicClosure Cc) with hχ
    set τ : ℚ →+* AlgebraicClosure Cc := χ.comp ψ with hτ
    have hmm : ∀ Q : ℚ[X], (Q.map ψ).map χ = Q.map τ := fun Q ↦ Polynomial.map_map ψ χ Q
    rw [hmm, hmm, hmm] at hS₁
    have hΘkτ : (Θ - C ((k : ℚ) - 1) * derivative P).map τ =
        Θ.map τ - C ((k : AlgebraicClosure Cc) - 1) * derivative (P.map τ) := by
      simp [Polynomial.map_sub, Polynomial.map_mul, derivative_map]
    have hr := EigPoly.rem_eq_zero (P.map τ)
      (Θ.map τ - C ((k : AlgebraicClosure Cc) - 1) * derivative (P.map τ)) (B.map τ) (S.map τ)
      S₁ (Rem.map τ) (by rw [natDegree_map_eq_of_injective τ.injective]; exact hd)
      (by rw [← hΘkτ, natDegree_map_eq_of_injective τ.injective,
        natDegree_map_eq_of_injective τ.injective]; exact hΘk)
      (fun s ↦ by
        rw [← hΘkτ, natDegree_map_eq_of_injective τ.injective, coeff_map,
          leadingCoeff_map_of_injective τ.injective]
        have := (map_ne_zero_iff τ τ.injective).mpr (hlead s)
        simpa using this)
      hS₁ (by
        rw [← hΘkτ]
        have := congrArg (Polynomial.map τ) hred
        simpa [Polynomial.map_add, Polynomial.map_mul, derivative_map] using this)
      (by
        rcases hRem with h0 | h0
        · left; rw [h0, Polynomial.map_zero]
        · right
          rw [natDegree_map_eq_of_injective τ.injective, natDegree_map_eq_of_injective τ.injective]
          exact h0)
    exact (Polynomial.map_eq_zero_iff τ.injective).mp hr
  · intro h0
    have htr : Transcendental Kc x :=
      transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
    set ψ := algebraMap ℚ Kc with hψ
    have hae : ∀ Q : ℚ[X], aeval x (Q.map ψ) = aeval x Q := by
      intro Q
      rw [aeval_def, aeval_def, eval₂_map]
      congr 1
      exact Subsingleton.elim _ _
    have hH := h.map ψ
    have hPx : aeval x P ≠ 0 := by
      rw [← hae]; exact aeval_ne_zero_of_tr x htr hH.hsq.ne_zero
    have hder : ∀ Q : ℚ[X], (aeval x Q)′ = aeval x (derivative Q) := fun Q ↦ by
      rw [← hae, deriv_aeval_x x hC hx, derivative_map, hae]
    have hyK : y′ = aeval x Θ / aeval x P * y := by
      have := deriv_y hH hC hx (by rw [hae]; exact hy)
      rwa [hae, hae] at this
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    set W : E := aeval x S * y / aeval x P ^ k with hWdef
    have hW : W * aeval x P ^ k = aeval x S * y := div_mul_cancel₀ _ (pow_ne_zero _ hPx)
    have hdW := congrArg (fun z : E ↦ z′) hW
    simp only [Derivation.leibniz, smul_eq_mul, hder] at hdW
    have hD : aeval x P * (aeval x P ^ k)′ =
        (k : E) * aeval x P ^ k * aeval x (derivative P) := by
      rw [Derivation.leibniz_pow, hder]
      simp only [smul_eq_mul, nsmul_eq_mul]
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]; ring
    have hy'' : y′ * aeval x P = aeval x Θ * y := by
      rw [hyK]; field_simp
    have hB : aeval x B = aeval x P * aeval x (derivative S) +
        (aeval x Θ - (k : E) * aeval x (derivative P)) * aeval x S := by
      have := congrArg (aeval x) hred
      rw [h0, add_zero] at this
      simpa [map_add, map_mul, map_sub, aeval_C] using this
    have hfin : aeval x B * y / aeval x P ^ (k + 1) = W′ := by
      rw [div_eq_iff (pow_ne_zero _ hPx), pow_succ]
      linear_combination y * hB - aeval x S * hy'' + (k : E) * aeval x (derivative P) * hW +
        W * hD - aeval x P * hdW
    rw [hfin]
    exact hasElementaryIntegral_of_deriv W

end EigCurve
