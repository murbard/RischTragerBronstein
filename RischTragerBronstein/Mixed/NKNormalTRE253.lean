import RischTragerBronstein.Mixed.NKExactTREExists
import RischTragerBronstein.Mixed.NKCand230
import RischTragerBronstein.Mixed.LatticeGlobal253

/-!
# (a253) The first candidate of `preTRE` is accepted by `exactTRE` on smooth one-segment curves

`exactTRE_normal`: for a constant curve `F₀(t, θ) = 0` over an exponential `t` (`F₀ ∈ ℚ[t][Y]`
monic of degree `n`, the powers of `θ` independent) such that

* the Newton polygon of `F₀` at `t = 0` is one segment and so is the one at infinity
  (strict inequalities on the inner coefficients: the hypotheses `hw0`, `hw`),
* `U F₀ + V ∂F₀/∂Y = tᵏ S₁` with `S₁` squarefree, `S₁(0) ≠ 0` (the affine curve has no singular
  point with `t ≠ 0`),

the exact test `exactTRE` answers (`isSome`) on **the basis `θⁱ/t^{⌊i d₀/n⌋}`, the shifts
`⌈i d/n⌉ − ⌊i d₀/n⌋`, `N₀ = n` and the permutation ordering the rescaled basis by decreasing
order at infinity**: the data of the first candidate of `preTRE` (a230).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Polynomial IntermediateField Differential

namespace RTB.Lat253

/-- A matrix triangular for a weight `ρ`, with the diagonal `v (ρ j)`, is annihilated by
`∏_{c < k} (X − v c)` on the rows of weight `< k`. -/
lemma ann_tri {n : ℕ} (Lm : Matrix (Fin n) (Fin n) ℚ) (ρ : Fin n → ℕ) (v : ℕ → ℚ)
    (hdiag : ∀ j, Lm j j = v (ρ j)) (hoff : ∀ j l, l ≠ j → ρ j ≤ ρ l → Lm j l = 0) (k : ℕ) :
    ∀ j, ρ j < k → ∀ i, (aeval Lm (∏ c ∈ Finset.range k, (X - C (v c)))) j i = 0 := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj i
    rw [Finset.prod_range_succ, mul_comm, map_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hM : aeval Lm (X - C (v k)) = Lm - v k • 1 := by
      rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [hM]
    by_cases hlj : l = j
    · subst hlj
      by_cases hlt : ρ l < k
      · rw [ih l hlt i, mul_zero]
      · have : ρ l = k := by omega
        simp [hdiag, this]
    · by_cases hle : ρ j ≤ ρ l
      · simp [hoff j l hlj hle, Ne.symm hlj]
      · rw [ih l (by omega) i, mul_zero]

lemma al_nat (n d0 i : ℕ) : al n (d0 : ℤ) i 0 = -((i * d0 / n : ℕ) : ℤ) := by
  unfold al
  rw [sub_zero]
  push_cast
  rw [mul_comm]

end RTB.Lat253

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX RTB.Lat253

lemma qget_permQ (n : ℕ) (σ : List ℕ) (i j : ℕ) (hi : i < n) (hj : j < n) :
    qget (permQ n σ) i j = if j = σ.getD i 0 then 1 else 0 := by
  rw [qget, permQ, NestTower.getD_range_map _ _ hi, NestTower.getD_range_map _ _ hj]

lemma qget_transpQ (n : ℕ) (C : List (List ℚ)) (i j : ℕ) (hi : i < n) (hj : j < n) :
    qget (transpQ n C) i j = qget C j i := by
  rw [qget, transpQ, NestTower.getD_range_map _ _ hi, NestTower.getD_range_map _ _ hj]
  rfl

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {Cc L : Type u} [Field Cc] [Field L]
  [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc]
  [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

set_option maxHeartbeats 6400000 in
-- a long assembly
/-- **`exactTRE` answers on the basis normal at `t = 0` with the shifts and the order read at
infinity**, on smooth one-segment constant curves (see the header). -/
theorem exactTRE_normal (m : ℕ) (h1 : T.Tr (m + 1)) (hm : m < T.n) {a : LC m}
    (hk : ks m = .exp a) (htr : Transcendental (T.F m) (T.ts m))
    (rdeD : LC m → List (LC m) → List (List ℚ × LC m))
    (hb0 : (T.MP m h1.of_succ).sem ((MO Fc ks m).deriv a) ≠ 0)
    (F0 : ℚ[X][X]) (hF0 : F0.Monic) (hn : F0.natDegree ≠ 0)
    (P : GPoly (LC (m + 1))) (hPlen : P.length = F0.natDegree + 1)
    (hPsem : ∀ i, (T.MPr (m + 1) h1).sem (P.getD i (MOr Fc ks (m + 1)).zero) =
      T.phi m ((F0.coeff i).map (algebraMap ℚ (T.F m))))
    (θ : L) (hP : T.evθ m h1 θ P = 0)
    (hind : ∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range F0.natDegree, (a j : L) * θ ^ j = 0 →
      ∀ j < F0.natDegree, a j = 0)
    (d0 d : ℕ) (ha0 : F0.coeff 0 ≠ 0) (hd0 : (F0.coeff 0).natTrailingDegree = d0)
    (hw0 : ∀ i, 0 < i → i < F0.natDegree → F0.coeff i = 0 ∨
      d0 * (F0.natDegree - i) < F0.natDegree * (F0.coeff i).natTrailingDegree)
    (hd : (F0.coeff 0).natDegree = d)
    (hw : ∀ i, 0 < i → i < F0.natDegree → F0.coeff i = 0 ∨
      F0.natDegree * (F0.coeff i).natDegree < d * (F0.natDegree - i))
    (U V : ℚ[X][X]) (k : ℕ) (S1 : ℚ[X]) (hS1 : S1.coeff 0 ≠ 0) (hS1sq : Squarefree S1)
    (hUV : U * F0 + V * derivative F0 = C (X ^ k * S1))
    (Tc Ti : List (List (LC (m + 1))))
    (hTc : ∀ i < F0.natDegree, ∀ j < F0.natDegree,
      (T.MPr (m + 1) h1).sem ((Tc.getD i []).getD j (MOr Fc ks (m + 1)).zero) =
        if j = i then (T.tau m)⁻¹ ^ (i * d0 / F0.natDegree) else 0)
    (hTi : ∀ i < F0.natDegree, ∀ j < F0.natDegree,
      (T.MPr (m + 1) h1).sem ((Ti.getD i []).getD j (MOr Fc ks (m + 1)).zero) =
        if j = i then (T.tau m) ^ (i * d0 / F0.natDegree) else 0)
    (r : ℕ → ℤ) (hr : ∀ i < F0.natDegree, r i = rr F0.natDegree d0 d i)
    (σ : List ℕ) (hσ : σ.Perm (List.range F0.natDegree))
    (hsort : ∀ i j, i < j → j < F0.natDegree →
      rho F0.natDegree (-(d : ℤ)) (σ.getD j 0) ≤ rho F0.natDegree (-(d : ℤ)) (σ.getD i 0))
    (f : List (LC (m + 1))) :
    (exactTRE Fc ks m a rdeD r F0.natDegree (permQ F0.natDegree σ)
      (transpQ F0.natDegree (permQ F0.natDegree σ)) P Tc Ti f).isSome := by
  classical
  set n := F0.natDegree with hn'
  set M1 := T.MPr (m + 1) h1 with hM1
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hN : P.length - 1 = n := by omega
  have hsemn : M1.sem (P.getD n (MOr Fc ks (m + 1)).zero) = 1 := by
    rw [hPsem, hF0.coeff_natDegree, Polynomial.map_one, map_one]
  have hPc : (MOr Fc ks (m + 1)).isZero ((MOr Fc ks (m + 1)).add
      (P.getD (P.length - 1) (MOr Fc ks (m + 1)).zero)
      ((MOr Fc ks (m + 1)).neg (MOr Fc ks (m + 1)).one)) = true := by
    rw [hN]
    refine (M1.isZero_iff _).mpr ?_
    rw [M1.sem_add, M1.sem_neg, M1.sem_one, hsemn, add_neg_cancel]
  have hPmap := T.toPoly_P_const m h1 F0 P hPsem
  have htrQ : Transcendental ℚ (T.ts m) := Transcendental.of_tower_top ℚ htr
  have hPdeg : (GPoly.toPoly M1 P).natDegree = n := by
    have := congrArg natDegree hPmap
    rw [natDegree_map_eq_of_injective (algebraMap (T.F (m + 1)) L).injective,
      natDegree_map_eq_of_injective (transcendental_iff_injective.mp htrQ)] at this
    exact this
  have hPm : (GPoly.toPoly M1 P).Monic := by
    rw [Monic, leadingCoeff, hPdeg, coeff_toPoly_sem, hsemn]
  have hroot : (F0.map (aeval (T.ts m)).toRingHom).eval θ = 0 := by
    rw [← hPmap, eval_map, ← aeval_def]; exact hP
  have hcop := T.sep_P_const m h1 P hPm n hPdeg θ hP hind
  obtain ⟨dθ, hdθ⟩ := Option.isSome_iff_exists.mp (dThetaC_isSome M1 P hcop)
  set t := T.ts m with ht
  set b : T.F m := (T.MP m h1.of_succ).sem ((MO Fc ks m).deriv a) with hb
  have ht0 : t ≠ 0 := htrQ.ne_zero
  have hbL : ((b : T.F m) : L) ≠ 0 := fun h0 ↦
    hb0 (Subtype.ext (by rw [ZeroMemClass.coe_zero]; exact h0))
  have hdt : t′ = ((b : T.F m) : L) * t := T.deriv_ts_L_exp m h1.of_succ hm hk
  -- the derivation `t d/dt`
  set δ : Derivation ℤ L L := (((b : T.F m) : L))⁻¹ • (Differential.deriv : Derivation ℤ L L)
    with hδdef
  have hδa : ∀ x : L, x′ = ((b : T.F m) : L) * δ x := fun x ↦ by
    rw [hδdef, Derivation.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hbL]
  have hδt : δ t = t := by
    rw [hδdef, Derivation.smul_apply, smul_eq_mul]
    change _ * t′ = t
    rw [hdt, inv_mul_cancel_left₀ hbL]
  have hrootev : RTB.Lat253.ev t θ F0 = 0 := by
    have := hroot
    rw [eval_map] at this
    exact this
  have hlift : ∀ A B : ℚ[X], ∃ z : T.F (m + 1), (z : L) = aeval t A / aeval t B := fun A B ↦
    ⟨T.phi m (A.map (algebraMap ℚ (T.F m))) / T.phi m (B.map (algebraMap ℚ (T.F m))), by
      rw [IntermediateField.coe_div, coe_phi, coe_phi, aeval_map_algebraMap,
        aeval_map_algebraMap]⟩
  have hindQ : ∀ c : ℕ → L, (∀ j, c j ∈ ℚ⟮t⟯) → ∑ j ∈ Finset.range n, c j * θ ^ j = 0 →
      ∀ j < n, c j = 0 := by
    intro c hc hs j hj
    have hex : ∀ j, ∃ z : T.F (m + 1), (z : L) = c j := fun j ↦ by
      obtain ⟨A, B, hAB⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ _).mp (hc j)
      obtain ⟨z, hz⟩ := hlift A B
      exact ⟨z, by rw [hz, hAB]⟩
    choose z hz using hex
    have := hind z (by simp only [hz]; exact hs) j hj
    rw [← hz j, this]
    rfl
  obtain ⟨Pm, hder, hoff0, hdiag0, hinf⟩ := global_matrix F0 htrQ δ hδt hnpos hF0 rfl hrootev
    hindQ d0 d ha0 hd0 hw0 hd hw U V k S1 hS1 hUV
  have hτL : ((T.tau m : T.F (m + 1)) : L) = t := by
    show ((T.phi m X : T.F (m + 1)) : L) = t
    rw [coe_phi, aeval_X]
  have hτ : T.tau m ≠ 0 := T.tau_ne_zero m htr
  have hzL : ∀ z : ℤ, ((T.tau m ^ z : T.F (m + 1)) : L) = t ^ z := fun z ↦ by
    rw [← hτL]
    exact map_zpow₀ (algebraMap (T.F (m + 1)) L) (T.tau m) z
  -- `w = T θ`
  have hwb : ∀ i < n, ∑ k ∈ Finset.range n,
      ((M1.sem ((Tc.getD i []).getD k (MOr Fc ks (m + 1)).zero) : T.F (m + 1)) : L) * θ ^ k =
      bw t θ n d0 i := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · rw [hTc i hi i hi, if_pos rfl]
      unfold bw
      rw [al_nat, zpow_neg, zpow_natCast]
      push_cast
      rw [hτL, inv_pow]
    · intro k hk hki
      rw [hTc i hi k (Finset.mem_range.mp hk), if_neg hki]
      simp
    · intro h
      exact absurd (Finset.mem_range.mpr hi) h
  -- the product checks
  have hok : prodIdC Fc ks m (P.length - 1) (fun i j ↦ (Tc.getD i []).getD j (MOr Fc ks (m + 1)).zero)
      (fun i j ↦ (Ti.getD i []).getD j (MOr Fc ks (m + 1)).zero) = true ∧
      prodIdC Fc ks m (P.length - 1) (fun i j ↦ (Ti.getD i []).getD j (MOr Fc ks (m + 1)).zero)
      (fun i j ↦ (Tc.getD i []).getD j (MOr Fc ks (m + 1)).zero) = true := by
    rw [hN]
    refine ⟨T.prodIdC_of_sem m h1 n _ _ fun i hi j hj ↦ ?_, T.prodIdC_of_sem m h1 n _ _ fun i hi j hj ↦ ?_⟩
    · rw [Finset.sum_eq_single i (fun k hk hki ↦ by
        rw [hTc i hi k (Finset.mem_range.mp hk), if_neg hki, zero_mul])
        (fun h ↦ absurd (Finset.mem_range.mpr hi) h), hTc i hi i hi, if_pos rfl, hTi i hi j hj]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hτ)]
      · rw [if_neg hij, if_neg (fun h ↦ hij h.symm), mul_zero]
    · rw [Finset.sum_eq_single i (fun k hk hki ↦ by
        rw [hTi i hi k (Finset.mem_range.mp hk), if_neg hki, zero_mul])
        (fun h ↦ absurd (Finset.mem_range.mpr hi) h), hTi i hi i hi, if_pos rfl, hTc i hi j hj]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hτ)]
      · rw [if_neg hij, if_neg (fun h ↦ hij h.symm), mul_zero]
  -- the derivation matrix
  have hbFL2 : ((T.phi m (Polynomial.C b) : T.F (m + 1)) : L) = ((b : T.F m) : L) := by
    rw [coe_phi, aeval_C]; rfl
  set bF : T.F (m + 1) := T.phi m (Polynomial.C b) with hbF
  set S1F : (T.F m)[X] := S1.map (algebraMap ℚ (T.F m)) with hS1F
  set Mval : ℕ → ℕ → T.F (m + 1) := fun i j ↦
    bF * (T.phi m ((Pm i j).map (algebraMap ℚ (T.F m))) / T.phi m S1F) with hMvaldef
  have hbFL : ((bF : T.F (m + 1)) : L) = ((b : T.F m) : L) := by
    rw [hbF, coe_phi, aeval_C]; rfl
  have hS1FL : ((T.phi m S1F : T.F (m + 1)) : L) = aeval t S1 := by
    rw [hS1F, coe_phi, aeval_map_algebraMap]
  have hMvalL : ∀ i j, ((Mval i j : T.F (m + 1)) : L) =
      ((b : T.F m) : L) * (aeval t (Pm i j) / aeval t S1) := fun i j ↦ by
    rw [hMvaldef]
    push_cast
    rw [hbFL, hS1FL, coe_phi, aeval_map_algebraMap]
  have hMval : ∀ i < P.length - 1, (∑ k ∈ Finset.range (P.length - 1),
      ((M1.sem ((Tc.getD i []).getD k (MOr Fc ks (m + 1)).zero) : T.F (m + 1)) : L) * θ ^ k)′ =
      ∑ j ∈ Finset.range (P.length - 1), (Mval i j : L) *
        ∑ k ∈ Finset.range (P.length - 1), ((M1.sem ((Tc.getD j []).getD k
          (MOr Fc ks (m + 1)).zero) : T.F (m + 1)) : L) * θ ^ k := by
    rw [hN]
    intro i hi
    rw [hwb i hi, hδa, hder i hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hwb j (Finset.mem_range.mp hj), hMvalL]
    ring
  have hsepF : ∀ S : ℚ[X], Squarefree S → Squarefree (S.map (algebraMap ℚ (T.F m))) := fun S hS ↦
    ((PerfectField.separable_iff_squarefree.mpr hS).map (f := algebraMap ℚ (T.F m))).squarefree
  have hinjQ := (algebraMap ℚ (T.F m)).injective
  -- the data at `t = 0`
  obtain ⟨lam0, hlam0⟩ : ∃ lam0 : ℕ → ℕ → ℚ, ∀ j i, lam0 j i = (Pm i j).coeff 0 / S1.coeff 0 :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hsq : ∀ i < P.length - 1, ∀ j < P.length - 1, ∃ A S : (T.F m)[X], Squarefree S ∧
      S.coeff 0 ≠ 0 ∧ A.coeff 0 = b * (lam0 j i : T.F m) * S.coeff 0 ∧
      Mval i j = T.phi m A / T.phi m S := by
    intro i _ j _
    refine ⟨Polynomial.C b * (Pm i j).map (algebraMap ℚ (T.F m)), S1F, hsepF S1 hS1sq, ?_, ?_, ?_⟩
    · rw [hS1F, coeff_map]
      exact (_root_.map_ne_zero _).mpr hS1
    · rw [coeff_C_mul, coeff_map, hS1F, coeff_map, hlam0]
      have hs' : ((S1.coeff 0 : ℚ) : T.F m) ≠ 0 := by exact_mod_cast hS1
      simp only [eq_ratCast]
      push_cast
      field_simp
    · rw [hMvaldef]
      simp only
      rw [map_mul, mul_div_assoc]
  have hP0 : aeval (Matrix.of fun i j : Fin (P.length - 1) ↦ lam0 i j)
      (Lagrange.nodal (Finset.range n) (annNodes n)) = 0 := by
    rw [hN]
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    have hρ0 : ∀ j : ℕ, ((rho n (d0 : ℤ) j).toNat : ℤ) = rho n (d0 : ℤ) j := fun j ↦
      Int.toNat_of_nonneg (rho_nonneg hnpos _ _)
    have hdiag' : ∀ j : Fin n, (Matrix.of fun i j : Fin n ↦ lam0 i j) j j =
        (fun c : ℕ ↦ (c : ℚ) / n) ((rho n (d0 : ℤ) j).toNat) := by
      intro j
      simp only [Matrix.of_apply]
      rw [hlam0, hdiag0 j j.2]
      have : (((rho n (d0 : ℤ) j).toNat : ℕ) : ℚ) = ((rho n (d0 : ℤ) j : ℤ) : ℚ) := by
        rw [← hρ0 j]; push_cast; rfl
      rw [this]
      field_simp
    have hoff' : ∀ j l : Fin n, l ≠ j → (rho n (d0 : ℤ) j).toNat ≤ (rho n (d0 : ℤ) l).toNat →
        (Matrix.of fun i j : Fin n ↦ lam0 i j) j l = 0 := by
      intro j l hlj hle
      simp only [Matrix.of_apply]
      rw [hlam0, hoff0 l l.2 j j.2 (fun h ↦ hlj (Fin.ext h.symm)) (by
        have := hρ0 j; have := hρ0 l; omega), zero_div]
    ext i j
    have := ann_tri (Matrix.of fun i j : Fin n ↦ lam0 i j) (fun j ↦ (rho n (d0 : ℤ) j).toNat)
      (fun c ↦ (c : ℚ) / n) hdiag' hoff' n i (by
        have := hρ0 i; have := rho_lt hnpos (d0 : ℤ) i; omega) j
    rw [Lagrange.nodal]
    exact this
  -- the permutation
  have hlen : σ.length = n := by rw [hσ.length_eq, List.length_range]
  have hnd : σ.Nodup := hσ.nodup_iff.mpr List.nodup_range
  have hs_lt : ∀ i < n, σ.getD i 0 < n := fun i hi ↦ by
    have : σ.getD i 0 ∈ σ := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    exact List.mem_range.mp (hσ.mem_iff.mp this)
  have hs_inj : ∀ i < n, ∀ j < n, σ.getD i 0 = σ.getD j 0 → i = j := fun i hi j hj h ↦ by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    exact (List.Nodup.getElem_inj_iff hnd).mp h
  have hs_surj : ∀ i < n, ∃ k < n, σ.getD k 0 = i := fun i hi ↦ by
    have : i ∈ σ := hσ.mem_iff.mpr (List.mem_range.mpr hi)
    obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp this
    exact ⟨k, by omega, by rw [List.getD_eq_getElem _ _ hk]; exact hki⟩
  have hC1 : ∀ i < P.length - 1, ∀ j < P.length - 1, ∑ k ∈ Finset.range (P.length - 1),
      qget (permQ n σ) i k * qget (transpQ n (permQ n σ)) k j = if i = j then 1 else 0 := by
    rw [hN]
    intro i hi j hj
    rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [qget_permQ n σ i k hi (Finset.mem_range.mp hk),
        qget_transpQ n _ k j (Finset.mem_range.mp hk) hj,
        qget_permQ n σ j k hj (Finset.mem_range.mp hk)]]
    rw [Finset.sum_eq_single (σ.getD i 0) (fun k _ hk ↦ by rw [if_neg hk, zero_mul])
      (fun h ↦ absurd (Finset.mem_range.mpr (hs_lt i hi)) h), if_pos rfl, one_mul]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hij, if_neg (fun h ↦ hij (hs_inj i hi j hj h))]
  have hC2 : ∀ i < P.length - 1, ∀ j < P.length - 1, ∑ k ∈ Finset.range (P.length - 1),
      qget (transpQ n (permQ n σ)) i k * qget (permQ n σ) k j = if i = j then 1 else 0 := by
    rw [hN]
    intro i hi j hj
    rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [qget_transpQ n _ i k hi (Finset.mem_range.mp hk),
        qget_permQ n σ k i (Finset.mem_range.mp hk) hi,
        qget_permQ n σ k j (Finset.mem_range.mp hk) hj]]
    obtain ⟨k0, hk0, hk0i⟩ := hs_surj i hi
    rw [Finset.sum_eq_single k0 (fun k hk hkk ↦ by
        rw [if_neg (fun h ↦ hkk (hs_inj k (Finset.mem_range.mp hk) k0 hk0 (by rw [hk0i, ← h]))),
          zero_mul])
      (fun h ↦ absurd (Finset.mem_range.mpr hk0) h), if_pos hk0i.symm, one_mul]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos (by rw [hk0i, hij])]
    · rw [if_neg hij, if_neg (by rw [hk0i]; exact fun h ↦ hij h.symm)]
  -- the data at infinity
  choose! AA BB hAB using hinf
  obtain ⟨lamI, hlamI⟩ : ∃ lamI : ℕ → ℕ → ℚ, ∀ l k, lamI l k =
      (AA (σ.getD k 0) (σ.getD l 0)).coeff (BB (σ.getD k 0) (σ.getD l 0)).natDegree /
        (BB (σ.getD k 0) (σ.getD l 0)).leadingCoeff := ⟨_, fun _ _ ↦ rfl⟩
  have htri : ∀ i < P.length - 1, ∀ j < P.length - 1, j < i → lamI i j = 0 := by
    rw [hN]
    intro i hi j hj hji
    obtain ⟨-, -, -, hoffI, -⟩ := hAB (σ.getD j 0) (hs_lt j hj) (σ.getD i 0) (hs_lt i hi)
    rw [hlamI, hoffI (fun h ↦ absurd (hs_inj i hi j hj h) (by omega)) (hsort j i hji hi), zero_div]
  have hlim : ∀ k < P.length - 1, ∀ l < P.length - 1, ∃ A B : (T.F m)[X], B ≠ 0 ∧
      A.natDegree ≤ B.natDegree ∧
      A.coeff B.natDegree = b * (lamI l k : T.F m) * B.leadingCoeff ∧
      ∑ i ∈ Finset.range (P.length - 1), ∑ j ∈ Finset.range (P.length - 1),
        (qget (permQ n σ) k i : T.F (m + 1)) * (T.tau m ^ (r j - r i) * Mval i j -
          (if i = j then (r i : T.F (m + 1)) * T.phi m (Polynomial.C b) else 0)) *
          (qget (transpQ n (permQ n σ)) j l : T.F (m + 1)) = T.phi m A / T.phi m B := by
    rw [hN]
    intro k hk l hl
    have hi0 := hs_lt k hk
    have hj0 := hs_lt l hl
    obtain ⟨hBne, hdeg, hval, -, -⟩ := hAB (σ.getD k 0) hi0 (σ.getD l 0) hj0
    refine ⟨Polynomial.C b * (AA (σ.getD k 0) (σ.getD l 0)).map (algebraMap ℚ (T.F m)),
      (BB (σ.getD k 0) (σ.getD l 0)).map (algebraMap ℚ (T.F m)),
      (Polynomial.map_ne_zero_iff hinjQ).mpr hBne, ?_, ?_, ?_⟩
    · rw [natDegree_map_eq_of_injective hinjQ]
      exact (natDegree_C_mul_le _ _).trans ((natDegree_map_le).trans hdeg)
    · rw [natDegree_map_eq_of_injective hinjQ, coeff_C_mul, coeff_map,
        leadingCoeff_map_of_injective hinjQ, hlamI]
      have hlc : (((BB (σ.getD k 0) (σ.getD l 0)).leadingCoeff : ℚ) : T.F m) ≠ 0 := by
        exact_mod_cast leadingCoeff_ne_zero.mpr hBne
      simp only [eq_ratCast]
      push_cast
      field_simp
    · rw [Finset.sum_eq_single (σ.getD k 0) (fun i hi hik ↦ by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [qget_permQ n σ k i hk (Finset.mem_range.mp hi), if_neg hik]
          simp)
        (fun h ↦ absurd (Finset.mem_range.mpr hi0) h)]
      rw [Finset.sum_eq_single (σ.getD l 0) (fun j hj hjl ↦ by
          rw [qget_transpQ n _ j l (Finset.mem_range.mp hj) hl,
            qget_permQ n σ l j hl (Finset.mem_range.mp hj), if_neg hjl]
          simp)
        (fun h ↦ absurd (Finset.mem_range.mpr hj0) h)]
      rw [qget_permQ n σ k _ hk hi0, if_pos rfl, qget_transpQ n _ _ l hj0 hl,
        qget_permQ n σ l _ hl hj0, if_pos rfl]
      simp only [Rat.cast_one, one_mul, mul_one]
      apply Subtype.ext
      have e1 : ((T.phi m (Polynomial.C b * (AA (σ.getD k 0) (σ.getD l 0)).map
          (algebraMap ℚ (T.F m))) / T.phi m ((BB (σ.getD k 0) (σ.getD l 0)).map
          (algebraMap ℚ (T.F m))) : T.F (m + 1)) : L) =
          ((b : T.F m) : L) * (aeval t (AA (σ.getD k 0) (σ.getD l 0)) /
            aeval t (BB (σ.getD k 0) (σ.getD l 0))) := by
        rw [IntermediateField.coe_div, coe_phi, coe_phi, map_mul, aeval_C, aeval_map_algebraMap,
          aeval_map_algebraMap, mul_div_assoc]
        rfl
      rw [e1, ← hval, hr _ hi0, hr _ hj0]
      by_cases hij : σ.getD k 0 = σ.getD l 0
      · rw [if_pos hij, if_pos hij]
        push_cast
        simp only [hzL, hMvalL]
        rw [coe_phi, aeval_C]
        have e : (algebraMap (T.F m) L) b = ((b : T.F m) : L) := rfl
        rw [e]
        ring
      · rw [if_neg hij, if_neg hij]
        push_cast
        simp only [hzL, hMvalL]
        ring
  exact T.exactTRE_isSome h1 hm hk htr rdeD hb0 r n (permQ n σ) (transpQ n (permQ n σ)) P θ hP hPc
    (by omega) (by rw [hN]; exact hind) dθ hdθ Tc Ti hok f Mval hMval lam0 hsq hnpos hP0 hC1 hC2
    lamI hlim htri

end MTower

end Curves.MT
