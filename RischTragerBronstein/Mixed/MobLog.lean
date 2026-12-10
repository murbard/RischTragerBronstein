import RischTragerBronstein.Mixed.MobRes

/-!
# Not elementary on an odd model with a point of unknown residue (a118)

`superLogR_sound`: on `w² = P(t)` (`deg P` odd, `t′ = 1`), an integrand `z` given twice:

* globally as `∑ⱼ Nⱼ(t)/Hⱼ(t) · w` with `Nⱼ, Hⱼ` over a subfield `F₀` (`κ : F₀ →+* F`) over which
  `P` is defined, every `Hⱼ` dividing `t^E P^E ∏ (t − aᵢ)`;
* near each `aᵢ`, `i ≠ i₀`, as `cᵢ w/(t − aᵢ) + ∑ⱼ Nᵢⱼ/Hᵢⱼ · w` with `Hᵢⱼ(aᵢ) ≠ 0`;

and `a_{i₀} = 0`. The residue at `(aᵢ, ±bᵢ)` is `±cᵢ bᵢ` (`res_simple`), at `(0, ±b_{i₀})` it is
`±b_{i₀} κ(s)` for some `s ∈ F₀` (`res_struct0`), and zero at the other non-branch points
(`res_frac_reg`). If `ℓ` takes integer values `zᵢₖ` on the first, vanishes on `b_{i₀} κ(F₀)`, and
no multiple of the divisor of `z` is principal, then `z` is not elementary (`abel_componentR`).
This serves the quintic model of a sextic at a root, the images of the points at infinity being
`(0, ±b_{i₀})`.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac Differential IntermediateField

namespace Sup

section LogR

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]
variable {F₀ : Type*} [Field F₀] [CharZero F₀]

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma jE_aeval {Cc L : Type*} [Field Cc] [Field L] [Algebra Cc L] (φ : Kc →+* Cc) (jE : E →+* L)
    (hjc : ∀ c : Kc, jE (algebraMap Kc E c) = algebraMap Cc L (φ c)) {R : Type*} [CommRing R]
    (ι' : R →+* Kc) (t : E) (Q : R[X]) :
    jE (aeval t (Q.map ι')) = aeval (jE t) (Q.map (φ.comp ι')) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_map, hom_eval₂]
  congr 1
  ext c
  simp [hjc]

open Classical in
set_option maxHeartbeats 8000000 in
/-- **Not elementary** on the odd model, one point of unknown residue killed by `ℓ`. -/
theorem superLogR_sound (κ : F₀ →+* F) (hC : ∀ c : Kc, c′ = 0) (t w : E) (ht : t′ = 1)
    (ι : F →+* Kc) (P : CPoly F) (hsq : Squarefree (toPoly P))
    (hdeg : (toPoly P).natDegree = P.length - 1) (hpd : 0 < P.length - 1)
    (hcop : Nat.Coprime 2 (P.length - 1)) (hw : w ^ 2 = aeval t ((toPoly P).map ι))
    (hgen : ∀ z : E, z ∈ Kc⟮t⟯⟮w⟯) (P₀ : F₀[X]) (hP₀ : toPoly P = P₀.map κ)
    {m : ℕ} (a b : Fin m → F) (ha : Function.Injective a) (hb : ∀ i, b i ≠ 0)
    (hbf : ∀ i, b i ^ 2 = (toPoly P).eval (a i)) (i₀ : Fin m) (hai₀ : a i₀ = 0)
    (cR : Fin m → F) (z : E) {r : ℕ} (N H : Fin r → F₀[X]) (hH0 : ∀ j, H j ≠ 0)
    (hz0 : z = ∑ j, aeval t ((N j).map (ι.comp κ)) / aeval t ((H j).map (ι.comp κ)) * w)
    (Ex : ℕ) (hHdvd : ∀ j, (H j).map κ ∣ X ^ Ex * (toPoly P) ^ Ex * ∏ i, (X - Polynomial.C (a i)))
    {r₁ : ℕ} (Ns Hs : Fin m → Fin r₁ → F[X])
    (hzi : ∀ i, i ≠ i₀ → z = algebraMap Kc E (ι (cR i)) * w / (t - algebraMap Kc E (ι (a i))) +
      ∑ j, aeval t ((Ns i j).map ι) / aeval t ((Hs i j).map ι) * w)
    (hHs : ∀ i, i ≠ i₀ → ∀ j, (Hs i j).eval (a i) ≠ 0)
    (ℓ : F →ₗ[ℚ] ℚ) (zv : Fin m → ℕ → ℤ)
    (hz : ∀ i, i ≠ i₀ → ∀ k, k < 2 → ℓ (cR i * ((-1) ^ k * b i)) = zv i k)
    (hzi₀ : ∀ k, zv i₀ k = 0) (hℓ0 : ∀ s : F₀, ℓ (b i₀ * κ s) = 0)
    (hnt : ∀ N, 1 ≤ N → ¬ PrincipalMulN (toPoly P) 2 (P.length - 1) (ptA 2 a) (ptB 2 (-1) b)
      (mqZ 2 zv) N) :
    ¬ HasElementaryIntegral z := by
  have hpd' : 0 < (toPoly P).natDegree := hdeg ▸ hpd
  have hsqK : Squarefree ((toPoly P).map ι) :=
    ((PerfectField.separable_iff_squarefree.mpr hsq).map).squarefree
  have hpK : 0 < ((toPoly P).map ι).natDegree := by
    rw [natDegree_map_eq_of_injective ι.injective]; exact hpd'
  intro hel
  refine super_lift hC t w ht 2 two_pos ((toPoly P).map ι) hsqK hpK hw hgen _ hel ?_
  intro Cc L _ _ _ _ _ _ _ _ φ jE SL hCc hxL hconst hSx hSy hSn hSp hjd hjc hEs v hv ιI sI d u
    hd hu heqL
  set ψ : F →+* Cc := φ.comp ι with hψ
  have hSp' : SL.p = (toPoly P).map ψ := by rw [hSp, Polynomial.map_map]
  set c : ιI → Cc := fun i ↦ if hi : (d i)′ = 0 then Classical.choose (hconst _ hi) else 0
    with hc_def
  have hc : ∀ i ∈ sI, algebraMap Cc L (c i) = d i := by
    intro i hi
    simp only [hc_def, dif_pos (hd i hi)]
    exact Classical.choose_spec (hconst _ (hd i hi))
  set u' : ιI → L := fun i ↦ if i ∈ sI then u i else 1 with hu'_def
  have hu1 : ∀ i, u' i ∈ Cc⟮SL.x⟯⟮SL.y⟯ := by
    intro i; simp only [hu'_def]; split_ifs with hi
    · exact (hu i hi).2
    · exact one_mem _
  have hu0 : ∀ i, u' i ≠ 0 := by
    intro i; simp only [hu'_def]; split_ifs with hi
    · exact (hu i hi).1
    · exact one_ne_zero
  set fI : Cc⟮SL.x⟯⟮SL.y⟯ := ⟨jE z, hEs z⟩ with hfI
  have heqA : (fI : L) = v′ + ∑ i ∈ sI, algebraMap Cc L (c i) * ((u' i)′ / u' i) := by
    rw [show (fI : L) = jE z from rfl, heqL]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [hu'_def, if_pos hi, hc i hi]
    rfl
  -- the integrand in the coordinates of `SL`
  set K := AlgebraicClosure Cc
  set ψ' : F →+* K := (algebraMap Cc K).comp ψ with hψ'
  have hψi : Function.Injective ψ' := ψ'.injective
  set gen := AdjoinSimple.gen Cc⟮SL.x⟯ SL.y with hgen_def
  have hgenv : (gen : L) = jE w := by rw [hgen_def, AdjoinSimple.coe_gen, hSy]
  have hpolyF : ∀ Q : F[X],
      ((SL.polyX (Q.map ψ) : Cc⟮SL.x⟯⟮SL.y⟯) : L) = jE (aeval t (Q.map ι)) := by
    intro Q
    rw [SL.polyX_coe, jE_aeval φ jE hjc ι t Q, hSx]
  have hpolyF0 : ∀ Q : F₀[X],
      ((SL.polyX (Q.map (ψ.comp κ)) : Cc⟮SL.x⟯⟮SL.y⟯) : L) = jE (aeval t (Q.map (ι.comp κ))) := by
    intro Q
    rw [SL.polyX_coe, jE_aeval φ jE hjc (ι.comp κ) t Q, hSx]
    rfl
  have hfI0 : fI = ∑ j, SL.polyX ((N j).map (ψ.comp κ)) * (SL.polyX ((H j).map (ψ.comp κ)))⁻¹ *
      gen := by
    apply Subtype.ext
    rw [show (fI : L) = jE z from rfl, hz0, map_sum]
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_inv,
      map_mul, map_div₀, hgenv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hpolyF0, hpolyF0, div_eq_mul_inv]
  have hfIi : ∀ i, i ≠ i₀ → fI = SL.polyX (Polynomial.C (ψ (cR i))) * gen *
      (SL.polyX (X - Polynomial.C (ψ (a i))))⁻¹ +
      ∑ j, SL.polyX ((Ns i j).map ψ) * (SL.polyX ((Hs i j).map ψ))⁻¹ * gen := by
    intro i hi
    apply Subtype.ext
    rw [show (fI : L) = jE z from rfl, hzi i hi, map_add, map_sum]
    simp only [IntermediateField.coe_add, IntermediateField.coe_sum, IntermediateField.coe_mul,
      IntermediateField.coe_inv, map_mul, map_div₀, hgenv]
    congr 1
    · have h1 : ((SL.polyX (Polynomial.C (ψ (cR i))) : Cc⟮SL.x⟯⟮SL.y⟯) : L) =
          jE (algebraMap Kc E (ι (cR i))) := by
        rw [SL.polyX_coe, aeval_C, hjc]; rfl
      have h2 : ((SL.polyX (X - Polynomial.C (ψ (a i))) : Cc⟮SL.x⟯⟮SL.y⟯) : L) =
          jE (t - algebraMap Kc E (ι (a i))) := by
        rw [SL.polyX_coe, map_sub, aeval_X, aeval_C, map_sub, hjc, hSx]; rfl
      rw [h1, h2, div_eq_mul_inv]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpolyF, hpolyF, div_eq_mul_inv]
  -- the points
  have hSn2 : SL.n = 2 := hSn
  have hζ : IsPrimitiveRoot (-1 : F) 2 := IsPrimitiveRoot.neg_one 0 (by norm_num)
  set Pt : Fin (m * 2) → K × K := fun q ↦
    (algebraMap Cc K (ψ (ptA 2 a q)), algebraMap Cc K (ψ (ptB 2 (-1) b q))) with hPt
  have hPtinj : Function.Injective Pt := by
    intro q q' h
    apply pt_injective hζ a b ha hb
    simp only [hPt, Prod.mk.injEq] at h
    exact Prod.ext (hψi h.1) (hψi h.2)
  have hevK : ∀ α : K, (SL.p.map (algebraMap Cc K)).eval α = ((toPoly P).map ψ').eval α := by
    intro α; rw [hSp', Polynomial.map_map]
  -- a point above some `aᵢ` is one of the `Pt q`
  have hfib : ∀ (α β : K), β ^ SL.n = (SL.p.map (algebraMap Cc K)).eval α → ∀ i,
      α = ψ' (a i) → ∃ q, (α, β) = Pt q := by
    intro α β hβp i hα
    have h2 : β ^ 2 = ψ' (b i) ^ 2 := by
      rw [show β ^ 2 = β ^ SL.n by rw [hSn2], hβp, hevK, hα, eval_map, eval₂_hom, ← map_pow,
        hbf]
    have hm : (β - ψ' (b i)) * (β + ψ' (b i)) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp hm with h | h
    · refine ⟨finProdFinEquiv (i, ⟨0, by norm_num⟩), ?_⟩
      simp only [hPt, ptA, ptB, fibI_equiv, fibK_equiv, pow_zero, one_mul]
      exact Prod.ext hα (sub_eq_zero.mp h)
    · refine ⟨finProdFinEquiv (i, ⟨1, by norm_num⟩), ?_⟩
      simp only [hPt, ptA, ptB, fibI_equiv, fibK_equiv, pow_one, neg_one_mul, map_neg]
      exact Prod.ext hα (eq_neg_of_add_eq_zero_left h)
  -- the residues above `0`
  have hSpP₀ : SL.p = P₀.map (ψ.comp κ) := by rw [hSp', hP₀, Polynomial.map_map]
  have hs : ∀ k : ℕ, ∃ s : F₀, ∀ (α β : K) (hβ : β ≠ 0)
      (hβp : β ^ SL.n = (SL.p.map (algebraMap Cc K)).eval α), α = ψ' (a i₀) →
      β = ψ' ((-1) ^ k * b i₀) →
      LaurentSeries.res (SL.embXY α β hβ hβp fI) = β * ψ' (κ s) := by
    intro k
    set β₀ := ψ' ((-1) ^ k * b i₀) with hβ₀
    have hβ₀0 : β₀ ≠ 0 := (map_ne_zero_iff _ hψi).mpr
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hb i₀))
    have hβ₀p : β₀ ^ SL.n = (SL.p.map (algebraMap Cc K)).eval (ψ' (a i₀)) := by
      rw [hSn2, hevK, hβ₀, eval_map, eval₂_hom, ← map_pow, mul_pow, ← pow_mul, mul_comm k 2,
        pow_mul, neg_one_sq, one_pow, one_mul, hbf]
    have hα0 : ψ' (a i₀) = 0 := by rw [hai₀, map_zero]
    have hterm := fun j ↦ SL.res_struct0 (K := K) hSn2 (ψ.comp κ) P₀ hSpP₀ (ψ' (a i₀)) β₀ hα0 hβ₀0
      hβ₀p (N j) (H j) (hH0 j)
    choose sj hsj using hterm
    refine ⟨∑ j, sj j, fun α β hβ hβp hα hβe ↦ ?_⟩
    subst hα hβe
    rw [hfI0, map_sum, LaurentSeries.res_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsj j]
    rfl
  choose sk hsk using hs
  set ρ : Fin m → ℕ → F := fun i k ↦
    if i = i₀ then (-1) ^ k * b i₀ * κ (sk k) else cR i * ((-1) ^ k * b i) with hρ
  have hzρ : ∀ i k, k < 2 → ℓ (ρ i k) = zv i k := by
    intro i k hk
    by_cases hi : i = i₀
    · subst hi
      simp only [hρ, if_pos rfl, hzi₀]
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · rw [pow_zero, one_mul, hℓ0]; simp
      · rw [pow_one, neg_one_mul, neg_mul, map_neg, hℓ0, neg_zero]; simp
    · simp only [hρ, if_neg hi]
      exact hz i hi k hk
  -- the residues everywhere
  have hres : ∀ (α β : K) (hβ : β ≠ 0)
      (hβp : β ^ SL.n = (SL.p.map (algebraMap Cc K)).eval α),
      LaurentSeries.res (SL.embXY α β hβ hβp fI) = ∑ q : Fin (m * 2),
        if (α, β) = (algebraMap Cc K (ψ (ptA 2 a q)), algebraMap Cc K (ψ (ptB 2 (-1) b q)))
        then algebraMap Cc K (ψ (ρ (fibI q) (fibK q))) else 0 := by
    intro α β hβ hβp
    by_cases hex : ∃ q, (α, β) = Pt q
    · obtain ⟨q, hq⟩ := hex
      rw [Finset.sum_eq_single q (fun q' _ hq' ↦ if_neg fun h ↦ hq' (hPtinj (h.symm.trans hq)))
        (fun h ↦ absurd (Finset.mem_univ q) h), if_pos hq]
      obtain ⟨hα, hβe⟩ := Prod.ext_iff.mp hq
      simp only [hPt] at hα hβe
      by_cases hi : fibI q = i₀
      · have := hsk (fibK q : ℕ) α β hβ hβp (by rw [hα, ptA, hi]; rfl)
          (by rw [hβe, ptB, hi]; rfl)
        rw [this, hβe, show ρ (fibI q) (fibK q) = (-1) ^ (fibK q : ℕ) * b i₀ * κ (sk (fibK q)) by
          simp only [hρ, if_pos hi]]
        simp only [ptB, hi, hψ', RingHom.comp_apply, map_mul]
      · have h1 := hfIi (fibI q) hi
        rw [h1]
        subst hα hβe
        have hr := SL.res_simple (K := K) (by rw [hSn2]) Finset.univ (ψ (cR (fibI q)))
          (ψ (a (fibI q))) (fun j ↦ (Ns (fibI q) j).map ψ) (fun j ↦ (Hs (fibI q) j).map ψ)
          (algebraMap Cc K (ψ (ptB 2 (-1) b q))) hβ hβp (fun j _ ↦ by
            rw [Polynomial.map_map, eval_map, show (algebraMap Cc K) (ψ (a (fibI q))) =
              ((algebraMap Cc K).comp ψ) (a (fibI q)) from rfl, eval₂_hom]
            exact (map_ne_zero_iff _ (algebraMap Cc K).injective).mpr
              ((map_ne_zero_iff _ ψ.injective).mpr (hHs (fibI q) hi j)))
        refine hr.trans ?_
        simp only [hρ, if_neg hi, ptB, map_mul]
    · rw [Finset.sum_eq_zero (fun q _ ↦ if_neg fun h ↦ hex ⟨q, h⟩), hfI0]
      refine SL.res_frac_reg Finset.univ _ _ α β hβ hβp fun j _ ↦ ?_
      intro h0
      -- `α` is a root of `t^E P^E ∏ (t − aᵢ)`
      have hd := Polynomial.map_dvd ψ' (hHdvd j)
      rw [Polynomial.map_map] at hd
      have h0' : ((H j).map (ψ'.comp κ)).eval α = 0 := by
        rw [Polynomial.map_map] at h0; exact h0
      have hroot : ((X ^ Ex * (toPoly P) ^ Ex * ∏ i, (X - Polynomial.C (a i))).map ψ').eval α = 0 := by
        obtain ⟨Q, hQ⟩ := hd
        rw [hQ, eval_mul, h0', zero_mul]
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod,
        Polynomial.map_sub, Polynomial.map_C, eval_mul, eval_pow, eval_X, eval_prod, eval_sub,
        eval_C] at hroot
      rcases mul_eq_zero.mp hroot with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · have hα0 : α = ψ' (a i₀) := by rw [pow_eq_zero_iff', hai₀, map_zero] at *; exact h2.1
          obtain ⟨q, hq⟩ := hfib α β hβp i₀ hα0
          exact hex ⟨q, hq⟩
        · have h3 := pow_eq_zero_iff'.mp h2
          have h4 : β ^ SL.n = 0 := by rw [hβp, hevK]; exact h3.1
          exact hβ (pow_eq_zero_iff (by rw [hSn2]; norm_num) |>.mp h4)
      · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h1
        obtain ⟨q, hq⟩ := hfib α β hβp i (sub_eq_zero.mp hi)
        exact hex ⟨q, hq⟩
  obtain ⟨Nn, hN1, hPN⟩ := abel_componentR SL hCc hxL ψ P hSn2 hSp' hdeg hcop hζ a b ha hb hbf fI
    sI c u' hu1 hu0 v hv heqA ρ hres ℓ zv hzρ
  exact hnt Nn hN1 hPN

end LogR

end Sup
