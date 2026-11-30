import RischTragerBronstein.Mixed.Ell3Cert

/-!
# Relations between a divisor and a fibre on `y³ = p(x)`: the certificate is sound and complete

Rational data as in `Ell3PM` over a field `F` (`ζ ∈ F` a primitive cube root of unity), with a set
`E` of indices whose points all lie over the same rational point `P₀ = e` of `W : Y² = X³ + B`
(the fibre over `t = 0` in the application), and multiplicities `N mᵢ` off `E`, `aᵢ` on `E`.

* `uCode`, `vCode`, `eCode`: the codes of `U = ∑ mᵢ u_{jᵢ} P₀ᵢ`, `V = ∑ mᵢ v_{jᵢ} P₀ᵢ`, `e`;
* **`rel3_sound`**: if `cert3` passes, no `N ≥ 1`, `a` make the divisor principal;
* **`rel3_complete`**: if no `N ≥ 1`, `a` make it principal and the fibre contains points with
  `j ≡ 0, 1, 2`, then `cert3` passes at every large level.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine FFHeight

namespace Ell3

/-- The code of `P₀ = (a₂r, a₂²t + a₂a₁/2)`. -/
def p0c (a2 a1 t r : ℚ) : Option (ℚ × ℚ) := some (a2 * r, a2 ^ 2 * t + Differential.SuperData.hC3 a2 a1)

/-- The sum of a list of point codes. -/
def sumQ (l : List (Option (ℚ × ℚ))) : Option (ℚ × ℚ) := l.foldr addQ none

lemma sumQ_spec (B : ℚ) {ι : Type*} (l : List ι) (g : ι → Option (ℚ × ℚ))
    (G : ι → (WS B).Point) (h : ∀ i ∈ l, RelC 0 B (g i) (G i)) :
    RelC 0 B (sumQ (l.map g)) (l.map G).sum := by
  induction l with
  | nil => simp only [List.map_nil, sumQ, List.foldr_nil, List.sum_nil]; trivial
  | cons a l ih =>
    simp only [List.map_cons, sumQ, List.foldr_cons, List.sum_cons]
    exact addQ_spec B (h a (List.mem_cons_self ..)) (ih fun i hi ↦ h i (List.mem_cons_of_mem _ hi))

/-- The code of `U` (`w = 1`) or `V` (`w = 2`). -/
def uvCode (a2 a1 : ℚ) {R : ℕ} (t r : Fin R → ℚ) (j : Fin R → ℕ) (md : Fin R → ℕ) (w : ℕ) :
    Option (ℚ × ℚ) :=
  sumQ ((List.finRange R).map fun i ↦
    zsmulQ ((md i : ℤ) * (if w = 1 then (cUV (j i)).1 else (cUV (j i)).2)) (p0c a2 a1 (t i) (r i)))

section Spec

variable (a2 a1 a0 : ℚ) (hB : Differential.SuperData.B3 a2 a1 a0 ≠ 0) {R : ℕ} (t r : Fin R → ℚ)
  (j : Fin R → ℕ) (hon : ∀ i, r i ^ 3 = a2 * t i ^ 2 + a1 * t i + a0)

lemma p0c_spec (t r : ℚ) (h : r ^ 3 = a2 * t ^ 2 + a1 * t + a0) :
    RelC 0 (Differential.SuperData.B3 a2 a1 a0) (p0c a2 a1 t r) (p0 a2 a1 a0 hB t r h) :=
  ⟨rfl, rfl⟩

lemma uCode_spec (md : Fin R → ℕ) :
    RelC 0 (Differential.SuperData.B3 a2 a1 a0) (uvCode a2 a1 t r j md 1)
      (uQ a2 a1 a0 hB t r j hon md) := by
  rw [uvCode, uQ, Fin.sum_univ_def]
  exact sumQ_spec _ _ _ _ fun i _ ↦ by
    simp only [if_true]
    exact zsmulQ_spec _ (p0c_spec a2 a1 a0 hB _ _ (hon i)) _

lemma vCode_spec (md : Fin R → ℕ) :
    RelC 0 (Differential.SuperData.B3 a2 a1 a0) (uvCode a2 a1 t r j md 2)
      (vQ a2 a1 a0 hB t r j hon md) := by
  rw [uvCode, vQ, Fin.sum_univ_def]
  exact sumQ_spec _ _ _ _ fun i _ ↦ by
    simp only [show (2 : ℕ) ≠ 1 by norm_num, if_false]
    exact zsmulQ_spec _ (p0c_spec a2 a1 a0 hB _ _ (hon i)) _

/-! ### Linearity in the multiplicities -/

variable (isE : Fin R → Prop) [DecidablePred isE] (tE rE : ℚ)
  (hEon : rE ^ 3 = a2 * tE ^ 2 + a1 * tE + a0)
  (hE : ∀ i, isE i → t i = tE ∧ r i = rE)

/-- The multiplicities `N mᵢ` off `E`, `aᵢ` on `E`. -/
def multE (N : ℕ) (md av : Fin R → ℕ) : Fin R → ℕ := fun i ↦ if isE i then av i else N * md i

include hE in
lemma uQ_multE (N : ℕ) (md av : Fin R → ℕ) (hmd : ∀ i, isE i → md i = 0) :
    uQ a2 a1 a0 hB t r j hon (multE isE N md av) =
      (N : ℤ) • uQ a2 a1 a0 hB t r j hon md +
        (∑ i, if isE i then (av i : ℤ) * (cUV (j i)).1 else 0) • p0 a2 a1 a0 hB tE rE hEon := by
  rw [uQ, uQ, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [multE]
  split_ifs with hi
  · obtain ⟨h1, h2⟩ := hE i hi
    rw [hmd i hi]
    have : p0 a2 a1 a0 hB (t i) (r i) (hon i) = p0 a2 a1 a0 hB tE rE hEon := by
      simp only [p0, h1, h2]
    rw [this]; simp
  · rw [zero_smul, add_zero, smul_smul]; congr 1; push_cast; ring

include hE in
lemma vQ_multE (N : ℕ) (md av : Fin R → ℕ) (hmd : ∀ i, isE i → md i = 0) :
    vQ a2 a1 a0 hB t r j hon (multE isE N md av) =
      (N : ℤ) • vQ a2 a1 a0 hB t r j hon md +
        (∑ i, if isE i then (av i : ℤ) * (cUV (j i)).2 else 0) • p0 a2 a1 a0 hB tE rE hEon := by
  rw [vQ, vQ, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [multE]
  split_ifs with hi
  · obtain ⟨h1, h2⟩ := hE i hi
    rw [hmd i hi]
    have : p0 a2 a1 a0 hB (t i) (r i) (hon i) = p0 a2 a1 a0 hB tE rE hEon := by
      simp only [p0, h1, h2]
    rw [this]; simp
  · rw [zero_smul, add_zero, smul_smul]; congr 1; push_cast; ring

end Spec

/-! ### Soundness and completeness at the level of principal divisors -/

section Main

variable {F : Type*} [Field F] [CharZero F] (ζF : F) (hζF : ζF ^ 2 + ζF + 1 = 0) (a2 a1 a0 : ℚ)
  (ha2 : a2 ≠ 0) (hB : Differential.SuperData.B3 a2 a1 a0 ≠ 0) {R : ℕ} (t r : Fin R → ℚ)
  (j : Fin R → ℕ) (hr0 : ∀ i, r i ≠ 0) (hon : ∀ i, r i ^ 3 = a2 * t i ^ 2 + a1 * t i + a0)
  (hinj : Function.Injective fun i ↦ ((t i : F), (r i : F) * ζF ^ j i))
  (isE : Fin R → Prop) [DecidablePred isE] (tE rE : ℚ)
  (hEon : rE ^ 3 = a2 * tE ^ 2 + a1 * tE + a0)
  (hE : ∀ i, isE i → t i = tE ∧ r i = rE) (md : Fin R → ℕ) (hmd : ∀ i, isE i → md i = 0)

include hζF ha2 hB hr0 hon hinj hEon hE hmd in
/-- **Soundness**: a passing certificate excludes every relation `N D + ∑ aₖ Eₖ ∼ 0`, `N ≥ 1`. -/
theorem rel3_sound {kmax : ℕ}
    (hc : cert3 kmax (Differential.SuperData.B3 a2 a1 a0) (uvCode a2 a1 t r j md 1)
      (uvCode a2 a1 t r j md 2) (p0c a2 a1 tE rE) = true)
    (N : ℕ) (hN : 1 ≤ N) (av : Fin R → ℕ) :
    ¬ Sup.PrincipalMulN (quadF F a2 a1 a0) 3 2 (fun i ↦ (t i : F))
      (fun i ↦ (r i : F) * ζF ^ j i) (multE isE N md av) 1 := by
  intro hpm
  obtain ⟨h1, h2⟩ := pm3_sound ζF hζF a2 a1 a0 ha2 hB t r j hr0 hon hinj _ hpm
  rw [uQ_multE a2 a1 a0 hB t r j hon isE tE rE hEon hE N md av hmd] at h1
  rw [vQ_multE a2 a1 a0 hB t r j hon isE tE rE hEon hE N md av hmd] at h2
  exact cert3_sound hB (uCode_spec a2 a1 a0 hB t r j hon md) (vCode_spec a2 a1 a0 hB t r j hon md)
    (p0c_spec a2 a1 a0 hB tE rE hEon) hc N hN _ _ ⟨h1, h2⟩

lemma cUV_zero : cUV 0 = (1, 0) := rfl
lemma cUV_one : cUV 1 = (0, 1) := rfl
lemma cUV_two : cUV 2 = (-1, -1) := rfl

include hζF ha2 hB hr0 hon hinj hEon hE hmd in
/-- **Completeness**: without a relation, and with points of the fibre at `j = 0, 1, 2`, the
certificate passes at every large level. -/
theorem rel3_complete (e0 e1 e2 : Fin R) (he0 : isE e0) (he1 : isE e1) (he2 : isE e2)
    (hj0 : j e0 = 0) (hj1 : j e1 = 1) (hj2 : j e2 = 2)
    (hno : ∀ N : ℕ, 1 ≤ N → ∀ av : Fin R → ℕ,
      ¬ Sup.PrincipalMulN (quadF F a2 a1 a0) 3 2 (fun i ↦ (t i : F))
        (fun i ↦ (r i : F) * ζF ^ j i) (multE isE N md av) 1) :
    ∃ K0, ∀ k, K0 ≤ k → cert3 k (Differential.SuperData.B3 a2 a1 a0) (uvCode a2 a1 t r j md 1)
      (uvCode a2 a1 t r j md 2) (p0c a2 a1 tE rE) = true := by
  refine cert3_complete hB (uCode_spec a2 a1 a0 hB t r j hon md)
    (vCode_spec a2 a1 a0 hB t r j hon md) (p0c_spec a2 a1 a0 hB tE rE hEon) ?_
  rintro N hN α β ⟨hU, hV⟩
  have h01 : e0 ≠ e1 := fun h ↦ by rw [h, hj1] at hj0; exact absurd hj0 (by norm_num)
  have h02 : e0 ≠ e2 := fun h ↦ by rw [h, hj2] at hj0; exact absurd hj0 (by norm_num)
  have h12 : e1 ≠ e2 := fun h ↦ by rw [h, hj2] at hj1; exact absurd hj1 (by norm_num)
  set M0 : ℕ := α.natAbs + β.natAbs with hM0
  set av : Fin R → ℕ := fun i ↦
    if i = e0 then (α + M0).toNat else if i = e1 then (β + M0).toNat else if i = e2 then M0 else 0
    with hav
  apply hno N hN av
  refine pm3_complete ζF hζF a2 a1 a0 ha2 hB t r j hr0 hon hinj _ ?_ ?_
  · rw [uQ_multE a2 a1 a0 hB t r j hon isE tE rE hEon hE N md av hmd]
    have hs : (∑ i, if isE i then (av i : ℤ) * (cUV (j i)).1 else 0) = α := by
      have hterm : ∀ i, (if isE i then (av i : ℤ) * (cUV (j i)).1 else 0) =
          (if i = e0 then α + M0 else 0) + (if i = e2 then -(M0 : ℤ) else 0) := by
        intro i
        by_cases i0 : i = e0
        · subst i0
          have : 0 ≤ α + M0 := by omega
          simp [he0, hav, hj0, cUV_zero, h02, Int.toNat_of_nonneg this]
        · by_cases i1 : i = e1
          · subst i1; simp [he1, hav, hj1, cUV_one, i0, h12]
          · by_cases i2 : i = e2
            · subst i2; simp [he2, hav, hj2, cUV_two, i0, i1]
            · simp [hav, i0, i1, i2]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      simp
    rw [hs]; exact hU
  · rw [vQ_multE a2 a1 a0 hB t r j hon isE tE rE hEon hE N md av hmd]
    have hs : (∑ i, if isE i then (av i : ℤ) * (cUV (j i)).2 else 0) = β := by
      have hterm : ∀ i, (if isE i then (av i : ℤ) * (cUV (j i)).2 else 0) =
          (if i = e1 then β + M0 else 0) + (if i = e2 then -(M0 : ℤ) else 0) := by
        intro i
        by_cases i0 : i = e0
        · subst i0; simp [he0, hav, hj0, cUV_zero, h01, h02]
        · by_cases i1 : i = e1
          · subst i1
            have : 0 ≤ β + M0 := by omega
            simp [he1, hav, hj1, cUV_one, i0, h12, Int.toNat_of_nonneg this]
          · by_cases i2 : i = e2
            · subst i2; simp [he2, hav, hj2, cUV_two, i0, i1]
            · simp [hav, i0, i1, i2]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      simp
    rw [hs]; exact hV

end Main

end Ell3
