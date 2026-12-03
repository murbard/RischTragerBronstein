import RischTragerBronstein.Mixed.ConstPieceE

/-!
# A residue component moved by a checked principal divisor (a101)

On `√(e⁵ˣ − eˣ + 2)/(e²ˣ + 1)` (`y² = v⁵ − v + 2`, poles at `v = 0, ±i`, all with ordinates `±√2`)
the only residue component is `Γ = 4 (0, √2) + 2 (i, −√2) + 2 (−i, −√2)` over `ℚ(i, √2)`, where the
reduced orders of the class are `192, 1482, 1626, …` at the primes `17, 41, 73, …` of degree 1: no
two of them below `400`, so a96's oracle over the field of the points gives no answer. But `y + √2`
vanishes at the five points `(a, −√2)`, `a⁵ − a = 0`, so
`Γ ~ Γ − 2 div(y + √2) + 2 div(v³ − v) = 6 (0, √2) + 2 (1, √2) + 2 (−1, √2)`, a divisor over
`ℚ(√2)`, where the orders are `26` at `7` and `98` at `47`.

* `PrincipalMulN.combine`: on one list of points, `ma` and `mb` principal (`s = 1`) and
  `x ma + y mb = mc` (integers `x`, `y`) give `mc` principal (the proof of
  `PrincipalMulN.lincomb` with three multiplicity functions).
* `torsMove prop tors f n l`: `prop` proposes extra points and three multiplicity lists `h₁`,
  `h₂`, `g'` on the points of `l` followed by the extra points; checked: the extra points on the
  curve, all the points distinct, `g + h₂ = g' + h₁` pointwise (`g` the multiplicities of `l`,
  `0` on the extra points), `h₁` and `h₂` principal (the linear-algebra test `supPrincipalC`);
  then `tors` on `g'`. **`torsMove_spec`**: `TorsNegSpec` is preserved (`N g` principal ⇒
  `N g' = N g + N h₂ − N h₁` principal).
* `torsOrNeg`, `torsOrNeg_spec`: the negative answers of two oracles in turn.
* `PM.propose` (untrusted): for each ordinate `b` of a point of positive multiplicity with an
  irrational abscissa, the roots of `f − b²` in the field (bounded factorization); when the
  irrational ones all carry the same multiplicity `k` in `Γ`, `k div(y − b)` is taken off and
  `k div(v − a)` added for each rational root `a`.
* `supPtsM` (a96's `supPtsNFast` with the oracle `torsOrNeg torsSubNFast (torsMove … torsSubNFast)`),
  **`supPtsM_sound`**; `kumSupPtsM`, **`kumSupPtsM_spec`**, `certRNPM`, **`rawSoundN_certPM`**,
  `Uni.uDecideSHM`, **`uDecideSHM_spec`**, `Uni.uDecideQ4M`, **`uDecideQ4M_spec`**,
  `Uni.uDecideCM`, **`uDecideCM_spec`**: `uDecideCNFast` with the move as a second oracle
  (the same answers where `uDecideCNFast` answers, with the same work); only *not elementary*.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField
open Differential.SuperData

namespace Sup

/-! ### Combinations of principal divisors on one list of points -/

section Combine

variable {F : Type*} [Field F] [PerfectField F]

/-- **Integer combinations of principal divisors on one list of points.** -/
theorem PrincipalMulN.combine (f : F[X]) {n : ℕ} (hn : 0 < n) (hsq : Squarefree f)
    (hd : 0 < f.natDegree) (hcop : Nat.Coprime n f.natDegree) (hnF : (n : F) ≠ 0)
    {r : ℕ} (α β : Fin r → F) (hP : Function.Injective fun q ↦ (α q, β q))
    (hβ : ∀ q, β q ≠ 0) (hβf : ∀ q, β q ^ n = f.eval (α q)) (ma mb mc : Fin r → ℕ) (x y : ℤ)
    (hc : ∀ q, x * (ma q : ℤ) + y * (mb q : ℤ) = (mc q : ℤ))
    (ha : PrincipalMulN f n f.natDegree α β ma 1) (hb : PrincipalMulN f n f.natDegree α β mb 1) :
    PrincipalMulN f n f.natDegree α β mc 1 := by
  classical
  set S := stdSuper F f n hn hsq hd hnF with hS
  set Kb := AlgebraicClosure F
  set ι := algebraMap F Kb with hι_def
  have hιi : Function.Injective ι := ι.injective
  have hcopS : Nat.Coprime S.n S.p.natDegree := hcop
  have hpt : ∀ c d : F, d ^ n = f.eval c → (ι d) ^ S.n = (S.p.map ι).eval (ι c) :=
    fun c d h ↦ by
      show (ι d) ^ n = (f.map ι).eval (ι c)
      rw [← map_pow, h, eval_map, eval₂_hom]
  have hdiv : ∀ m : Fin r → ℕ, PrincipalMulN f n f.natDegree α β m 1 → ∃ W : F[X][X],
      S.elemW W ≠ 0 ∧ S.IsIntegralS Kb (S.elemW W) ∧
      (∀ q, S.ordAt Kb (S.elemW W) (ι (α q)) (ι (β q)) = m q) ∧
      (∀ a b : Kb, b ^ S.n = (S.p.map ι).eval a → (∀ q, (a, b) ≠ (ι (α q), ι (β q))) →
        S.ordAt Kb (S.elemW W) a b = 0) ∧
      S.ordInf Kb (S.elemW W) = -((∑ q, m q : ℕ) : ℤ) := by
    intro m ⟨W, hW0, hWs, hWv⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := S.divisor_of_vanish (K := Kb) hcopS α β (fun q ↦ 1 * m q) hP
      hβ hβf W hW0 (by rw [← Finset.mul_sum]; exact hWs) hWv
    refine ⟨W, h1, h2, fun q ↦ by rw [h3 q]; push_cast; ring, h4, ?_⟩
    rw [h5]
    simp
  obtain ⟨Wa, hGa0, -, hGaq, hGaz, hGainf⟩ := hdiv ma ha
  obtain ⟨Wb, hGb0, -, hGbq, hGbz, hGbinf⟩ := hdiv mb hb
  set G := S.elemW Wa ^ x * S.elemW Wb ^ y with hG_def
  have hG0 : G ≠ 0 := mul_ne_zero (zpow_ne_zero _ hGa0) (zpow_ne_zero _ hGb0)
  have hGo : ∀ a' b' : Kb, b' ^ S.n = (S.p.map ι).eval a' →
      S.ordAt Kb G a' b' = x * S.ordAt Kb (S.elemW Wa) a' b' +
        y * S.ordAt Kb (S.elemW Wb) a' b' := by
    intro a' b' hv
    rw [hG_def, S.ordAt_mul hv (zpow_ne_zero _ hGa0) (zpow_ne_zero _ hGb0), S.ordAt_zpow hv,
      S.ordAt_zpow hv]
  have hGq : ∀ q, S.ordAt Kb G (ι (α q)) (ι (β q)) = mc q := by
    intro q
    rw [hGo _ _ (hpt _ _ (hβf q)), hGaq, hGbq, ← hc]
  have hGint : S.IsIntegralS Kb G := by
    intro a' b' hv
    by_cases hA : ∃ q, (a', b') = (ι (α q), ι (β q))
    · obtain ⟨q, hq⟩ := hA
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hq
      rw [hGq]; positivity
    · push_neg at hA
      rw [hGo _ _ hv, hGaz _ _ hv hA, hGbz _ _ hv hA]; simp
  obtain ⟨φ, hφ⟩ := S.ordInf_hom (K := Kb) hcopS
  have hsum : x * ((∑ q, ma q : ℕ) : ℤ) + y * ((∑ q, mb q : ℕ) : ℤ) = ((∑ q, mc q : ℕ) : ℤ) := by
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ hc q
  have hGinf : -((∑ q, mc q : ℕ) : ℤ) ≤ S.ordInf Kb G := by
    rw [hG_def, S.ordInf_mul hcopS (zpow_ne_zero _ hGa0) (zpow_ne_zero _ hGb0),
      hφ (S.elemW Wa ^ x), order_hom_zpow, hφ (S.elemW Wb ^ y), order_hom_zpow, ← hφ, ← hφ,
      hGainf, hGbinf, ← hsum]
    linarith
  obtain ⟨W, hWG, hW0, hWs⟩ := S.elem_repr (K := Kb) hcopS G hG0 hGint _ hGinf
  have hWW : ∀ i, S.n ≤ i → W.coeff i = 0 := by
    intro i hi
    by_contra h0
    obtain ⟨a', ha'⟩ : ∃ a', (W.coeff i).coeff a' ≠ 0 := by
      by_contra h1; push_neg at h1; exact h0 (Polynomial.ext h1)
    have := (hWs i a' ha').1
    omega
  refine ⟨W, hW0, fun j a h ↦ by rw [one_mul]; exact hWs j a h, fun q ↦ ?_⟩
  have hβK : ι (β q) ≠ 0 := (map_ne_zero_iff _ hιi).mpr (hβ q)
  have h1 := (S.le_ordAt_iff_vanish W hWW (by rw [hWG]; exact hG0) _ _ hβK (hpt _ _ (hβf q))
    (1 * mc q)).mp (by rw [hWG, hGq]; push_cast; simp)
  obtain ⟨V, hV⟩ := exists_branchN f hn (IsUnit.mk0 _ (mul_ne_zero hnF (pow_ne_zero _ (hβ q))))
    (hβf q) (1 * mc q)
  exact vanishAtN_of_map ι hιi hn (hV.mono (Nat.le_succ _)) (S.unit_branch _ hβK) h1

/-- `s m` principal at `1` is `m` principal at `s`. -/
lemma principalMulN_one_iff {R : Type*} [CommRing R] (f : R[X]) (n d : ℕ) {r : ℕ}
    (α β : Fin r → R) (m : Fin r → ℕ) (s : ℕ) :
    PrincipalMulN f n d α β (fun q ↦ s * m q) 1 ↔ PrincipalMulN f n d α β m s := by
  unfold PrincipalMulN
  simp only [one_mul, ← Finset.mul_sum]

end Combine

/-! ### The oracle on a moved divisor -/

/-- A vanishing of order `0` holds always. -/
lemma vanishAtN_zero {R : Type*} [CommRing R] (f : R[X]) (n : ℕ) (W : R[X][X]) (α β : R) :
    VanishAtN f n W α β 0 :=
  ⟨Polynomial.C β, ⟨by simp, by simp⟩, by simp⟩

/-- **The proposal**: extra points and three multiplicity lists on the points of the divisor
followed by the extra points. -/
structure MoveProp (K : Type*) where
  ext : List (K × K)
  h1 : List ℕ
  h2 : List ℕ
  g' : List ℕ

section Move

variable {K : Type*} [Field K] [DecidableEq K]

/-- The points of `l` followed by the extra points. -/
def movePts (l : List (K × K × ℕ)) (P : MoveProp K) : List (K × K) :=
  l.map (fun t ↦ (t.1, t.2.1)) ++ P.ext

/-- The multiplicities of `l`, then `0` on the extra points. -/
def moveG (l : List (K × K × ℕ)) (i : ℕ) : ℕ := if i < l.length then (l.getD i (0, 0, 0)).2.2 else 0

/-- **The torsion oracle on a moved divisor** (negative answers only). -/
def torsMove (prop : List (K × K × ℕ) → Option (MoveProp K))
    (tors : List (K × K × ℕ) → Option (Option ℕ)) (fK : CPoly K) (n : ℕ)
    (l : List (K × K × ℕ)) : Option (Option ℕ) :=
  match prop l with
  | none => none
  | some P =>
    let pts := movePts l P
    let αP : Fin pts.length → K := fun i ↦ (pts.get i).1
    let βP : Fin pts.length → K := fun i ↦ (pts.get i).2
    let h1 : Fin pts.length → ℕ := fun i ↦ P.h1.getD i 0
    let h2 : Fin pts.length → ℕ := fun i ↦ P.h2.getD i 0
    let g' : Fin pts.length → ℕ := fun i ↦ P.g'.getD i 0
    if squarefreeCheck fK && decide (fK.getD (fK.length - 1) 0 ≠ 0) &&
        decide (0 < fK.length - 1) && decide (Nat.Coprime n (fK.length - 1)) && decide (0 < n) &&
        decide pts.Nodup &&
        P.ext.all (fun q ↦ decide (q.2 ≠ 0 ∧ q.2 ^ n = evalC fK q.1)) &&
        (List.finRange pts.length).all (fun i ↦ moveG l i + h2 i == g' i + h1 i) &&
        (supPrincipalC fK n (fK.length - 1) (gammaL αP βP h1 1) (1 * ∑ i, h1 i)).isSome &&
        (supPrincipalC fK n (fK.length - 1) (gammaL αP βP h2 1) (1 * ∑ i, h2 i)).isSome then
      match tors (gammaL αP βP g' 1) with
      | some none => some none
      | _ => none
    else none

variable [CharZero K]

set_option maxHeartbeats 1600000 in
/-- **The oracle on a moved divisor is correct** (its negative answers). -/
theorem torsMove_spec (prop : List (K × K × ℕ) → Option (MoveProp K))
    {tors : List (K × K × ℕ) → Option (Option ℕ)} {fK : CPoly K} {n : ℕ}
    (htors : TorsNegSpec fK n tors) : TorsNegSpec fK n (torsMove prop tors fK n) := by
  intro r α β mq hv hinj h N hN hPN
  unfold torsMove at h
  split at h
  · cases h
  rename_i P _
  simp only at h
  split_ifs at h with hc
  split at h
  swap
  · cases h
  rename_i hin
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsqc, hlc⟩, hpd⟩, hcop⟩, hn⟩, hnd⟩, hext⟩, hrel⟩, hh1⟩, hh2⟩ := hc
  set l := gammaL α β mq 1 with hl
  set pts := movePts l P with hpts
  set αP : Fin pts.length → K := fun i ↦ (pts.get i).1 with hαP
  set βP : Fin pts.length → K := fun i ↦ (pts.get i).2 with hβP
  set h1 : Fin pts.length → ℕ := fun i ↦ P.h1.getD i 0 with hh1d
  set h2 : Fin pts.length → ℕ := fun i ↦ P.h2.getD i 0 with hh2d
  set g' : Fin pts.length → ℕ := fun i ↦ P.g'.getD i 0 with hg'd
  set gU : Fin pts.length → ℕ := fun i ↦ moveG l i with hgU
  have hsq : Squarefree (toPoly fK) := squarefreeCheck_sound hsqc
  have hdeg : (toPoly fK).natDegree = fK.length - 1 := natDegree_of_last hlc
  have hlen : l.length = r := by simp [hl, gammaL]
  have hptslen : pts.length = r + P.ext.length := by simp [hpts, movePts, hlen]
  -- the points of `l` inside `pts`
  have hget_l : ∀ (i : Fin pts.length) (hi : (i : ℕ) < r),
      pts.get i = (α ⟨i, hi⟩, β ⟨i, hi⟩) := by
    intro i hi
    simp only [hpts, movePts, List.get_eq_getElem]
    rw [List.getElem_append_left (by simp [hlen, hi])]
    simp [hl, gammaL]
  have hget_e : ∀ (i : Fin pts.length) (hi : r ≤ (i : ℕ)), pts.get i ∈ P.ext := by
    intro i hi
    simp only [hpts, movePts, List.get_eq_getElem]
    rw [List.getElem_append_right (by simp [hlen]; omega)]
    exact List.getElem_mem _
  have hgU_l : ∀ (i : Fin pts.length) (hi : (i : ℕ) < r), gU i = mq ⟨i, hi⟩ := by
    intro i hi
    simp only [hgU, moveG, hlen, if_pos hi]
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hi)]
    simp [hl, gammaL]
  have hgU_e : ∀ (i : Fin pts.length) (hi : r ≤ (i : ℕ)), gU i = 0 := by
    intro i hi
    simp only [hgU, moveG, hlen]
    rw [if_neg (by omega)]
  -- the points are on the curve, distinct
  have hvP : ∀ i, βP i ≠ 0 ∧ βP i ^ n = (toPoly fK).eval (αP i) := by
    intro i
    by_cases hi : (i : ℕ) < r
    · simp only [hαP, hβP, hget_l i hi]
      exact hv _
    · have hm := hext _ (hget_e i (by omega))
      simp only [hαP, hβP]
      exact ⟨hm.1, by rw [hm.2, evalC_eq]⟩
  have hinjP : Function.Injective fun i ↦ (αP i, βP i) := by
    intro i j hij
    simp only [hαP, hβP, Prod.mk.eta] at hij
    exact (List.Nodup.get_inj_iff hnd).mp hij
  have hΓ : ∀ i, (n : K) * βP i ^ (n - 1) ≠ 0 ∧ βP i ^ n = (CPoly.toPoly fK).eval (αP i) :=
    fun i ↦ ⟨mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ (hvP i).1), (hvP i).2⟩
  -- `h₁`, `h₂` principal
  have hP1 : PrincipalMulN (toPoly fK) n (fK.length - 1) αP βP h1 1 :=
    (principalMulN_iff_test fK hn _ αP βP h1 hΓ 1).mpr hh1
  have hP2 : PrincipalMulN (toPoly fK) n (fK.length - 1) αP βP h2 1 :=
    (principalMulN_iff_test fK hn _ αP βP h2 hΓ 1).mpr hh2
  -- `N g` principal on `pts`
  have hPU : PrincipalMulN (toPoly fK) n (fK.length - 1) αP βP gU N := by
    obtain ⟨W, hW0, hWs, hWv⟩ := hPN
    have hsum : ∑ i, gU i = ∑ q, mq q := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ moveG l i) pts.length, hptslen,
        Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range P.ext.length)
          (fun k _ ↦ by simp [moveG, hlen]), add_zero,
        ← Fin.sum_univ_eq_sum_range (fun i ↦ moveG l i) r]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [moveG, hlen, if_pos q.2]
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact q.2)]
      simp [hl, gammaL]
    refine ⟨W, hW0, fun j a ha ↦ by rw [hsum]; exact hWs j a ha, fun i ↦ ?_⟩
    by_cases hi : (i : ℕ) < r
    · simp only [hαP, hβP, hget_l i hi, hgU_l i hi]
      exact hWv _
    · rw [hgU_e i (by omega), mul_zero]
      exact vanishAtN_zero _ _ _ _ _
  -- the combination `N g' = N g + N h₂ − N h₁`
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd0 : 0 < (toPoly fK).natDegree := by rw [hdeg]; exact hpd
  have hcop' : Nat.Coprime n (toPoly fK).natDegree := by rw [hdeg]; exact hcop
  rw [← hdeg] at hP1 hP2 hPU
  have hA := (principalMulN_one_iff _ _ _ αP βP gU N).mpr hPU
  have hB := PrincipalMulN.combine (toPoly fK) hn hsq hd0 hcop' hnK αP βP hinjP
    (fun i ↦ (hvP i).1) (fun i ↦ (hvP i).2) (fun i ↦ N * gU i) h2 (fun i ↦ N * gU i + N * h2 i)
    1 N (fun i ↦ by push_cast; ring) hA hP2
  have hC := PrincipalMulN.combine (toPoly fK) hn hsq hd0 hcop' hnK αP βP hinjP
    (fun i ↦ (hvP i).1) (fun i ↦ (hvP i).2) (fun i ↦ N * gU i + N * h2 i) h1 (fun i ↦ N * g' i)
    1 (-(N : ℤ)) (fun i ↦ by
      have := hrel i
      have h' : (gU i : ℤ) + h2 i = g' i + h1 i := by exact_mod_cast this
      push_cast
      linear_combination (N : ℤ) * h') hB hP1
  have hD := (principalMulN_one_iff _ _ _ αP βP g' N).mp hC
  rw [hdeg] at hD
  exact htors _ αP βP g' hvP hinjP hin N hN hD

end Move

/-- The negative answers of two oracles in turn. -/
def torsOrNeg {K : Type*} (t₁ t₂ : List (K × K × ℕ) → Option (Option ℕ)) :
    List (K × K × ℕ) → Option (Option ℕ) := fun l ↦
  match t₁ l with
  | some none => some none
  | _ => t₂ l

lemma torsOrNeg_spec {K : Type*} [Field K] {f : CPoly K} {n : ℕ}
    {t₁ t₂ : List (K × K × ℕ) → Option (Option ℕ)} (h₁ : TorsNegSpec f n t₁)
    (h₂ : TorsNegSpec f n t₂) : TorsNegSpec f n (torsOrNeg t₁ t₂) := by
  intro r α β mq hv hinj h
  unfold torsOrNeg at h
  split at h
  · rename_i h1
    exact h₁ r α β mq hv hinj h1
  · exact h₂ r α β mq hv hinj h

/-! ### The proposal (untrusted) -/

namespace PM

variable (M : CPoly ℚ) [Fact (Irreducible (toPoly M))]

/-- The roots in `ℚ[θ]/(M)` of `h` (Trager's norm, the bounded factorization), or `none`. -/
def rootsB (h : CPoly (NF M)) : Option (List (NF M)) :=
  let hs := sqfreePart (trim h)
  (List.range 12).findSome? fun i : ℕ ↦
    let s : ℚ := (i : ℚ) + 1
    let N := normPoly M hs s
    if squarefreeCheck N then
      (ZFB.factorZB (toZP N)).map fun facs ↦ facs.filterMap fun Mz ↦
        let F : CPoly ℚ := Mz.map fun a : ℤ ↦ (a : ℚ)
        let G := trim (egcd hs (shiftQ M F ((s : NF M) * gen M))).1
        if degT G = 1 then some (-(G.getD 0 0) / G.getD 1 0) else none
    else none

/-- A rational element (a constant representative). -/
def isRat (a : NF M) : Bool := (CPoly.trim a.1).length ≤ 1

/-- Add `k` to the multiplicity of `P` in the list `which` (`1`: `h₁`, else `h₂`), the point
appended when new. -/
def bump (st : List (NF M × NF M) × List ℕ × List ℕ) (P : NF M × NF M) (k : ℕ) (which : ℕ) :
    List (NF M × NF M) × List ℕ × List ℕ :=
  let (pts, h1, h2) := st
  match pts.findIdx? (· == P) with
  | some i =>
    if which = 1 then (pts, h1.modify i (· + k), h2) else (pts, h1, h2.modify i (· + k))
  | none =>
    if which = 1 then (pts ++ [P], h1 ++ [k], h2 ++ [0]) else (pts ++ [P], h1 ++ [0], h2 ++ [k])

/-- **The proposal**: for each ordinate `b` of a point of positive multiplicity with an
irrational abscissa, the roots `Z` of `f − b²` (all in the field); when the irrational ones
carry one multiplicity `k` in `Γ`, `h₁ += k div₀(y − b)` (the points `(a, b)`, `a ∈ Z`) and
`h₂ += k div₀(v − a)` for each rational `a ∈ Z` (the points `(a, ±b)`); `g' = g + h₂ − h₁`. -/
def propose (f : CPoly ℚ) (l : List (NF M × NF M × ℕ)) : Option (MoveProp (NF M)) := do
  let fK := liftK (K := NF M) f
  let bad := l.filter fun t ↦ t.2.2 != 0 && !isRat M t.1
  if bad.isEmpty then none
  let levels := (bad.map fun t ↦ t.2.1).dedup
  let init : List (NF M × NF M) × List ℕ × List ℕ :=
    (l.map fun t ↦ (t.1, t.2.1), l.map fun _ ↦ 0, l.map fun _ ↦ 0)
  let st ← levels.foldlM (fun st b ↦ do
      let fb : CPoly (NF M) := match fK with
        | [] => [-(b * b)]
        | c :: cs => (c - b * b) :: cs
      let Z ← rootsB M fb
      if Z.length + 1 ≠ fK.length then none
      let irr := Z.filter fun a ↦ !isRat M a
      let rat := Z.filter fun a ↦ isRat M a
      let ks := irr.map fun a ↦
        ((l.find? fun t ↦ t.1 == a && t.2.1 == b).map fun t ↦ t.2.2).getD 0
      let k := ks.headD 0
      if k == 0 || ks.any (· != k) then none
      let st := Z.foldl (fun st a ↦ bump M st (a, b) k 1) st
      pure (rat.foldl (fun st a ↦ bump M (bump M st (a, b) k 2) (a, -b) k 2) st)) init
  let (pts, h1, h2) := st
  let g : List ℕ := l.map (·.2.2) ++ List.replicate (pts.length - l.length) 0
  let g' ← (List.range pts.length).mapM fun i ↦
    let v : ℤ := (g.getD i 0 : ℤ) + h2.getD i 0 - h1.getD i 0
    if v < 0 then none else some v.toNat
  pure ⟨pts.drop l.length, h1, h2, g'⟩

end PM

/-! ### The route -/

/-- **a96's `supPtsNFast` with the move as a second oracle**: a component not certified of
infinite order over the subfield of its points is moved by a proposed principal divisor
(`PM.propose`, checked by `torsMove`) and tried again over the subfield of the new points. -/
def supPtsM (M f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (rts ods : List (CPoly ℚ))
    (B np maxOrd : ℕ) : Bool :=
  if hM : Kron.irredQ M = true then
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    let TU := (adaptBasis (Kron.degC M) (PF.residuesR M f A D rts ods)).getD ([], [])
    letI : QCoords (NF M) := coordsOf M TU.1 TU.2
    superFrontPtsN (liftK (K := NF M) f) 2 (-1)
      (torsOrNeg (torsSubNFast M f 2 B np maxOrd)
        (torsMove (PM.propose M f) (torsSubNFast M f 2 B np maxOrd) (liftK (K := NF M) f) 2))
      (fun _ ↦ rts.map (NFC.mk M)) (PF.nthL M ods) (A.map (liftK (K := NF M)))
      (liftK (K := NF M) D) (List.range (Kron.degC M))
  else false

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`supPtsM` is sound.** -/
theorem supPtsM_sound (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (M f : CPoly ℚ) (hy : y ^ 2 = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (rts ods : List (CPoly ℚ)) (B np maxOrd : ℕ)
    (ι0 : ∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc)
    (h : supPtsM M f A D rts ods B np maxOrd = true) :
    ¬ HasElementaryIntegral (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  unfold supPtsM at h
  split_ifs at h with hM
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  simp only at h
  letI : QCoords (NF M) := coordsOf M
    ((adaptBasis (Kron.degC M) (PF.residuesR M f A D rts ods)).getD ([], [])).1
    ((adaptBasis (Kron.degC M) (PF.residuesR M f A D rts ods)).getD ([], [])).2
  let ι : NF M →+* Kc := ι0
  have hyK : y ^ 2 = aeval x ((toPoly (liftK (K := NF M) f)).map ι) := by
    rw [map_liftK_comp]; exact hy
  have hsub : TorsNegSpec (liftK (K := NF M) f) 2 (torsSubNFast M f 2 B np maxOrd) := by
    rw [torsSubNFast_eq]; exact torsSubN_spec M f 2 B np maxOrd (by norm_num)
  have hspec := superFrontPtsN_sound hC x y hx ι (liftK (K := NF M) f) (by norm_num) hyK hgen
    (IsPrimitiveRoot.neg_one 0 (by norm_num)) _
    (torsOrNeg_spec hsub (torsMove_spec (PM.propose M f) hsub)) _ _ _ _ _ h
  have hA : ∀ j, (toPoly ((A.map (liftK (K := NF M))).getD j [])).map ι =
      (toPoly (A.getD j [])).map (algebraMap ℚ Kc) := fun j ↦ by
    rw [show ([] : CPoly (NF M)) = liftK (K := NF M) [] from rfl, List.getD_map, map_liftK_comp]
  simpa only [hA, map_liftK_comp] using hspec

end Sup

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC GenAnti

universe u

/-- **On the curve `y² = p`**: the field of the poles built by `PF.buildField`, then `supPtsM`;
answers only *not elementary*. -/
def kumSupPtsM (p : CPoly ℚ) (e : EE) (cap B np maxOrd : ℕ) : Option Bool :=
  (kumData 2 p e).bind fun AD ↦
    match PF.buildField cap p AD.2 with
    | some (M, rts, ods) => if supPtsM M p AD.1 AD.2 rts ods B np maxOrd then some false else none
    | none => none

theorem kumSupPtsM_spec {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
    [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (p : CPoly ℚ) (e : EE) (cap B np maxOrd : ℕ) (ans : Bool)
    (h : kumSupPtsM p e cap B np maxOrd = some ans)
    (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC 2 p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  simp only at hf
  split at hf
  swap
  · cases hf
  rename_i M rts ods _
  split_ifs at hf with hs
  cases hf
  have hM : Irreducible (toPoly M) := by
    unfold supPtsM at hs
    split_ifs at hs with hM
    exact Kron.irredQ_sound M hM
  exact kum_transfer 2 p e A D hd M hM false
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      iff_of_false (by simp) (supPtsM_sound hC x y hx M p hy hg A D rts ods B np maxOrd
        (@ι0) hs)) T hn hgen

/-- **The raw run** on a square root of odd degree with constant coefficients. -/
def certRNPM (cap B np maxOrd : ℕ) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (n = 2) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf &&
      decide ((trim p).length % 2 = 0) then
    kumSupPtsM p t cap B np maxOrd
  else none

theorem rawSoundN_certPM (cap B np maxOrd : ℕ) : RawSoundN.{u} (certRNPM cap B np maxOrd) := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNPM at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hn, hsqc⟩, hlen⟩, hnf⟩, -⟩ := hok
  subst hn
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  exact raw_of_tree 2 (by norm_num) p hsq hdeg t hnf d
    (fun T hn' hg' ↦ kumSupPtsM_spec p t cap B np maxOrd d h T hn' hg') hC hconst x y hx hy hgen

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front

/-- **`uDecideSHNFast` with the move** (one square root of odd degree with constant
coefficients, poles over a number field). -/
def uDecideSHM (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run (certRNPM 8 400 12 400) e
  | _ => none

/-- `uDecideQ4NFast` with `uDecideSHM`. -/
def uDecideQ4M (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 2 a] =>
    (polyOf a).bind fun q ↦
      (Q4.quartProp (CPoly.trim q) (.root 2 a)).bind fun d ↦
        biratRun uDecideSHM (.root 2 a) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 e
  | _ => none

/-- **`uDecideCNFast` with the move** (`g(v)/v`, `uDecideE0G`). -/
def uDecideCM (e : UE) : Option Bool :=
  uDecideE0G (fun e₀ ↦ (uDecideQ4M e₀).orElse fun _ ↦ uDecideSHM e₀) e

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideSHM` is correct.** -/
theorem uDecideSHM_spec (e : UE) (ans : Bool) (h : uDecideSHM e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSHM at h
  split at h
  · exact Prep.run_spec _ (rawSoundN_certPM 8 400 12 400) _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **`uDecideQ4M` is correct.** -/
theorem uDecideQ4M_spec (e : UE) (ans : Bool) (h : uDecideQ4M e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideQ4M at h
  split at h
  · obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact biratRun_spec uDecideSHM
      (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
        uDecideSHM_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
      _ _ _ _ _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **`uDecideCM` is correct** (the shape of `uDecideS_spec`; it answers only *not
elementary*). -/
theorem uDecideCM_spec (e : UE) (ans : Bool) (h : uDecideCM e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideE0G_spec (fun e₀ ↦ (uDecideQ4M e₀).orElse fun _ ↦ uDecideSHM e₀)
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦ by
      rcases orElse_some_T h' with h1 | h1
      · exact uDecideQ4M_spec e₀ ans' h1 hC' hc' x' ρ' hx' hR' hG'
      · exact uDecideSHM_spec e₀ ans' h1 hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
