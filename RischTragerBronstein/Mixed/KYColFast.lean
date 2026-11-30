import RischTragerBronstein.Mixed.KYRelCodes

/-!
# The column code `kyColM` for cube roots, by the adjugate

`kyColM` computes `Dⱼ/g`, the `ỹʲ`-coordinate of `W′/W` on `ỹⁿ = Â` over `K_{m+1} ⊗ N`, by the
extended gcd of `W` and `ỹⁿ − Â` (with a division of `W′ s` by `ỹⁿ − Â`). Over `K_{m+1} ⊗ N`
(rational functions of `t` over `Kₘ ⊗ N`, every operation normalized by a gcd) this is slow: about
9 s on the Mac mini for a witness of `t`-degree 3 (the vectors
`(eˣ + 1)(5eˣ − 1)∛(5e²ˣ + 2eˣ + 1)/(2(eˣ − 1)(5e²ˣ + 2eˣ + 1))` of `tests/slow.txt`).

For `n = 3` the inverse of `W = w₀ + w₁ỹ + w₂ỹ²` modulo `ỹ³ − a` is `U/Nm` with the adjugate
`U = (w₀² − a w₁w₂) + (a w₂² − w₀w₁) ỹ + (w₁² − w₀w₂) ỹ²` and the norm
`Nm = w₀ u₀ + a (w₁ u₂ + w₂ u₁)` (`W U ≡ Nm`), so `Dⱼ/g = (W′ U mod (ỹ³ − a))ⱼ / Nm`, where only
the coordinate `j` of the product is needed: a handful of products instead of a gcd.

* `kyColMF`: this computation when `n = 3`, `W` has `ỹ`-degree `< 3`, `j ∈ {1, 2}` and `Nm ≠ 0`;
  `kyColM` otherwise.
* **`kyColMF_eq`**: `kyColMF = kyColM` (the remainders of `W′ s` and `W′ U` modulo `ỹ³ − a` are
  proportional, by uniqueness of the remainder).
* `kySolveRCF` (`kySolveRC` with `kyColMF`), **`kySolveRCF_eq`**: `kySolveRCF = kySolveRC`.
-/

open Polynomial CPoly

set_option linter.unusedSectionVars false

namespace Curves.MT

open Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

section Column

variable (m : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
  [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))]

/-- The coordinates of a witness over `K_{m+1} ⊗ N` (as in `kyColM`). -/
def kyWK (W : BPoly (NFM Fc m M)) : CPoly (NFM Fc (m + 1) M) :=
  (W.map (kyCoords Fc ks m M (M.length - 1))).map fun cf ↦ NFK.mk _ (cf.map (trC Fc (m + 1)))

/-- The coefficients of `W′ + (i/n)(Â′/Â) W` over `K_{m+1} ⊗ N` (as in `kyColM`). -/
def kyWdK (n : ℕ) (Ah : GPoly (LC m)) (W : BPoly (NFM Fc m M)) : CPoly (NFM Fc (m + 1) M) :=
  let O := MO Fc ks (m + 1)
  let Wc : List (List (LC (m + 1))) := W.map (kyCoords Fc ks m M (M.length - 1))
  let Ahc := pcP Fc ks m Ah
  let r := O.mul (mcst Fc ks (m + 1) (1 / n)) (O.mul (O.deriv Ahc) (O.inv Ahc))
  let Wd : List (List (LC (m + 1))) := (List.range Wc.length).map fun i ↦
    (Wc.getD i []).map fun c ↦ O.add (O.deriv c) (O.mul (O.mul (mcst Fc ks (m + 1) i) r) c)
  Wd.map fun cf ↦ NFK.mk _ (cf.map (trC Fc (m + 1)))

/-- `Â` over `K_{m+1} ⊗ N`. -/
def kyAK (Ah : GPoly (LC m)) : NFM Fc (m + 1) M := embM Fc (m + 1) M (trC Fc (m + 1) (pcP Fc ks m Ah))

/-- `ỹⁿ − Â`. -/
def kyMK (n : ℕ) (a : NFM Fc (m + 1) M) : CPoly (NFM Fc (m + 1) M) :=
  (-a) :: (List.replicate (n - 1) 0 ++ [1])

/-- The output of `kyColM` for the value `c` of `Dⱼ/g`: the codes of the coordinates of `zʲ c`. -/
def kyOut (z : LC m) (j : ℕ) (c : NFM Fc (m + 1) M) : List (LC (m + 1)) :=
  (List.range (M.length - 1)).map fun f ↦ normC Fc (m + 1) (unTr Fc (m + 1)
    ((embM Fc (m + 1) M (trC Fc (m + 1) (pcP Fc ks m [powC (MO Fc ks m) z j])) * c).1.getD f 0))

/-- `kyColM` in terms of the pieces above. -/
lemma kyColM_eq_def (n : ℕ) (Ah : GPoly (LC m)) (z : LC m) (j : ℕ) (W : BPoly (NFM Fc m M)) :
    kyColM Fc ks m n M Ah z j W =
      if (CPoly.trim (CPoly.egcd (kyWK Fc ks m M W) (kyMK Fc m M n (kyAK Fc ks m M Ah))).1).length = 1
      then some (kyOut Fc ks m M z j
        ((CPoly.divMod (CPoly.mul (kyWdK Fc ks m M n Ah W)
          (CPoly.egcd (kyWK Fc ks m M W) (kyMK Fc m M n (kyAK Fc ks m M Ah))).2.1)
          (kyMK Fc m M n (kyAK Fc ks m M Ah))).2.getD j 0 *
          ((CPoly.trim (CPoly.egcd (kyWK Fc ks m M W)
            (kyMK Fc m M n (kyAK Fc ks m M Ah))).1).getD 0 1)⁻¹))
      else none := rfl

/-- The norm `w₀ u₀ + a (w₁ u₂ + w₂ u₁)` of `w₀ + w₁ỹ + w₂ỹ²` modulo `ỹ³ − a`. -/
def nmL {R : Type*} [Field R] (WK : CPoly R) (a : R) : R :=
  let w0 := WK.getD 0 0
  let w1 := WK.getD 1 0
  let w2 := WK.getD 2 0
  w0 * (w0 * w0 - a * (w1 * w2)) + a * (w1 * (w1 * w1 - w0 * w2) + w2 * (a * (w2 * w2) - w0 * w1))

/-- The coordinate `j ∈ {1, 2}` of `(v₀ + v₁ỹ + v₂ỹ²) U` modulo `ỹ³ − a`, `U` the adjugate of `W`. -/
def djL {R : Type*} [Field R] (j : ℕ) (WK WdK : CPoly R) (a : R) : R :=
  let w0 := WK.getD 0 0
  let w1 := WK.getD 1 0
  let w2 := WK.getD 2 0
  let v0 := WdK.getD 0 0
  let v1 := WdK.getD 1 0
  let v2 := WdK.getD 2 0
  let u0 := w0 * w0 - a * (w1 * w2)
  let u1 := a * (w2 * w2) - w0 * w1
  let u2 := w1 * w1 - w0 * w2
  if j = 1 then v0 * u1 + v1 * u0 + a * (v2 * u2) else v0 * u2 + v1 * u1 + v2 * u0

/-- The adjugate `(u₀, u₁, u₂)` of `w₀ + w₁ỹ + w₂ỹ²` modulo `ỹ³ − a`. -/
def adjL {R : Type*} [Field R] (WK : CPoly R) (a : R) : R × R × R :=
  let w0 := WK.getD 0 0
  let w1 := WK.getD 1 0
  let w2 := WK.getD 2 0
  (w0 * w0 - a * (w1 * w2), a * (w2 * w2) - w0 * w1, w1 * w1 - w0 * w2)

/-- `nmL` from the adjugate. -/
def nmU {R : Type*} [Field R] (WK : CPoly R) (a : R) (u : R × R × R) : R :=
  WK.getD 0 0 * u.1 + a * (WK.getD 1 0 * u.2.2 + WK.getD 2 0 * u.2.1)

/-- `djL` from the adjugate. -/
def djU {R : Type*} [Field R] (j : ℕ) (WdK : CPoly R) (a : R) (u : R × R × R) : R :=
  if j = 1 then WdK.getD 0 0 * u.2.1 + WdK.getD 1 0 * u.1 + a * (WdK.getD 2 0 * u.2.2)
  else WdK.getD 0 0 * u.2.2 + WdK.getD 1 0 * u.2.1 + WdK.getD 2 0 * u.1

lemma nmU_adjL {R : Type*} [Field R] (WK : CPoly R) (a : R) : nmU WK a (adjL WK a) = nmL WK a :=
  rfl

lemma djU_adjL {R : Type*} [Field R] (j : ℕ) (WK WdK : CPoly R) (a : R) :
    djU j WdK a (adjL WK a) = djL j WK WdK a := rfl

/-- The adjugate computation on the coordinates `WK`, `WdK` and `a = Â` (the adjugate computed
once). -/
def kyColMG (n : ℕ) (Ah : GPoly (LC m)) (z : LC m) (j : ℕ) (W : BPoly (NFM Fc m M))
    (WK WdK : CPoly (NFM Fc (m + 1) M)) (a : NFM Fc (m + 1) M) : Option (List (LC (m + 1))) :=
  let u := adjL WK a
  let nm := nmU WK a u
  if nm = 0 then kyColM Fc ks m n M Ah z j W
  else some (kyOut Fc ks m M z j (djU j WdK a u * nm⁻¹))

/-- **The column code by the adjugate** (`n = 3`; `kyColM` otherwise). -/
def kyColMF (n : ℕ) (Ah : GPoly (LC m)) (z : LC m) (j : ℕ) (W : BPoly (NFM Fc m M)) :
    Option (List (LC (m + 1))) :=
  if n = 3 ∧ W.length ≤ 3 ∧ (j = 1 ∨ j = 2) then
    kyColMG Fc ks m M n Ah z j W (kyWK Fc ks m M W) (kyWdK Fc ks m M n Ah W) (kyAK Fc ks m M Ah)
  else kyColM Fc ks m n M Ah z j W

end Column

section Alg

variable {R : Type*} [Field R]

/-- A list of length `≤ 3` as a polynomial. -/
lemma toPoly_len3 (l : CPoly R) (h : l.length ≤ 3) :
    toPoly l = C (l.getD 0 0) + C (l.getD 1 0) * X + C (l.getD 2 0) * X ^ 2 := by
  match l, h with
  | [], _ => simp
  | [a], _ => simp
  | [a, b], _ => simp only [toPoly_cons, toPoly_nil]; simp
  | [a, b, c], _ => simp only [toPoly_cons, toPoly_nil]; simp; ring

lemma toPoly_kyMK3 (a : R) : toPoly ((-a) :: (List.replicate (3 - 1) 0 ++ [1]) : CPoly R) =
    X ^ 3 - C a := by
  simp [List.replicate]
  ring

lemma coeff3_one (c0 c1 c2 : R) : (C c0 + C c1 * X + C c2 * X ^ 2).coeff 1 = c1 := by
  simp [coeff_X, coeff_C, coeff_X_pow]

lemma coeff3_two (c0 c1 c2 : R) : (C c0 + C c1 * X + C c2 * X ^ 2).coeff 2 = c2 := by
  simp [coeff_X, coeff_C, coeff_X_pow]

/-- **The adjugate step**: with `G = s W + t (X³ − a)` a gcd of `W` and `X³ − a`, `W U ≡ Nm` and
`Nm ≠ 0`, the remainders of `W′ s` and of `W′ U` modulo `X³ − a` are proportional:
`Nm · (W′ s mod) = g · (W′ U mod)`, `G = C g`, `g ≠ 0`. -/
lemma adj_step (P Pd S T G Qd D : R[X]) (w0 w1 w2 v0 v1 v2 a : R)
    (hP : P = C w0 + C w1 * X + C w2 * X ^ 2) (hPd : Pd = C v0 + C v1 * X + C v2 * X ^ 2)
    (hbez : S * P + T * (X ^ 3 - C a) = G) (hG1 : G ∣ P) (hG2 : G ∣ X ^ 3 - C a)
    (hdiv : Pd * S = Qd * (X ^ 3 - C a) + D) (hD : D.degree < 3)
    (hNm : w0 * (w0 * w0 - a * (w1 * w2)) + a * (w1 * (w1 * w1 - w0 * w2) +
      w2 * (a * (w2 * w2) - w0 * w1)) ≠ 0) :
    ∃ g : R, g ≠ 0 ∧ G = C g ∧
      (w0 * (w0 * w0 - a * (w1 * w2)) + a * (w1 * (w1 * w1 - w0 * w2) +
        w2 * (a * (w2 * w2) - w0 * w1))) • D =
      g • (C (v0 * (w0 * w0 - a * (w1 * w2)) + a * (v1 * (w1 * w1 - w0 * w2) +
          v2 * (a * (w2 * w2) - w0 * w1))) +
        C (v0 * (a * (w2 * w2) - w0 * w1) + v1 * (w0 * w0 - a * (w1 * w2)) +
          a * (v2 * (w1 * w1 - w0 * w2))) * X +
        C (v0 * (w1 * w1 - w0 * w2) + v1 * (a * (w2 * w2) - w0 * w1) +
          v2 * (w0 * w0 - a * (w1 * w2))) * X ^ 2) := by
  set u0 := w0 * w0 - a * (w1 * w2) with hu0
  set u1 := a * (w2 * w2) - w0 * w1 with hu1
  set u2 := w1 * w1 - w0 * w2 with hu2
  set Nm := w0 * u0 + a * (w1 * u2 + w2 * u1) with hNmd
  set U : R[X] := C u0 + C u1 * X + C u2 * X ^ 2 with hU
  set MK : R[X] := X ^ 3 - C a with hMK
  have hMKm : MK.Monic := by
    rw [hMK]; exact monic_X_pow_sub_C a (by norm_num)
  have hMKd : MK.degree = 3 := by
    rw [hMK, degree_X_pow_sub_C (by norm_num)]; rfl
  have hMK0 : MK ≠ 0 := hMKm.ne_zero
  -- `W U ≡ Nm`
  have hWU : P * U = C Nm + MK * (C (w1 * u2 + w2 * u1) + C (w2 * u2) * X) := by
    rw [hP, hU, hMK, hNmd, hu0, hu1, hu2]
    simp only [map_add, map_sub, map_mul]
    ring
  -- `G` is a non-zero constant
  have hG0 : G ≠ 0 := by
    rintro rfl
    exact hMK0 (zero_dvd_iff.mp hG2)
  have hGN : G ∣ C Nm := by
    have : C Nm = P * U - MK * (C (w1 * u2 + w2 * u1) + C (w2 * u2) * X) := by
      rw [hWU]; ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_left hG1 _) (dvd_mul_of_dvd_left hG2 _)
  have hGdeg : G.natDegree = 0 := by
    have := natDegree_le_of_dvd hGN (by rw [Ne, C_eq_zero]; exact hNm)
    rw [natDegree_C] at this
    omega
  obtain ⟨g, hg⟩ : ∃ g, G = C g := ⟨G.coeff 0, eq_C_of_natDegree_eq_zero hGdeg⟩
  have hg0 : g ≠ 0 := by rintro rfl; exact hG0 (by rw [hg, C_0])
  refine ⟨g, hg0, hg, ?_⟩
  -- the remainder of `W′ U`
  set R' : R[X] := C (v0 * u0 + a * (v1 * u2 + v2 * u1)) + C (v0 * u1 + v1 * u0 + a * (v2 * u2)) * X +
    C (v0 * u2 + v1 * u1 + v2 * u0) * X ^ 2 with hR'
  have hPdU : Pd * U = (C (v1 * u2 + v2 * u1) + C (v2 * u2) * X) * MK + R' := by
    rw [hPd, hU, hMK, hR']
    simp only [map_add, map_sub, map_mul]
    ring
  -- `MK ∣ Nm D − g R'`
  have hkey : MK ∣ C Nm * D - C g * R' := by
    have e1 : (Pd * S) * (P * U) = (Pd * U) * (S * P) := by ring
    rw [hdiv, hWU, hPdU, show S * P = G - T * MK by rw [← hbez]; ring, hg] at e1
    refine ⟨(C (v1 * u2 + v2 * u1) + C (v2 * u2) * X) * (C g - T * MK) - R' * T -
      Qd * C Nm - Qd * MK * (C (w1 * u2 + w2 * u1) + C (w2 * u2) * X) -
      D * (C (w1 * u2 + w2 * u1) + C (w2 * u2) * X), ?_⟩
    linear_combination e1
  have hdeg : (C Nm * D - C g * R').degree < MK.degree := by
    rw [hMKd]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · rw [degree_C_mul hNm]; exact hD
    · rw [degree_C_mul hg0, hR']
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt (lt_of_le_of_lt (degree_add_le _ _)
        (max_lt (lt_of_le_of_lt degree_C_le (by decide)) ?_)) ?_)
      · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by decide)
      · exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by decide)
  have h0 := eq_zero_of_dvd_of_degree_lt hkey hdeg
  rw [smul_eq_C_mul, smul_eq_C_mul]
  linear_combination h0

end Alg

section ColEq

/-- **The adjugate computation over a field**: for `W`, `W′` of length `≤ 3`, `MK = X³ − a` and a
non-zero norm, the gcd of `W` and `MK` is a constant and the coordinate `j` of `W′ s mod MK`
divided by it is `djL / nmL`. -/
lemma colAlg {R : Type*} [Field R] [DecidableEq R] (WK WdK MK : CPoly R) (a : R) (j : ℕ)
    (hW : WK.length ≤ 3) (hWd : WdK.length ≤ 3) (hMK : toPoly MK = X ^ 3 - C a)
    (hj : j = 1 ∨ j = 2) (hNm : nmL WK a ≠ 0) :
    (CPoly.trim (CPoly.egcd WK MK).1).length = 1 ∧
      (CPoly.divMod (CPoly.mul WdK (CPoly.egcd WK MK).2.1) MK).2.getD j 0 *
        ((CPoly.trim (CPoly.egcd WK MK).1).getD 0 1)⁻¹ = djL j WK WdK a * (nmL WK a)⁻¹ := by
  set e := CPoly.egcd WK MK with he
  have hbez := CPoly.egcd_spec WK MK
  rw [← he, hMK] at hbez
  obtain ⟨hG1, hG2⟩ := CPoly.egcd_dvd WK MK
  rw [← he, hMK] at hG2
  rw [← he] at hG1
  have hdivs := CPoly.divMod_spec (CPoly.mul WdK e.2.1) MK
  rw [toPoly_mul, hMK] at hdivs
  have hDdeg := CPoly.divMod_degree_lt (CPoly.mul WdK e.2.1) MK
    (by rw [hMK]; exact (monic_X_pow_sub_C a (by norm_num)).ne_zero)
  rw [hMK, degree_X_pow_sub_C (by norm_num)] at hDdeg
  obtain ⟨g, hg0, hgG, hprop⟩ := adj_step (toPoly WK) (toPoly WdK) (toPoly e.2.1) (toPoly e.2.2)
    (toPoly e.1) (toPoly (CPoly.divMod (CPoly.mul WdK e.2.1) MK).1)
    (toPoly (CPoly.divMod (CPoly.mul WdK e.2.1) MK).2)
    (WK.getD 0 0) (WK.getD 1 0) (WK.getD 2 0) (WdK.getD 0 0) (WdK.getD 1 0) (WdK.getD 2 0) a
    (toPoly_len3 WK hW) (toPoly_len3 WdK hWd) hbez hG1 hG2
    hdivs (by exact_mod_cast hDdeg) hNm
  have htr : (CPoly.trim e.1).length = 1 := by
    have hne : CPoly.trim e.1 ≠ [] := fun h0 ↦ hg0 (by
      have := (CPoly.trim_eq_nil_iff e.1).mp h0
      rw [hgG] at this; exact C_eq_zero.mp this)
    rw [CPoly.length_trim hne, hgG, natDegree_C]
  have hg' : (CPoly.trim e.1).getD 0 1 = g := by
    have h1 := congrArg (fun P ↦ P.coeff 0) hgG
    simp only [coeff_C_zero] at h1
    rw [← h1, ← CPoly.toPoly_trim, CPoly.coeff_toPoly]
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp htr
    rw [hx]; rfl
  refine ⟨htr, ?_⟩
  rw [hg']
  have key : ∀ (Nm g Dc Dv : R), Nm ≠ 0 → g ≠ 0 → Nm * Dc = g * Dv → Dc * g⁻¹ = Dv * Nm⁻¹ := by
    intro Nm g Dc Dv h1 h2 h
    field_simp
    linear_combination h
  have hcj := congrArg (fun P ↦ P.coeff j) hprop
  simp only [coeff_smul, smul_eq_mul] at hcj
  rw [← CPoly.coeff_toPoly]
  rcases hj with rfl | rfl
  · rw [coeff3_one] at hcj
    exact key _ _ _ _ hNm hg0 hcj
  · rw [coeff3_two] at hcj
    exact key _ _ _ _ hNm hg0 hcj

variable (m : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
  [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))]

/-- **The column code by the adjugate is `kyColM`.** -/
theorem kyColMF_eq (n : ℕ) (Ah : GPoly (LC m)) (z : LC m) (j : ℕ) (W : BPoly (NFM Fc m M)) :
    kyColMF Fc ks m M n Ah z j W = kyColM Fc ks m n M Ah z j W := by
  unfold kyColMF
  split_ifs with hc
  · obtain ⟨rfl, hW, hj⟩ := hc
    unfold kyColMG
    dsimp only
    rw [nmU_adjL, djU_adjL]
    split_ifs with hNm
    · rfl
    · have hWKl : (kyWK Fc ks m M W).length ≤ 3 := by
        rw [kyWK, List.length_map, List.length_map]; exact hW
      have hWdKl : (kyWdK Fc ks m M 3 Ah W).length ≤ 3 := by
        rw [kyWdK]
        simp only [List.length_map, List.length_range]
        exact hW
      obtain ⟨h1, h2⟩ := colAlg (kyWK Fc ks m M W) (kyWdK Fc ks m M 3 Ah W)
        (kyMK Fc m M 3 (kyAK Fc ks m M Ah)) (kyAK Fc ks m M Ah) j hWKl hWdKl
        (by unfold kyMK; exact toPoly_kyMK3 _) hj hNm
      rw [kyColM_eq_def, if_pos h1, h2]
  · rfl

end ColEq

/-- `kySolveRC` with the column code by the adjugate. -/
def kySolveRCF (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (z : LC m) (g0 : CPoly ℚ)
    (cands : List (ℕ × List ℕ)) : Option Bool :=
  let comps := (List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)
  match (comps.map (kyRelWit Fc ks m n j M g A B kt l cs zN gs z g0 cands)).allSome with
  | none => none
  | some Wbs =>
    match (Wbs.map fun p ↦ kyColMF Fc ks m M n A (MO Fc ks m).one j p.2.2).allSome with
    | none => none
    | some colss => some ((prdeC Fc ks lv (m + 1) (kpFr Fc ks m j n A)
        (((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) :: colss.flatten)).any
        fun r ↦ decide (r.1.getD 0 0 ≠ 0))

/-- **`kySolveRCF` is `kySolveRC`.** -/
theorem kySolveRCF_eq (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (z : LC m) (g0 : CPoly ℚ)
    (cands : List (ℕ × List ℕ)) :
    kySolveRCF Fc ks lv m n j g M zN gs A B kt l cs z g0 cands =
      kySolveRC Fc ks lv m n j g M zN gs A B kt l cs z g0 cands := by
  unfold kySolveRCF kySolveRC
  simp only [kyColMF_eq]
  rfl

end Curves.MT
