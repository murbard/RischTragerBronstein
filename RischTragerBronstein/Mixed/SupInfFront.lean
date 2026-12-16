import RischTragerBronstein.Mixed.SupInfRes
import RischTragerBronstein.Mixed.UnifiedSupG
import RischTragerBronstein.Algebraic.EllQuarticComplete

/-!
# The residue-free class on `yⁿ = p(x)` when `n ∣ j deg p`, the residues at infinity computed (a128)

`uDecideSG` (`super_decides_pow_gen`) decides `A/D + ∑ B_c y^{j_c}/p^{k_c}` when `n ∤ j_c deg p`
for every term: the residues at the places at infinity then vanish by degree. When `n ∣ j deg p`
(`∛` of a cubic or a sextic, `√` of a quartic or a sextic) they are numbers; here each is
computed over `ℚ` from truncations (`res_inf_cert`, `SupInfRes.lean`) and, when it is zero, the
same decision applies (`super_decides_pow_genR`): `∫ (sextic)^{−1/3}`, `∫ (sextic)^{−2/3}`,
`∫ (cubic)^{−2/3}` (holomorphic: not elementary), exact derivatives (elementary), in
milliseconds. A non-zero residue at infinity is left to the other deciders.

* `serInv`, `serRoot` (untrusted truncations), `infCheckQ` (the checks), **`infCheckQ_sound`**;
* `superOKGR`, `superFrontGR`, **`superFrontGR_spec`**, `kumFastGR`, **`kumFastGR_spec`**,
  `certRNGR`, **`rawSoundN_certGR`**, `Uni.uDecideSGR`, **`uDecideSGR_spec`**.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Polynomial Differential IntermediateField

namespace CPoly

/-! ### The checks at infinity over `ℚ` -/

/-- The inverse of a series with `P(0) ≠ 0`, modulo `Xᴹ` (untrusted). -/
def serInv (P : CPoly ℚ) (M : ℕ) : CPoly ℚ :=
  let p0 := P.getD 0 0
  (List.range M).foldl (fun (U : CPoly ℚ) k ↦
    if k = 0 then [p0⁻¹] else
      U ++ [-(((List.range k).map fun i ↦ P.getD (i + 1) 0 * U.getD (k - 1 - i) 0).sum) / p0]) []

/-- `Vᵏ`. -/
def ipow (V : CPoly ℚ) : ℕ → CPoly ℚ
  | 0 => [1]
  | k + 1 => mul (ipow V k) V

lemma toPoly_ipow (V : CPoly ℚ) (k : ℕ) : toPoly (ipow V k) = toPoly V ^ k := by
  induction k with
  | zero => simp [ipow]
  | succ k ih => rw [ipow, toPoly_mul, ih, pow_succ]

/-- An `n`-th root of a series with `P(0) = 1`, modulo `Xᴹ` (untrusted). -/
def serRoot (n : ℕ) (P : CPoly ℚ) (M : ℕ) : CPoly ℚ :=
  (List.range M).foldl (fun (V : CPoly ℚ) k ↦
    if k = 0 then [1] else
      V ++ [(P.getD k 0 - (ipow V n).getD k 0) / n]) []

/-- The coefficients below `M` vanish. -/
def lowZero (A : CPoly ℚ) (M : ℕ) : Bool := (List.range M).all fun i ↦ A.getD i 0 == 0

lemma dvd_of_lowZero {A : CPoly ℚ} {M : ℕ} (h : lowZero A M = true) : X ^ M ∣ toPoly A := by
  rw [Polynomial.X_pow_dvd_iff]
  intro i hi
  unfold lowZero at h
  rw [List.all_eq_true] at h
  have := h i (List.mem_range.mpr hi)
  rw [coeff_toPoly]
  simpa using this

/-- **The check at infinity** for the term `R yʲ/p`: `n ∤ d j`, or `R = 0`, or the coefficient of
`res_inf_cert` is out of range or zero on the truncations. -/
def infCheckQ (n j : ℕ) (p R : CPoly ℚ) : Bool :=
  let pt := trim p
  let d := pt.length - 1
  if pt = [] then false else
  if !decide ((n : ℤ) ∣ (d : ℤ) * j) then true else
  let Rt := trim R
  let q := d * j / n
  if Rt = [] then decide (d * j = n * q) else
  let r := Rt.length - 1
  if q + 1 + r < d then decide (d * j = n * q) else
  let k0 := q + 1 + r - d
  let M := k0 + 1
  let rp := pt.reverse
  let lc := lead pt
  let U := serInv rp M
  let V := serRoot n (smul lc⁻¹ rp) M
  decide (d * j = n * q) && lowZero (sub (mul rp U) [1]) M && decide (V.getD 0 0 = 1) &&
    lowZero (sub (smul lc (ipow V n)) rp) M &&
    decide ((mul (mul Rt.reverse U) (ipow V j)).getD k0 0 = 0)

/-- **Soundness of the check.** -/
theorem infCheckQ_sound {n j : ℕ} {p R : CPoly ℚ} (htr : trim p ≠ [])
    (h : infCheckQ n j p R = true) : InfOK n j (toPoly p) (toPoly R) := by
  obtain ⟨hdeg, hcf, hlc0⟩ := natDegree_toPoly_of_trim_ne_nil htr
  have hlc : (toPoly p).leadingCoeff = lead (trim p) := by
    rw [leadingCoeff, hdeg]; exact hcf
  have hrev : toPoly (trim p).reverse = (toPoly p).reverse := EllAlgo.toPoly_trim_reverse p htr
  unfold infCheckQ at h
  simp only [htr, if_false] at h
  by_cases hnd : ((n : ℤ) ∣ (((trim p).length - 1 : ℕ) : ℤ) * j)
  swap
  · left; rw [hdeg]; exact hnd
  simp only [hnd, decide_true, Bool.not_true, Bool.false_eq_true, if_false] at h
  right
  set d := (trim p).length - 1 with hd
  set q := d * j / n with hq
  have triv : d * j = n * q → (toPoly R = 0 ∨ q + 1 + (toPoly R).natDegree < d) →
      ∃ (q' : ℕ) (U V : ℚ[X]) (M : ℕ), (toPoly p).natDegree * j = n * q' ∧
        X ^ M ∣ (toPoly p).reverse * U - 1 ∧ V.coeff 0 = 1 ∧
        X ^ M ∣ Polynomial.C (toPoly p).leadingCoeff * V ^ n - (toPoly p).reverse ∧
        (toPoly R = 0 ∨ q' + 1 + (toPoly R).natDegree < (toPoly p).natDegree ∨
          ((toPoly p).natDegree ≤ q' + 1 + (toPoly R).natDegree ∧
            q' + 1 + (toPoly R).natDegree - (toPoly p).natDegree < M ∧
            ((toPoly R).reverse * U * V ^ j).coeff
              (q' + 1 + (toPoly R).natDegree - (toPoly p).natDegree) = 0)) := by
    intro hqd hR
    refine ⟨q, 0, 1, 0, by rw [hdeg]; exact hqd, by simp, by simp, by simp, ?_⟩
    rcases hR with h0 | h0
    · left; exact h0
    · right; left; rw [hdeg]; exact h0
  by_cases hRt : trim R = []
  · simp only [hRt, if_true, decide_eq_true_eq] at h
    exact triv h (Or.inl (by rw [← toPoly_trim, hRt]; rfl))
  simp only [hRt, if_false] at h
  obtain ⟨hRdeg, -, -⟩ := natDegree_toPoly_of_trim_ne_nil hRt
  by_cases hlt : q + 1 + ((trim R).length - 1) < d
  · simp only [hlt, if_true, decide_eq_true_eq] at h
    exact triv h (Or.inr (by rw [hRdeg]; exact hlt))
  simp only [hlt, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hqd, hU⟩, hV0⟩, hV⟩, hco⟩ := h
  refine ⟨q, toPoly (serInv (trim p).reverse (q + 1 + ((trim R).length - 1) - d + 1)),
    toPoly (serRoot n (smul (lead (trim p))⁻¹ (trim p).reverse)
      (q + 1 + ((trim R).length - 1) - d + 1)), q + 1 + ((trim R).length - 1) - d + 1,
    by rw [hdeg]; exact hqd, ?_, ?_, ?_, ?_⟩
  · have := dvd_of_lowZero hU
    rwa [toPoly_sub, toPoly_mul, hrev, show toPoly ([1] : CPoly ℚ) = 1 by simp] at this
  · rw [coeff_toPoly]; exact hV0
  · have := dvd_of_lowZero hV
    rw [toPoly_sub, toPoly_smul, toPoly_ipow, hrev] at this
    rw [hlc]; exact this
  · right; right
    rw [hRdeg, hdeg]
    refine ⟨by omega, by omega, ?_⟩
    rw [← EllAlgo.toPoly_trim_reverse R hRt, ← toPoly_ipow, ← toPoly_mul, ← toPoly_mul, coeff_toPoly]
    exact hco

/-- The side conditions: `p` squarefree of positive degree, `D ≠ 0`, and `0 < j < n`, `1 ≤ k`,
`n ∤ j deg p` for every term. -/
def superOKGR (n : ℕ) (p D : CPoly ℚ) (cs : List STerm) : Bool :=
  squarefreeCheck p && decide (2 ≤ (trim p).length) && !isZero D &&
    cs.all fun c ↦ decide (0 < c.1) && decide (c.1 < n) && decide (1 ≤ c.2.1) &&
      infCheckQ n c.1 p (supRed ((c.1 : ℚ) / n) p (supHerm c.1 n p c.2.2 c.2.1)).2

/-- **The decision** for `A/D + ∑_c B_c y^{j_c}/p^{k_c}` on `yⁿ = p`, any `gcd(n, deg p)`. -/
def superFrontGR (n : ℕ) (p D : CPoly ℚ) (cs : List STerm) : Option Bool :=
  if superOKGR n p D cs then
    match (cs.filter fun c ↦ !superTestG n p c).length with
    | 0 => some true
    | 1 => some false
    | _ => none
  else none

section Spec

open Differential IntermediateField

variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Correctness of `superFront`**: on `yⁿ = p(x)`, with `E = Kc(x, y)` and `Kc` the constants. -/
theorem superFrontGR_spec (hC : ∀ c : Kc, c′ = 0)
    (hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x y : E) (hx : x′ = 1)
    (n : ℕ) (p A D : CPoly ℚ) (cs : List STerm)
    (hy : y ^ n = aeval x ((toPoly p).map (algebraMap ℚ Kc))) (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯)
    (b : Bool) (h : superFrontGR n p D cs = some b) :
    HasElementaryIntegral (aeval x (toPoly A) / aeval x (toPoly D) +
      (cs.map (stermVal (Kc := Kc) x y p)).sum) ↔ b = true := by
  unfold superFrontGR at h
  split_ifs at h with hok
  simp only [superOKGR, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true]
    at hok
  obtain ⟨⟨⟨hsqc, hlen⟩, hDz⟩, hcs⟩ := hok
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : (toPoly p).natDegree = (trim p).length - 1 := by
    have hL := length_trim htr
    omega
  have hpd : 0 < (toPoly p).natDegree := by omega
  have hD : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hDz; cases hDz
  have hrat : HasElementaryIntegral (aeval x (toPoly A) / aeval x (toPoly D)) :=
    (Jac.hasElementaryIntegralIn_ratQ x hx _ _ hD).hasElementaryIntegral
  rw [add_comm, hasElementaryIntegral_add_iff_left hrat]
  have hterm : ∀ c ∈ cs, HasElementaryIntegral (stermVal (Kc := Kc) x y p c) ↔
      superTestG n p c = true := by
    intro c hc
    obtain ⟨⟨⟨hj0, hjn⟩, hk⟩, hnd⟩ := hcs c hc
    exact Differential.super_decides_pow_genR hC hCall x y hx (algebraMap ℚ Kc) n p hsq hpd hy hgen
      c.1 hj0 hjn c.2.1 hk c.2.2 (infCheckQ_sound htr hnd)
  obtain ⟨h0, h1⟩ := sum_terms_aux (stermVal (Kc := Kc) x y p) (superTestG n p) cs hterm
  split at h
  · rename_i hl
    cases h
    simpa using h0 hl
  · rename_i hl
    cases h
    simpa using h1 hl
  · cases h

end Spec

end CPoly

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

/-- **The fast decision** of `e` on `yⁿ = p(x)`, any `gcd(n, deg p)`. -/
def kumFastGR (n : ℕ) (p : CPoly ℚ) (e : EE) : Option Bool :=
  if 0 < n then
    (comp (kumC n p) e.nodesOf (ksOf (kumC n p) e) 0 e).bind fun c ↦
      match codeW (cvNorm (kumC n p) c) with
      | [] => none
      | _ :: Wt =>
        (termsFrom p (codeQ (cvNorm (kumC n p) c)) 1 Wt).bind fun cs ↦
          superFrontGR n p (codeQ (cvNorm (kumC n p) c)) cs
  else none

lemma superFrontGR_some_ne {n : ℕ} {p D : CPoly ℚ} {cs : List STerm} {b : Bool}
    (h : superFrontGR n p D cs = some b) : toPoly p ≠ 0 := by
  unfold superFrontGR at h
  split_ifs at h with hok
  simp only [superOKGR, Bool.and_eq_true] at hok
  exact (squarefreeCheck_sound hok.1.1.1).ne_zero

universe u

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of `kumFastG` is correct**, in every realization of the curve generating its
field. -/
theorem kumFastGR_spec (n : ℕ) (p : CPoly ℚ) (e : EE) (b : Bool) (h : kumFastGR n p e = some b)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hgen : ∀ z : L, z ∈ T.F 0) :
    HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) ↔ b = true := by
  unfold kumFastGR at h
  split_ifs at h with hn
  obtain ⟨c, hc, h1⟩ := Option.bind_eq_some_iff.mp h
  set a := cvNorm (kumC n p) c with ha
  rcases hW : codeW a with _ | ⟨W0, Wt⟩
  · rw [hW] at h1; cases h1
  rw [hW] at h1
  obtain ⟨cs, hcs, hsf⟩ := Option.bind_eq_some_iff.mp h1
  have hp0 : toPoly p ≠ 0 := superFrontGR_some_ne hsf
  have hpv : aeval T.S.x ((toPoly p).map (algebraMap ℚ Cc)) ≠ 0 :=
    aeval_x_ne_zero' T.S _ ((Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hp0)
  have hQv := aeval_codeQ_ne_zero T.S a
  -- the value of `e`
  have hval : evE (kumC n p) T e.nodesOf e = (cM T.hC T.S T.hx (kumC n p) T.hSF).sem a := by
    rw [← comp_spec (kumC n p) T e.nodesOf 0 T.mixHyp_zero.tr e c hc, ev_zero_code, ha]
    exact (sem_cvNorm T.hC T.S T.hx (kumC n p) T.hSF c).symm
  have hcw := eval_codeW T.hC T.S T.hx (kumC n p) T.hSF a
  rw [← evRH_toB, hW] at hcw
  have hev : evRH T.S (toB (W0 :: Wt)) =
      aeval T.S.x ((toPoly W0).map (algebraMap ℚ Cc)) + T.S.y * evRH T.S (toB Wt) := by
    rw [toB_cons, map_add, map_mul, evRH_C]
    congr 2
    simp [evRH]
  have hsum := termsFrom_sum T.S p (codeQ a) hpv Wt 1 cs hcs
  rw [pow_one] at hsum
  have hfin : evE (kumC n p) T e.nodesOf e =
      aeval T.S.x (toPoly W0) / aeval T.S.x (toPoly (codeQ a)) +
        (cs.map (stermVal (Kc := Cc) T.S.x T.S.y p)).sum := by
    rw [hval, ← aeval_map_algebraMap Cc T.S.x (toPoly W0),
      ← aeval_map_algebraMap Cc T.S.x (toPoly (codeQ a))]
    rw [hev, ← hsum] at hcw
    field_simp
    linear_combination -hcw
  -- the curve equation
  have hy : T.S.y ^ n = aeval T.S.x ((toPoly p).map (algebraMap ℚ Cc)) := by
    have hroot := T.S.root
    rw [T.hSF, toB_kumC n hn] at hroot
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      eval_sub, eval_pow, eval_X, eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      coe_mapRingHom] at hroot
    exact sub_eq_zero.mp hroot
  rw [hfin]
  exact superFrontGR_spec T.hC T.hconst T.S.x T.S.y T.hx n p W0 (codeQ a) cs hy
    (fun z ↦ hgen z) b hsf

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT Curves.MT.Front CPoly

universe w

/-- **The run of `kumFastG` on a radical curve** (raw form). -/
def certRNGR (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (0 < n) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf then
    kumFastGR n p t
  else none

theorem rawSoundN_certGR : RawSoundN.{w} certRNGR := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNGR at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hn, hsqc⟩, hlen⟩, hnf⟩ := hok
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  exact raw_of_tree n hn p hsq hdeg t hnf d
    (fun T _ hg' ↦ (kumFastGR_spec n p t d h T hg').symm) hC hconst x y hx hy hgen

/-- **The residue-free decision on `yⁿ = a(x)` with the residues at infinity computed.** -/
def uDecideSGR (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run certRNGR e
  | _ => none

universe u

/-- **`uDecideSGR` is correct.** -/
theorem uDecideSGR_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideSGR e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideSGR at h
  split at h
  · exact Prep.run_spec certRNGR rawSoundN_certGR _ e ans h hC hconst x ρ hx hR hG
  · cases h

end Uni
