import RischTragerBronstein.Mixed.MumSound

/-!
# Linear equivalence along a Cantor chain (a111)

On `y² = p(x)` over a perfect field `C` (`S : SuperData C L`, `S.n = 2`, `deg p` odd), with orders
`ordAt` at the points over an algebraically closed `K`:

* `eD K u v`: the divisor of a Mumford pair, `mult_a u` at `(a, v(a))`;
* `Valid S u v`: `u ≠ 0`, `u ∣ v² − p`, `u` coprime to `p` (no Weierstrass point);
* **`ordAt_mum`**: for `U ∣ A + B V` with the pole bounds (`2 deg A ≤ deg U`,
  `2 deg B + deg p ≤ deg U`), `A + B y` has divisor exactly `eD U V − (deg U)∞`;
* `ordAt_polyX_valid`: `u(x)` has divisor `eD u v + eD u (−v)`;
* `Rep S gam c u v`: some function has divisor `c · gam − eD u v` at the finite points (the class
  of `c Γ` is that of the Mumford pair `(u, v)`); **`rep_step`**: one checked Cantor step
  `D₁ + D₂ + ι D₃ = div(A + B y)` (with `U = u₁ u₂ u₃`, `V ≡ v₁, v₂, −v₃`) adds two of them;
* **`rep_final_pos`**: `Rep (eD U₀ V₀) m (const) _` gives `PrincipalMulN` of `m Γ` (`Γ` the points
  of `(U₀, V₀)` over `C`), by `elem_repr` and the degree theorem;
* **`rep_final_neg`**: `Rep (eD U₀ V₀) t u v` with `0 < deg u < deg p` forbids `PrincipalMulN` of
  `t Γ`: the quotient would be a polynomial in `x` with divisor `eD u v`, which is not symmetric.

No group law, no Jacobian: each step is a function of small degree, and the multiple `m Γ` with
`m` of order `p²` is certified by `O(log m)` such steps.
-/

open Polynomial IntermediateField

namespace Sup.MC

open Differential Differential.SuperData
open scoped Classical

section EDiv

variable {C : Type*} [Field C] (K : Type*) [Field K] [Algebra C K]

/-- The divisor of the Mumford pair `(u, v)`: `mult_a u` at `(a, v(a))`, `0` elsewhere. -/
noncomputable def eD (u v : C[X]) (a b : K) : ℤ :=
  if b = (v.map (algebraMap C K)).eval a then ((u.map (algebraMap C K)).rootMultiplicity a : ℤ)
  else 0

variable {K}

lemma eD_nonneg (u v : C[X]) (a b : K) : 0 ≤ eD K u v a b := by
  unfold eD; split_ifs <;> positivity

lemma eD_C (c : C) (v : C[X]) (a b : K) : eD K (Polynomial.C c) v a b = 0 := by
  unfold eD; split_ifs <;> simp [rootMultiplicity_C]

lemma eD_mul {u w : C[X]} (hu : u ≠ 0) (hw : w ≠ 0) (V : C[X]) (a b : K) :
    eD K (u * w) V a b = eD K u V a b + eD K w V a b := by
  unfold eD
  split_ifs
  · rw [Polynomial.map_mul, rootMultiplicity_mul (mul_ne_zero (Polynomial.map_ne_zero hu)
      (Polynomial.map_ne_zero hw))]
    push_cast; ring
  · simp

lemma root_of_mult {u : C[X]} {a : K} (h : (u.map (algebraMap C K)).rootMultiplicity a ≠ 0) :
    (u.map (algebraMap C K)).eval a = 0 := by
  have := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero h))
  exact this.2

lemma eD_congr {u V v : C[X]} (h : u ∣ V - v) (a b : K) : eD K u V a b = eD K u v a b := by
  by_cases hr : (u.map (algebraMap C K)).rootMultiplicity a = 0
  · unfold eD; simp [hr]
  · have ha := root_of_mult hr
    have hd : u.map (algebraMap C K) ∣ (V - v).map (algebraMap C K) := Polynomial.map_dvd _ h
    have h0 := eval_eq_zero_of_dvd_of_eval_eq_zero hd ha
    rw [Polynomial.map_sub, eval_sub, sub_eq_zero] at h0
    unfold eD; rw [h0]

/-- The multiplicity of `a` in `∏ (x − cⱼ)^{mⱼ}`. -/
lemma rootMult_prod {ι : Type*} (s : Finset ι) (c : ι → K) (m : ι → ℕ) (a : K) :
    ((∏ j ∈ s, (X - Polynomial.C (c j)) ^ m j).rootMultiplicity a : ℤ) =
      ∑ j ∈ s, if a = c j then (m j : ℤ) else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← Polynomial.C_1, rootMultiplicity_C]; rfl
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, rootMultiplicity_mul (mul_ne_zero
      (pow_ne_zero _ (X_sub_C_ne_zero _)) (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        pow_ne_zero _ (X_sub_C_ne_zero _)))]
    push_cast
    rw [ih]
    congr 1
    by_cases ha : a = c j
    · rw [if_pos ha, ha, rootMultiplicity_X_sub_C_pow]
    · rw [if_neg ha, rootMultiplicity_eq_zero]
      · rfl
      · intro hr
        apply ha
        have h1 : (a - c j) ^ m j = 0 := by simpa [IsRoot] using hr
        exact sub_eq_zero.mp (pow_eq_zero_iff'.mp h1).1

end EDiv

section Curve

variable {C L K : Type*} [Field C] [PerfectField C] [Field L] [Algebra C L]
variable [Field K] [Algebra C K] [IsAlgClosed K]

variable (S : SuperData C L)

local notation "ι" => algebraMap C K

/-- A Mumford pair without Weierstrass points. -/
def Valid (u v : C[X]) : Prop := u ≠ 0 ∧ u ∣ v ^ 2 - S.p ∧ IsCoprime u S.p

/-- **The class of `c Γ` is that of `(u, v)`**: a function with divisor `c gam − eD u v` at the
finite points. -/
def Rep (gam : K → K → ℤ) (c : ℕ) (u v : C[X]) : Prop :=
  ∃ G : C⟮S.x⟯⟮S.y⟯, G ≠ 0 ∧ ∀ a b : K, b ^ S.n = (S.p.map (algebraMap C K)).eval a →
    S.ordAt K G a b = c * gam a b - eD K u v a b

variable {S}

lemma valid_root {u v : C[X]} (h : Valid S u v) {a : K} (ha : (u.map ι).eval a = 0) :
    (S.p.map ι).eval a ≠ 0 ∧ ((v.map ι).eval a) ^ 2 = (S.p.map ι).eval a := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨s, t, hst⟩ := h.2.2
    have := congrArg (fun P : C[X] ↦ (P.map ι).eval a) hst
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, ha, hf, mul_zero,
      add_zero, Polynomial.map_one, eval_one] at this
    exact zero_ne_one this
  · obtain ⟨G, hG⟩ := h.2.1
    have := congrArg (fun P : C[X] ↦ (P.map ι).eval a) hG
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, eval_sub, eval_pow,
      eval_mul, ha, zero_mul] at this
    exact sub_eq_zero.mp this

lemma two_ne_zero_K (hn : S.n = 2) : (2 : K) ≠ 0 := by
  have := S.hnK K
  rw [hn] at this
  exact_mod_cast this

lemma ordAt_one (a b : K) (hv : b ^ S.n = (S.p.map ι).eval a) : S.ordAt K 1 a b = 0 := by
  obtain ⟨φ, hφ⟩ := S.ordAt_hom a b hv
  rw [hφ, map_one, HahnSeries.order_one]

/-- The points of a Mumford pair. -/
noncomputable def mumT (u v : C[X]) : Finset (K × K) :=
  (u.map ι).roots.toFinset.image fun a ↦ (a, (v.map ι).eval a)

lemma mem_mumT {u v : C[X]} {Q : K × K} (hQ : Q ∈ mumT (K := K) u v) :
    u ≠ 0 → (u.map ι).eval Q.1 = 0 ∧ Q.2 = (v.map ι).eval Q.1 := by
  intro hu
  unfold mumT at hQ
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hQ
  rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hu)] at ha
  exact ⟨ha, rfl⟩

lemma mumT_onC (hn : S.n = 2) {u v : C[X]} (h : Valid S u v) :
    ∀ Q ∈ mumT (K := K) u v, Q.2 ^ S.n = (S.p.map ι).eval Q.1 := by
  intro Q hQ
  obtain ⟨h1, h2⟩ := mem_mumT hQ h.1
  rw [hn, h2]
  exact (valid_root h h1).2

lemma eD_mumT {u v : C[X]} (hu : u ≠ 0) {Q : K × K} (hQ : Q ∈ mumT (K := K) u v) :
    eD K u v Q.1 Q.2 = ((u.map ι).rootMultiplicity Q.1 : ℤ) := by
  unfold eD; rw [if_pos (mem_mumT hQ hu).2]

lemma eD_off {u v : C[X]} (hu : u ≠ 0) {a b : K} (h : (a, b) ∉ mumT (K := K) u v) :
    eD K u v a b = 0 := by
  unfold eD
  split_ifs with hb
  · have : ¬ (u.map ι).IsRoot a := by
      intro hr
      apply h
      unfold mumT
      refine Finset.mem_image.mpr ⟨a, ?_, by simp only [hb]⟩
      rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hu)]
      exact hr
    rw [rootMultiplicity_eq_zero this]; rfl
  · rfl

lemma mumT_sum {u v : C[X]} (hu : u ≠ 0) :
    ∑ Q ∈ mumT (K := K) u v, ((u.map ι).rootMultiplicity Q.1 : ℤ) = u.natDegree := by
  classical
  unfold mumT
  rw [Finset.sum_image (fun x _ y _ h ↦ (Prod.ext_iff.mp h).1)]
  have h1 : ∑ a ∈ (u.map ι).roots.toFinset, ((u.map ι).rootMultiplicity a : ℤ) =
      (((u.map ι).roots.toFinset.sum fun a ↦ (u.map ι).roots.count a : ℕ) : ℤ) := by
    push_cast
    exact Finset.sum_congr rfl fun a _ ↦ by rw [count_roots]
  rw [h1, Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree, natDegree_map]

/-- `u(x)` has divisor `eD u v + eD u (−v)`. -/
theorem ordAt_polyX_valid (hn : S.n = 2) {u v : C[X]} (h : Valid S u v) (a b : K)
    (hv : b ^ S.n = (S.p.map ι).eval a) :
    S.ordAt K (S.polyX u) a b = eD K u v a b + eD K u (-v) a b := by
  rw [S.ordAt_polyX u h.1 a b hv]
  by_cases hr : (u.map ι).rootMultiplicity a = 0
  · unfold eD; simp [hr]
  · have ha := root_of_mult hr
    obtain ⟨hf0, hvsq⟩ := valid_root h ha
    rw [hn] at hv
    set w := (v.map ι).eval a with hw
    have hb0 : b ≠ 0 := fun hb ↦ hf0 (by rw [← hv, hb]; ring)
    have hw0 : w ≠ 0 := fun h0 ↦ hf0 (by rw [← hvsq, h0]; ring)
    have hbw : b = w ∨ b = -w := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hv, hvsq])
    have hww : w ≠ -w := fun h0 ↦ hw0 (by
      have : (2 : K) * w = 0 := by linear_combination h0
      exact (mul_eq_zero.mp this).resolve_left (two_ne_zero_K hn))
    unfold eD
    rw [Polynomial.map_neg, eval_neg, ← hw, if_neg hb0]
    rcases hbw with hb | hb
    · rw [if_pos hb, if_neg (by rw [hb]; exact hww)]; ring
    · rw [if_neg (by rw [hb]; exact fun h0 ↦ hww h0.symm), if_pos hb]; ring

/-- **The divisor of `A + B y`** from the Mumford congruence and the pole bounds. -/
theorem ordAt_mum (hn : S.n = 2) (hcop : Nat.Coprime S.n S.p.natDegree) {U V A B : C[X]}
    (hU : Valid S U V) (hAB : U ∣ A + B * V) (h0 : A ≠ 0 ∨ B ≠ 0)
    (hA : 2 * A.natDegree ≤ U.natDegree)
    (hB : B ≠ 0 → 2 * B.natDegree + S.p.natDegree ≤ U.natDegree) :
    S.elemW (Polynomial.C A + Polynomial.C B * X) ≠ 0 ∧
      ∀ a b : K, b ^ S.n = (S.p.map ι).eval a →
        S.ordAt K (S.elemW (Polynomial.C A + Polynomial.C B * X)) a b = eD K U V a b := by
  classical
  set W : C[X][X] := Polynomial.C A + Polynomial.C B * X with hWdef
  have hc0 : W.coeff 0 = A := by simp [hWdef]
  have hc1 : W.coeff 1 = B := by simp [hWdef, coeff_C]
  have hc2 : ∀ i, 2 ≤ i → W.coeff i = 0 := by
    intro i hi
    simp only [hWdef, coeff_add, coeff_C, coeff_C_mul_X]
    rw [if_neg (by omega), if_neg (by omega), add_zero]
  have hWW : ∀ i, S.n ≤ i → W.coeff i = 0 := fun i hi ↦ hc2 i (hn ▸ hi)
  have hW0 : W ≠ 0 := by
    intro hw
    rcases h0 with h | h
    · exact h (by rw [← hc0, hw, coeff_zero])
    · exact h (by rw [← hc1, hw, coeff_zero])
  have hWs : ∀ j a, (W.coeff j).coeff a ≠ 0 → j < S.n ∧ S.n * a + S.p.natDegree * j ≤
      U.natDegree := by
    intro j a hja
    rw [hn]
    rcases j with _ | _ | j
    · rw [hc0] at hja
      have := le_natDegree_of_ne_zero hja
      exact ⟨by norm_num, by omega⟩
    · rw [hc1] at hja
      have hB0 : B ≠ 0 := fun h ↦ hja (by rw [h, coeff_zero])
      have := le_natDegree_of_ne_zero hja
      have := hB hB0
      exact ⟨by norm_num, by omega⟩
    · exact absurd (by rw [hc2 _ (by omega), coeff_zero]) hja
  have hG0 : S.elemW W ≠ 0 := S.elemW_ne_zero W hW0 hWW
  have hinf := S.elemW_ordInf (K := K) hcop W U.natDegree hWs hG0
  set T := mumT (K := K) U V with hT
  set e : K × K → ℤ := fun Q ↦ ((U.map ι).rootMultiplicity Q.1 : ℤ) with he
  have hUV : U.map ι ∣ (V.map ι) ^ 2 - S.p.map ι := by
    have := Polynomial.map_dvd ι hU.2.1
    rwa [Polynomial.map_sub, Polynomial.map_pow] at this
  have hABm : U.map ι ∣ A.map ι + B.map ι * V.map ι := by
    have := Polynomial.map_dvd ι hAB
    rwa [Polynomial.map_add, Polynomial.map_mul] at this
  have hWm : W.map (mapRingHom ι) = Polynomial.C (A.map ι) + Polynomial.C (B.map ι) * X := by
    simp [hWdef, Polynomial.map_add, Polynomial.map_mul]
  have hle : ∀ Q ∈ T, e Q ≤ S.ordAt K (S.elemW W) Q.1 Q.2 := by
    intro Q hQ
    obtain ⟨hr, hQ2⟩ := mem_mumT hQ hU.1
    have hon := mumT_onC hn hU Q hQ
    have hb0 : Q.2 ≠ 0 := by
      intro hb
      rw [hb, hn] at hon
      exact (valid_root hU hr).1 (by rw [← hon]; ring)
    refine (S.le_ordAt_iff_vanish W hWW hG0 Q.1 Q.2 hb0 hon _).mpr ?_
    rw [hWm, hn]
    exact MR.vanish_of_mum _ Q.1 Q.2 _ (U.map ι) (V.map ι) _ _
      (pow_rootMultiplicity_dvd _ _) hUV hQ2.symm hABm
  have hsum : ∑ Q ∈ T, e Q = (U.natDegree : ℤ) := mumT_sum hU.1
  obtain ⟨hGT, hGz, -⟩ := S.exact_divisor hcop (S.elemW W) hG0 (S.elemW_integral W)
    (U.natDegree : ℤ) (by exact_mod_cast hinf) T (mumT_onC hn hU) e hle hsum
  refine ⟨hG0, fun a b hv ↦ ?_⟩
  by_cases hQ : (a, b) ∈ T
  · rw [hGT _ hQ, eD_mumT hU.1 hQ]
  · rw [hGz a b hv hQ, eD_off hU.1 hQ]

lemma ordAt_mul3 {a b : K} (hv : b ^ S.n = (S.p.map ι).eval a) {G1 G2 G3 : C⟮S.x⟯⟮S.y⟯}
    (h1 : G1 ≠ 0) (h2 : G2 ≠ 0) (h3 : G3 ≠ 0) :
    S.ordAt K (G1 * G2 * G3) a b = S.ordAt K G1 a b + S.ordAt K G2 a b + S.ordAt K G3 a b := by
  rw [S.ordAt_mul hv (mul_ne_zero h1 h2) h3, S.ordAt_mul hv h1 h2]

/-- **One Cantor step**: the cancelling part `d` of `D₁ + D₂` (`u₁ = d q₁`, `u₂ = d q₂`,
`d ∣ v₁ + v₂`: points `P` in `D₁` with `ι P` in `D₂`, the divisor of `d(x)`), the rest
`D₁₂ = (q₁ q₂, W)` (`W ≡ v₁, v₂` modulo `q₁, q₂`), the reduced `D₃ = (u₃, v₃)` and the common part
`c` of `D₁₂` and `D₃` (`q₁ q₂ = c q₁₂`, `u₃ = c q₃`, `W ≡ v₃` modulo `c`), and
`(D₁₂ − c) + ι (D₃ − c) = div(A + B y) + (…)∞` (branch `V` modulo `q₁₂ q₃`): the class of
`(c₁ + c₂) Γ` is `D₃`. -/
theorem rep_step (hn : S.n = 2) (hcop : Nat.Coprime S.n S.p.natDegree) {gam : K → K → ℤ}
    {c1 c2 : ℕ} {u1 v1 u2 v2 u3 v3 d q1 q2 c q12 q3 W V A B : C[X]} (h1 : Rep S gam c1 u1 v1)
    (h2 : Rep S gam c2 u2 v2) (hv1 : Valid S u1 v1) (hv2 : Valid S u2 v2) (hv3 : Valid S u3 v3)
    (hd1 : d * q1 = u1) (hd2 : d * q2 = u2) (hdv : d ∣ v1 + v2)
    (hc12 : c * q12 = q1 * q2) (hc3 : c * q3 = u3) (hW1 : q1 ∣ W - v1) (hW2 : q2 ∣ W - v2)
    (hWc : c ∣ W - v3) (hV12 : q12 ∣ V - W) (hV3 : q3 ∣ V + v3)
    (hUV : q12 * q3 ∣ V ^ 2 - S.p) (hAB : q12 * q3 ∣ A + B * V) (h0 : A ≠ 0 ∨ B ≠ 0)
    (hA : 2 * A.natDegree ≤ (q12 * q3).natDegree)
    (hB : B ≠ 0 → 2 * B.natDegree + S.p.natDegree ≤ (q12 * q3).natDegree) :
    Rep S gam (c1 + c2) u3 v3 := by
  obtain ⟨G1, hG1, hG1o⟩ := h1
  obtain ⟨G2, hG2, hG2o⟩ := h2
  have hd0 : d ≠ 0 := fun h0 ↦ hv1.1 (by rw [← hd1, h0, zero_mul])
  have hq1 : q1 ≠ 0 := fun h0 ↦ hv1.1 (by rw [← hd1, h0, mul_zero])
  have hq2 : q2 ≠ 0 := fun h0 ↦ hv2.1 (by rw [← hd2, h0, mul_zero])
  have hu12 : q1 * q2 ≠ 0 := mul_ne_zero hq1 hq2
  have hc0 : c ≠ 0 := fun h0 ↦ hu12 (by rw [← hc12, h0, zero_mul])
  have hq12 : q12 ≠ 0 := fun h0 ↦ hu12 (by rw [← hc12, h0, mul_zero])
  have hq3 : q3 ≠ 0 := fun h0 ↦ hv3.1 (by rw [← hc3, h0, mul_zero])
  have hq1d : q1 ∣ u1 := ⟨d, by rw [← hd1, mul_comm]⟩
  have hq2d : q2 ∣ u2 := ⟨d, by rw [← hd2, mul_comm]⟩
  have hdd : d ∣ u1 := ⟨q1, hd1.symm⟩
  have hq12d : q12 ∣ q1 * q2 := ⟨c, by rw [← hc12, mul_comm]⟩
  have hq3d : q3 ∣ u3 := ⟨c, by rw [← hc3, mul_comm]⟩
  have hcop1 : IsCoprime q1 S.p := IsCoprime.of_isCoprime_of_dvd_left hv1.2.2 hq1d
  have hcop2 : IsCoprime q2 S.p := IsCoprime.of_isCoprime_of_dvd_left hv2.2.2 hq2d
  have hcop12 : IsCoprime q12 S.p :=
    IsCoprime.of_isCoprime_of_dvd_left (hcop1.mul_left hcop2) hq12d
  have hcop3 : IsCoprime q3 S.p := IsCoprime.of_isCoprime_of_dvd_left hv3.2.2 hq3d
  have hU : Valid S (q12 * q3) V := ⟨mul_ne_zero hq12 hq3, hUV, hcop12.mul_left hcop3⟩
  have hvq3 : Valid S q3 v3 := ⟨hq3, hq3d.trans hv3.2.1, hcop3⟩
  have hvd : Valid S d v1 :=
    ⟨hd0, hdd.trans hv1.2.1, IsCoprime.of_isCoprime_of_dvd_left hv1.2.2 hdd⟩
  obtain ⟨hW0, hWo⟩ := ordAt_mum (K := K) hn hcop hU hAB h0 hA hB
  have hp3 : S.polyX q3 ≠ 0 := S.polyX_ne_zero hq3
  have hpd : S.polyX d ≠ 0 := S.polyX_ne_zero hd0
  refine ⟨G1 * G2 * S.polyX d * S.elemW (Polynomial.C A + Polynomial.C B * X) * (S.polyX q3)⁻¹,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hG1 hG2) hpd) hW0) (inv_ne_zero hp3),
    fun a b hv ↦ ?_⟩
  have E1 : eD K u1 v1 a b = eD K d v1 a b + eD K q1 W a b := by
    rw [← hd1, eD_mul hd0 hq1, eD_congr hW1]
  have E2 : eD K u2 v2 a b = eD K d (-v1) a b + eD K q2 W a b := by
    rw [← hd2, eD_mul hd0 hq2, eD_congr hW2,
      eD_congr (u := d) (V := v2) (v := -v1) (by rw [sub_neg_eq_add, add_comm]; exact hdv)]
  have E12 : eD K q1 W a b + eD K q2 W a b = eD K c v3 a b + eD K q12 V a b := by
    rw [← eD_mul hq1 hq2, ← hc12, eD_mul hc0 hq12, eD_congr hWc, eD_congr hV12]
  have E3 : eD K u3 v3 a b = eD K c v3 a b + eD K q3 v3 a b := by rw [← hc3, eD_mul hc0 hq3]
  have EU : eD K (q12 * q3) V a b = eD K q12 V a b + eD K q3 (-v3) a b := by
    rw [eD_mul hq12 hq3, eD_congr (u := q3) (V := V) (v := -v3) (by rw [sub_neg_eq_add]; exact hV3)]
  rw [S.ordAt_mul hv (mul_ne_zero (mul_ne_zero (mul_ne_zero hG1 hG2) hpd) hW0) (inv_ne_zero hp3),
    S.ordAt_mul hv (mul_ne_zero (mul_ne_zero hG1 hG2) hpd) hW0,
    ordAt_mul3 hv hG1 hG2 hpd, S.ordAt_inv hv, hG1o a b hv, hG2o a b hv, hWo a b hv,
    ordAt_polyX_valid hn hvq3 a b hv, ordAt_polyX_valid hn hvd a b hv, EU, E3, E1, E2]
  push_cast
  linear_combination (-1 : ℤ) * E12

/-- **A cancelling step**: `D₂ = ι D₁` (`u₂ = u₁`, `v₂ ≡ −v₁`), the sum is principal, `u₁(x)`. -/
theorem rep_cancel (hn : S.n = 2) {gam : K → K → ℤ} {c1 c2 : ℕ} {u1 v1 v2 : C[X]}
    (h1 : Rep S gam c1 u1 v1) (h2 : Rep S gam c2 u1 v2) (hv1 : Valid S u1 v1) (hc : u1 ∣ v1 + v2)
    {k : C} (w : C[X]) : Rep S gam (c1 + c2) (Polynomial.C k) w := by
  obtain ⟨G1, hG1, hG1o⟩ := h1
  obtain ⟨G2, hG2, hG2o⟩ := h2
  have hp1 : S.polyX u1 ≠ 0 := S.polyX_ne_zero hv1.1
  refine ⟨G1 * G2 * S.polyX u1, mul_ne_zero (mul_ne_zero hG1 hG2) hp1, fun a b hv ↦ ?_⟩
  have e2 : eD K u1 v2 a b = eD K u1 (-v1) a b :=
    eD_congr (by rw [sub_neg_eq_add, add_comm]; exact hc) a b
  rw [ordAt_mul3 hv hG1 hG2 hp1, hG1o a b hv, hG2o a b hv, ordAt_polyX_valid hn hv1 a b hv, e2,
    eD_C]
  push_cast; ring

/-- The zero entry. -/
theorem rep_zero (gam : K → K → ℤ) (v : C[X]) : Rep S gam 0 1 v := by
  refine ⟨1, one_ne_zero, fun a b hv ↦ ?_⟩
  rw [ordAt_one a b hv, ← Polynomial.C_1, eD_C]
  simp

/-- The base entry: `Γ` is its own Mumford pair. -/
theorem rep_base (U0 V0 : C[X]) : Rep S (eD K U0 V0) 1 U0 V0 := by
  refine ⟨1, one_ne_zero, fun a b hv ↦ ?_⟩
  rw [ordAt_one a b hv]
  simp

section Family

variable {r : ℕ} (α β : Fin r → C) (mu : Fin r → ℕ)

lemma eD_family_at (hα : Function.Injective α) (U0 V0 : C[X])
    (hU0 : U0 = ∏ q, (X - Polynomial.C (α q)) ^ (mu q)) (hV0 : ∀ q, V0.eval (α q) = β q)
    (q : Fin r) : eD K U0 V0 (ι (α q)) (ι (β q)) = mu q := by
  classical
  unfold eD
  rw [if_pos (by rw [eval_map, eval₂_at_apply, hV0]), hU0, Polynomial.map_prod]
  simp only [Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_C]
  rw [rootMult_prod, Finset.sum_eq_single q (fun j _ hj ↦ if_neg fun h ↦ hj
    (hα ((algebraMap C K).injective h)).symm) (fun h ↦ absurd (Finset.mem_univ q) h), if_pos rfl]

lemma eD_family_off (hα : Function.Injective α) (U0 V0 : C[X])
    (hU0 : U0 = ∏ q, (X - Polynomial.C (α q)) ^ (mu q)) (hV0 : ∀ q, V0.eval (α q) = β q)
    (a b : K) (h : ∀ q, (a, b) ≠ (ι (α q), ι (β q))) : eD K U0 V0 a b = 0 := by
  classical
  unfold eD
  split_ifs with hb
  · rw [hU0, Polynomial.map_prod]
    simp only [Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_C]
    rw [rootMult_prod]
    refine Finset.sum_eq_zero fun q _ ↦ if_neg fun ha ↦ h q ?_
    rw [hb, ha, eval_map, eval₂_at_apply, hV0]
  · rfl

end Family

lemma isPrimitiveRoot_neg_one (hn : S.n = 2) : IsPrimitiveRoot (-1 : C) S.n := by
  rw [hn]
  have h2 : (2 : C) ≠ 0 := by have := S.hnC; rw [hn] at this; exact_mod_cast this
  refine IsPrimitiveRoot.neg_one (ringChar C) fun h ↦ h2 ?_
  have := ringChar.spec C 2
  exact (this.mpr (by rw [h])) |> fun h' ↦ by exact_mod_cast h'

set_option maxHeartbeats 1600000 in
/-- **The positive end of a chain**: `Rep (eD U₀ V₀) m (const) _` gives `m Γ` principal. -/
theorem rep_final_pos (hn : S.n = 2) (hcop : Nat.Coprime S.n S.p.natDegree) {r : ℕ}
    (α β : Fin r → C) (mu : Fin r → ℕ) (hα : Function.Injective α) (hβ0 : ∀ q, β q ≠ 0)
    (hβf : ∀ q, β q ^ 2 = S.p.eval (α q)) (U0 V0 : C[X])
    (hU0 : U0 = ∏ q, (X - Polynomial.C (α q)) ^ (mu q)) (hV0 : ∀ q, V0.eval (α q) = β q)
    {m : ℕ} {c : C} {v : C[X]} (h : Rep S (eD K U0 V0) m (Polynomial.C c) v) :
    PrincipalMulN S.p 2 S.p.natDegree α β mu m := by
  classical
  obtain ⟨G, hG0, hGo⟩ := h
  have hGo' : ∀ a b : K, b ^ S.n = (S.p.map ι).eval a → S.ordAt K G a b = m * eD K U0 V0 a b :=
    fun a b hv ↦ by rw [hGo a b hv, eD_C, sub_zero]
  have hint : S.IsIntegralS K G := fun a b hv ↦ by
    rw [hGo' a b hv]; exact mul_nonneg (by positivity) (eD_nonneg _ _ _ _)
  set T : Finset (K × K) := Finset.univ.image fun q ↦ (ι (α q), ι (β q)) with hT
  have hpinj : Function.Injective fun q ↦ (ι (α q), ι (β q)) := fun q q' h ↦
    hα ((algebraMap C K).injective (Prod.ext_iff.mp h).1)
  have hon : ∀ q, (ι (β q)) ^ S.n = (S.p.map ι).eval (ι (α q)) := fun q ↦ by
    rw [hn, ← map_pow, hβf, eval_map, eval₂_at_apply]
  have hTon : ∀ Q ∈ T, Q.2 ^ S.n = (S.p.map ι).eval Q.1 := by
    intro Q hQ
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hQ
    exact hon q
  have hsupp : ∀ a b : K, b ^ S.n = (S.p.map ι).eval a → (a, b) ∉ T → S.ordAt K G a b = 0 := by
    intro a b hv hn'
    rw [hGo' a b hv, eD_family_off α β mu hα U0 V0 hU0 hV0 a b (fun q he ↦ hn' (by
      rw [he]; exact Finset.mem_image_of_mem _ (Finset.mem_univ q))), mul_zero]
  have hdeg := S.degree_eq hcop (-1) (isPrimitiveRoot_neg_one hn) G hG0 hint T hTon hsupp
  rw [hT, Finset.sum_image fun q _ q' _ h ↦ hpinj h] at hdeg
  simp only [hGo' _ _ (hon _), eD_family_at α β mu hα U0 V0 hU0 hV0] at hdeg
  have hinf : -((m * ∑ q, mu q : ℕ) : ℤ) ≤ S.ordInf K G := by
    have h3 : ((m * ∑ q, mu q : ℕ) : ℤ) = ∑ x, (m : ℤ) * (mu x : ℤ) := by
      push_cast [Finset.mul_sum]; rfl
    rw [h3]; linarith
  obtain ⟨W, hWG, hW0, hWs⟩ := S.elem_repr (K := K) hcop G hG0 hint _ hinf
  have hWW : ∀ i, S.n ≤ i → W.coeff i = 0 := by
    intro i hi
    by_contra h0
    obtain ⟨a', ha'⟩ : ∃ a', (W.coeff i).coeff a' ≠ 0 := by
      by_contra h1; push_neg at h1; exact h0 (Polynomial.ext h1)
    have := (hWs i a' ha').1
    omega
  refine ⟨W, hW0, fun j a hja ↦ ?_, fun q ↦ ?_⟩
  · have := hWs j a hja
    rw [hn] at this
    exact this
  · have hβK : ι (β q) ≠ 0 := (map_ne_zero_iff _ (algebraMap C K).injective).mpr (hβ0 q)
    have h1 := (S.le_ordAt_iff_vanish W hWW (by rw [hWG]; exact hG0) _ _ hβK (hon q)
      (m * mu q)).mp (by rw [hWG, hGo' _ _ (hon q), eD_family_at α β mu hα U0 V0 hU0 hV0]; push_cast; rfl)
    have h2C : ((2 : ℕ) : C) ≠ 0 := by have := S.hnC; rwa [hn] at this
    obtain ⟨V, hV⟩ := exists_branchN S.p (n := 2) two_pos
      (IsUnit.mk0 _ (mul_ne_zero h2C (pow_ne_zero _ (hβ0 q)))) (hβf q) (m * mu q)
    rw [hn] at h1
    exact vanishAtN_of_map ι (algebraMap C K).injective two_pos (hV.mono (Nat.le_succ _))
      (by have := S.unit_branch (K := K) _ hβK; rwa [hn] at this) h1

lemma elemW_C (hn : S.n = 2) (P : C[X]) : S.elemW (Polynomial.C P) = S.polyX P := by
  rw [elemW, hn, Finset.sum_range_succ, Finset.sum_range_one]
  simp [polyX]

set_option maxHeartbeats 1600000 in
/-- **The negative end of a chain**: `Rep (eD U₀ V₀) t u v` with `0 < deg u < deg p` forbids a
principal `t Γ`. -/
theorem rep_final_neg (hn : S.n = 2) (hcop : Nat.Coprime S.n S.p.natDegree) {r : ℕ}
    (α β : Fin r → C) (mu : Fin r → ℕ) (hα : Function.Injective α) (hβ0 : ∀ q, β q ≠ 0)
    (hβf : ∀ q, β q ^ 2 = S.p.eval (α q)) (U0 V0 : C[X])
    (hU0 : U0 = ∏ q, (X - Polynomial.C (α q)) ^ (mu q)) (hV0 : ∀ q, V0.eval (α q) = β q)
    {t : ℕ} {u v : C[X]} (hval : Valid S u v) (hd1 : 0 < u.natDegree)
    (hd2 : u.natDegree < S.p.natDegree) (h : Rep (K := K) S (eD K U0 V0) t u v) :
    ¬ PrincipalMulN S.p 2 S.p.natDegree α β mu t := by
  classical
  intro hP
  obtain ⟨G, hG0, hGo⟩ := h
  obtain ⟨W, hW0, hWs, hWv⟩ := hP
  have hP' : Function.Injective fun q ↦ (α q, β q) := fun q q' h ↦ hα (Prod.ext_iff.mp h).1
  obtain ⟨hE0, -, hEq, hEz, -⟩ := S.divisor_of_vanish (K := K) hcop α β (fun q ↦ t * mu q) hP'
    hβ0 (fun q ↦ by rw [hn]; exact hβf q) W hW0
    (fun j a hja ↦ by rw [hn, ← Finset.mul_sum]; exact hWs j a hja)
    (fun q ↦ by rw [hn]; exact hWv q)
  have hEo : ∀ a b : K, b ^ S.n = (S.p.map ι).eval a →
      S.ordAt K (S.elemW W) a b = t * eD K U0 V0 a b := by
    intro a b hv
    by_cases hq : ∃ q, (a, b) = (ι (α q), ι (β q))
    · obtain ⟨q, hq⟩ := hq
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hq
      rw [hEq q, eD_family_at α β mu hα U0 V0 hU0 hV0]; push_cast; rfl
    · push_neg at hq
      rw [hEz a b hv hq, eD_family_off α β mu hα U0 V0 hU0 hV0 a b hq, mul_zero]
  set H := S.elemW W * G⁻¹ with hHdef
  have hH0 : H ≠ 0 := mul_ne_zero hE0 (inv_ne_zero hG0)
  have hHo : ∀ a b : K, b ^ S.n = (S.p.map ι).eval a → S.ordAt K H a b = eD K u v a b := by
    intro a b hv
    rw [hHdef, S.ordAt_mul hv hE0 (inv_ne_zero hG0), S.ordAt_inv hv, hEo a b hv, hGo a b hv]
    ring
  have hint : S.IsIntegralS K H := fun a b hv ↦ by rw [hHo a b hv]; exact eD_nonneg _ _ _ _
  have hsupp : ∀ a b : K, b ^ S.n = (S.p.map ι).eval a → (a, b) ∉ mumT (K := K) u v →
      S.ordAt K H a b = 0 := fun a b hv hn' ↦ by rw [hHo a b hv, eD_off hval.1 hn']
  have hdeg := S.degree_eq hcop (-1) (isPrimitiveRoot_neg_one hn) H hH0 hint _ (mumT_onC hn hval)
    hsupp
  have hsumH : ∑ Q ∈ mumT (K := K) u v, S.ordAt K H Q.1 Q.2 = u.natDegree := by
    rw [← mumT_sum (K := K) (v := v) hval.1]
    exact Finset.sum_congr rfl fun Q hQ ↦ by
      rw [hHo _ _ (mumT_onC hn hval Q hQ), eD_mumT hval.1 hQ]
  have hinf : -((u.natDegree : ℕ) : ℤ) ≤ S.ordInf K H := by rw [← hsumH, hdeg]; simp
  obtain ⟨W', hWG, hW'0, hW's⟩ := S.elem_repr (K := K) hcop H hH0 hint _ hinf
  have hWC : W' = Polynomial.C (W'.coeff 0) := by
    ext j a
    rcases j with _ | j
    · simp
    · rw [coeff_C, if_neg (by omega), coeff_zero]
      by_contra hja
      have := (hW's (j + 1) a hja).2
      have : S.p.natDegree * (j + 1) ≤ u.natDegree := by omega
      nlinarith
  rw [hWC, elemW_C hn] at hWG
  have hP0 : W'.coeff 0 ≠ 0 := fun h0 ↦ hH0 (by rw [← hWG, h0, polyX, map_zero, map_zero])
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (u.map ι)
    (ne_of_gt (by rw [degree_map]; exact natDegree_pos_iff_degree_pos.mp hd1))
  obtain ⟨hf0, hvsq⟩ := valid_root hval ha
  set b := (v.map ι).eval a with hb
  have hb0 : b ≠ 0 := fun h0 ↦ hf0 (by rw [← hvsq, h0]; ring)
  have hon : b ^ S.n = (S.p.map ι).eval a := by rw [hn, hvsq]
  have hon' : (-b) ^ S.n = (S.p.map ι).eval a := by rw [hn, neg_sq, hvsq]
  have h1 := hHo a b hon
  have h2 := hHo a (-b) hon'
  rw [← hWG, S.ordAt_polyX _ hP0 a b hon] at h1
  rw [← hWG, S.ordAt_polyX _ hP0 a (-b) hon', if_neg (neg_ne_zero.mpr hb0)] at h2
  rw [if_neg hb0] at h1
  have hbb : -b ≠ b := fun h0 ↦ hb0 (by
    have : (2 : K) * b = 0 := by linear_combination -h0
    exact (mul_eq_zero.mp this).resolve_left (two_ne_zero_K hn))
  have e1 : eD K u v a b = ((u.map ι).rootMultiplicity a : ℤ) := by unfold eD; rw [if_pos hb]
  have e2 : eD K u v a (-b) = 0 := by unfold eD; rw [if_neg (by rw [← hb]; exact hbb)]
  rw [e1] at h1
  rw [e2, h1] at h2
  have hpos : 0 < (u.map ι).rootMultiplicity a :=
    (rootMultiplicity_pos (Polynomial.map_ne_zero hval.1)).mpr ha
  omega

end Curve

end Sup.MC
