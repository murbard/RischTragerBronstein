import RischTragerBronstein.Mixed.SupWitFast

/-!
# The torsion question on a reduced divisor (a180)

The torsion oracles of the superelliptic front ends (`torsSearchK`, `torsOracleKH`) work with the
divisor `Γ = ∑ m_q (α_q, β_q)` itself: linear systems of size `N · deg Γ` over the number field
and, modulo `p`, of size `m_p · deg Γ` for the order `m_p` of the reduced class. When the
multiplicities are large (`(5x² + 3x + 2)/((1 − x³)^{1/3}(x² − x + 1))`: `deg Γ = 51` over a field
of degree 6) neither ends.

On a curve of genus 1 the class of `Γ − (deg Γ)∞` is the class of a point. Here:

* **`PrincipalMulN.transfer`**: on one family of points with multiplicities `m₁`, `m₂`, `m₃`, if
  the divisors of `m₁ + m₂` and of `m₂ + m₃` are principal, then `N · (m₁)` is principal iff
  `N · (m₃)` is (the function `W₁ · W₂₃ᴺ / W₁₂ᴺ`; the divisor calculus of `PrincipalMulN.lincomb`);
* `PrinL` (principality of a divisor given as a list), `prinL_filter` (points of multiplicity `0`
  do not count), `principalMulN_iff_prinL`, `prinL_of_relOK` (a checked relation among the columns
  of `colsNH`);
* `redOK` (the check of a proposed reduction: distinct valid points, `m₁` is the given divisor,
  the two principal divisors by checked relations), `torsRed prop f n tors₀` (the oracle `tors₀`
  asked about the divisor of `m₃` when the check passes, the answer `1` when that divisor is `0`
  (`torsEmp`, `principalMulN_empty`), `tors₀` on the given divisor otherwise), and
  **`torsRed_spec : TorsSpecN f n tors₀ → TorsSpecN f n (torsRed prop f n tors₀)`**, whatever the
  proposal;
* `redPropose ker` (untrusted), genus 1 (`(n, deg f) = (2, 3)` or `(3, 2)`) and `deg Γ ≥ 4`: the
  function `W` of `L((deg Γ + 1)∞)` vanishing on `Γ` (a relation proposed by `ker`), its residual
  zero `P′ = (a′, b′)` (the norm of `W` divided by the abscissae of `Γ`), `m₂ = P′` and
  `m₃ =` the other points of the fibre of `a′` (`m₂ + m₃` is the divisor of `x − a′`).
-/

open Polynomial CPoly CPoly.Kron IntermediateField Differential Differential.SuperData

namespace Sup

section Transfer

variable {F : Type*} [Field F] [PerfectField F]

/-- **Transfer of the torsion question along two principal divisors.** -/
theorem PrincipalMulN.transfer (f : F[X]) {n : ℕ} (hn : 0 < n) (hsq : Squarefree f)
    (hd : 0 < f.natDegree) (hcop : Nat.Coprime n f.natDegree) (hnF : (n : F) ≠ 0)
    {r : ℕ} (α β : Fin r → F) (m₁ m₂ m₃ : Fin r → ℕ)
    (hP : Function.Injective fun q ↦ (α q, β q)) (hβ : ∀ q, β q ≠ 0)
    (hβf : ∀ q, β q ^ n = f.eval (α q))
    (h12 : PrincipalMulN f n f.natDegree α β (fun q ↦ m₁ q + m₂ q) 1)
    (h23 : PrincipalMulN f n f.natDegree α β (fun q ↦ m₂ q + m₃ q) 1) {N : ℕ}
    (h1 : PrincipalMulN f n f.natDegree α β m₁ N) : PrincipalMulN f n f.natDegree α β m₃ N := by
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
  have hdiv : ∀ (μ : Fin r → ℕ) (s : ℕ), PrincipalMulN f n f.natDegree α β μ s →
      ∃ W : F[X][X], S.elemW W ≠ 0 ∧
      (∀ q, S.ordAt Kb (S.elemW W) (ι (α q)) (ι (β q)) = s * μ q) ∧
      (∀ a b : Kb, b ^ S.n = (S.p.map ι).eval a → (∀ q, (a, b) ≠ (ι (α q), ι (β q))) →
        S.ordAt Kb (S.elemW W) a b = 0) ∧
      S.ordInf Kb (S.elemW W) = -((s * ∑ q, μ q : ℕ) : ℤ) := by
    intro μ s ⟨W, hW0, hWs, hWv⟩
    obtain ⟨h1, -, h3, h4, h5⟩ := S.divisor_of_vanish (K := Kb) hcopS α β (fun q ↦ s * μ q) hP
      hβ hβf W hW0 (by rw [← Finset.mul_sum]; exact hWs) hWv
    refine ⟨W, h1, fun q ↦ by rw [h3 q]; push_cast; ring, h4, ?_⟩
    rw [h5, Finset.mul_sum]
  obtain ⟨W1, hA0, hAq, hAz, hAinf⟩ := hdiv m₁ N h1
  obtain ⟨W12, hC0, hCq, hCz, hCinf⟩ := hdiv _ 1 h12
  obtain ⟨W23, hB0, hBq, hBz, hBinf⟩ := hdiv _ 1 h23
  set G := S.elemW W1 * (S.elemW W23 ^ (N : ℤ) * S.elemW W12 ^ (-(N : ℤ))) with hG_def
  have hBC0 : S.elemW W23 ^ (N : ℤ) * S.elemW W12 ^ (-(N : ℤ)) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hB0) (zpow_ne_zero _ hC0)
  have hG0 : G ≠ 0 := mul_ne_zero hA0 hBC0
  have hGo : ∀ a' b' : Kb, b' ^ S.n = (S.p.map ι).eval a' →
      S.ordAt Kb G a' b' = S.ordAt Kb (S.elemW W1) a' b' +
        ((N : ℤ) * S.ordAt Kb (S.elemW W23) a' b' +
          (-(N : ℤ)) * S.ordAt Kb (S.elemW W12) a' b') := by
    intro a' b' hv
    rw [hG_def, S.ordAt_mul hv hA0 hBC0,
      S.ordAt_mul hv (zpow_ne_zero _ hB0) (zpow_ne_zero _ hC0), S.ordAt_zpow hv, S.ordAt_zpow hv]
  have hGq : ∀ q, S.ordAt Kb G (ι (α q)) (ι (β q)) = N * m₃ q := by
    intro q
    rw [hGo _ _ (hpt _ _ (hβf q)), hAq, hBq, hCq]
    push_cast
    ring
  have hGint : S.IsIntegralS Kb G := by
    intro a' b' hv
    by_cases hA : ∃ q, (a', b') = (ι (α q), ι (β q))
    · obtain ⟨q, hq⟩ := hA
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hq
      rw [hGq]; positivity
    · push_neg at hA
      rw [hGo _ _ hv, hAz _ _ hv hA, hBz _ _ hv hA, hCz _ _ hv hA]; simp
  obtain ⟨φ, hφ⟩ := S.ordInf_hom (K := Kb) hcopS
  have hGinf : -((N * ∑ q, m₃ q : ℕ) : ℤ) ≤ S.ordInf Kb G := by
    rw [hG_def, S.ordInf_mul hcopS hA0 hBC0,
      S.ordInf_mul hcopS (zpow_ne_zero _ hB0) (zpow_ne_zero _ hC0),
      hφ (S.elemW W23 ^ (N : ℤ)), order_hom_zpow, hφ (S.elemW W12 ^ (-(N : ℤ))), order_hom_zpow,
      ← hφ, ← hφ, hAinf, hBinf, hCinf]
    refine le_of_eq ?_
    simp only [Finset.sum_add_distrib]
    push_cast
    ring
  obtain ⟨W, hWG, hW0, hWs⟩ := S.elem_repr (K := Kb) hcopS G hG0 hGint _ hGinf
  have hWW : ∀ i, S.n ≤ i → W.coeff i = 0 := by
    intro i hi
    by_contra h0
    obtain ⟨a', ha'⟩ : ∃ a', (W.coeff i).coeff a' ≠ 0 := by
      by_contra h1; push_neg at h1; exact h0 (Polynomial.ext h1)
    have := (hWs i a' ha').1
    omega
  refine ⟨W, hW0, hWs, fun q ↦ ?_⟩
  have hβK : ι (β q) ≠ 0 := (map_ne_zero_iff _ hιi).mpr (hβ q)
  have h1' := (S.le_ordAt_iff_vanish W hWW (by rw [hWG]; exact hG0) _ _ hβK (hpt _ _ (hβf q))
    (N * m₃ q)).mp (by rw [hWG, hGq]; push_cast; rfl)
  obtain ⟨V, hV⟩ := exists_branchN f hn (IsUnit.mk0 _ (mul_ne_zero hnF (pow_ne_zero _ (hβ q))))
    (hβf q) (N * m₃ q)
  exact vanishAtN_of_map ι hιi hn (hV.mono (Nat.le_succ _)) (S.unit_branch _ hβK) h1'

/-- **The torsion questions of `m₁` and `m₃` are the same.** -/
theorem principalMulN_transfer_iff (f : F[X]) {n : ℕ} (hn : 0 < n) (hsq : Squarefree f)
    (hd : 0 < f.natDegree) (hcop : Nat.Coprime n f.natDegree) (hnF : (n : F) ≠ 0)
    {r : ℕ} (α β : Fin r → F) (m₁ m₂ m₃ : Fin r → ℕ)
    (hP : Function.Injective fun q ↦ (α q, β q)) (hβ : ∀ q, β q ≠ 0)
    (hβf : ∀ q, β q ^ n = f.eval (α q))
    (h12 : PrincipalMulN f n f.natDegree α β (fun q ↦ m₁ q + m₂ q) 1)
    (h23 : PrincipalMulN f n f.natDegree α β (fun q ↦ m₂ q + m₃ q) 1) (N : ℕ) :
    PrincipalMulN f n f.natDegree α β m₁ N ↔ PrincipalMulN f n f.natDegree α β m₃ N := by
  refine ⟨PrincipalMulN.transfer f hn hsq hd hcop hnF α β m₁ m₂ m₃ hP hβ hβf h12 h23, ?_⟩
  have e12 : (fun q ↦ m₃ q + m₂ q) = fun q ↦ m₂ q + m₃ q := funext fun q ↦ Nat.add_comm _ _
  have e23 : (fun q ↦ m₂ q + m₁ q) = fun q ↦ m₁ q + m₂ q := funext fun q ↦ Nat.add_comm _ _
  exact PrincipalMulN.transfer f hn hsq hd hcop hnF α β m₃ m₂ m₁ hP hβ hβf (by rw [e12]; exact h23)
    (by rw [e23]; exact h12)

end Transfer

section PL

variable {F : Type*} [Field F]

/-- `s Γ − (s deg Γ)∞` is principal, for a divisor given as a list of points with
multiplicities. -/
def PrinL (f : F[X]) (n d : ℕ) (Γ : List (F × F × ℕ)) (s : ℕ) : Prop :=
  ∃ W : F[X][X], W ≠ 0 ∧
    (∀ j a, (W.coeff j).coeff a ≠ 0 → j < n ∧ n * a + d * j ≤ s * (Γ.map fun q ↦ q.2.2).sum) ∧
    ∀ q ∈ Γ, VanishAtN f n W q.1 q.2.1 (s * q.2.2)

lemma vanishAtN_zeroR (f : F[X]) (n : ℕ) (W : F[X][X]) (α β : F) : VanishAtN f n W α β 0 :=
  ⟨Polynomial.C β, ⟨by simp, by simp⟩, by simp⟩

/-- Points of multiplicity `0` do not count. -/
lemma prinL_filter (f : F[X]) (n d : ℕ) (Γ : List (F × F × ℕ)) (s : ℕ) :
    PrinL f n d (Γ.filter fun q ↦ decide (q.2.2 ≠ 0)) s ↔ PrinL f n d Γ s := by
  have hsum : ((Γ.filter fun q ↦ decide (q.2.2 ≠ 0)).map fun q ↦ q.2.2).sum =
      (Γ.map fun q ↦ q.2.2).sum := by
    induction Γ with
    | nil => rfl
    | cons q Γ ih =>
      rw [List.filter_cons]
      split_ifs with h
      · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
      · have h0 : q.2.2 = 0 := by simpa using h
        rw [List.map_cons, List.sum_cons, ih, h0, zero_add]
  unfold PrinL
  rw [hsum]
  constructor
  · rintro ⟨W, h0, hs, hv⟩
    refine ⟨W, h0, hs, fun q hq ↦ ?_⟩
    by_cases h : q.2.2 = 0
    · rw [h, mul_zero]; exact vanishAtN_zeroR f n W _ _
    · exact hv q (List.mem_filter.mpr ⟨hq, by simpa using h⟩)
  · rintro ⟨W, h0, hs, hv⟩
    exact ⟨W, h0, hs, fun q hq ↦ hv q (List.mem_filter.mp hq).1⟩

/-- A family of points and the list of its points. -/
lemma principalMulN_iff_prinL (f : F[X]) (n d : ℕ) {r : ℕ} (α β : Fin r → F) (mq : Fin r → ℕ)
    (s : ℕ) :
    PrincipalMulN f n d α β mq s ↔ PrinL f n d (List.ofFn fun q ↦ (α q, β q, mq q)) s := by
  unfold PrincipalMulN PrinL
  have hsum : ((List.ofFn fun q ↦ (α q, β q, mq q)).map fun q ↦ q.2.2).sum = ∑ q, mq q := by
    simp [List.map_ofFn, Function.comp_def, List.sum_ofFn]
  rw [hsum]
  constructor
  · rintro ⟨W, h0, hs, hv⟩
    refine ⟨W, h0, hs, fun q hq ↦ ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact hv i
  · rintro ⟨W, h0, hs, hv⟩
    exact ⟨W, h0, hs, fun q ↦ hv _ (List.mem_ofFn.mpr ⟨q, rfl⟩)⟩

lemma principalMulN_iff_gammaL (f : F[X]) (n d : ℕ) {r : ℕ} (α β : Fin r → F) (mq : Fin r → ℕ)
    (s : ℕ) : PrincipalMulN f n d α β mq s ↔ PrinL f n d (gammaL α β mq 1) s := by
  rw [principalMulN_iff_prinL]
  simp [gammaL]

/-- A list of points with data, as a family, with multiplicities read by `g`. -/
lemma prinL_map_iff {τ : Type*} (f : F[X]) (n d : ℕ) (V : List (F × F × τ)) (g : τ → ℕ) (s : ℕ) :
    PrinL f n d (V.map fun v ↦ (v.1, v.2.1, g v.2.2)) s ↔
      PrincipalMulN f n d (fun i : Fin V.length ↦ (V.get i).1) (fun i ↦ (V.get i).2.1)
        (fun i ↦ g (V.get i).2.2) s := by
  rw [principalMulN_iff_prinL]
  have e : (List.ofFn fun i : Fin V.length ↦ ((V.get i).1, (V.get i).2.1, g (V.get i).2.2)) =
      V.map fun v ↦ (v.1, v.2.1, g v.2.2) :=
    List.ext_get (by simp) fun i h1 h2 ↦ by simp
  rw [e]

/-- The family of a list has that list. -/
lemma gammaL_getR (Γ : List (F × F × ℕ)) :
    gammaL (fun i : Fin Γ.length ↦ (Γ.get i).1) (fun i ↦ (Γ.get i).2.1)
      (fun i ↦ (Γ.get i).2.2) 1 = Γ := by
  unfold gammaL
  exact List.ext_get (by simp) fun i h1 h2 ↦ by simp

end PL

section Red

variable {F : Type*} [Field F] [DecidableEq F]

/-- **A checked relation among the columns of `colsNH` proves the divisor principal.** -/
lemma prinL_of_relOK (f : CPoly F) {n : ℕ} (hn : 0 < n) (d : ℕ) (Γ : List (F × F × ℕ))
    (hΓ : ∀ q ∈ Γ, (n : F) * q.2.1 ^ (n - 1) ≠ 0 ∧ q.2.1 ^ n = (toPoly f).eval q.1)
    {cs : List F} (h : relOK (colsNH f n d Γ (Γ.map fun q ↦ q.2.2).sum) cs = true) :
    PrinL (toPoly f) n d Γ 1 := by
  obtain ⟨-, h0, hs, hv⟩ := relOK_sound_W f n hn d Γ _ hΓ h
  exact ⟨_, h0, fun j a hja ↦ by rw [one_mul]; exact hs j a hja,
    fun q hq ↦ by rw [one_mul]; exact hv q hq⟩

/-- The divisor of the multiplicities read by `g`. -/
def redDiv (g : ℕ × ℕ × ℕ → ℕ) (V : List (F × F × ℕ × ℕ × ℕ)) : List (F × F × ℕ) :=
  V.map fun v ↦ (v.1, v.2.1, g v.2.2)

/-- **The check of a proposed reduction** `V` (points with three multiplicities `m₁, m₂, m₃`):
the points are distinct points of the curve, `m₁` is the given divisor, and the divisors of
`m₁ + m₂` and `m₂ + m₃` are principal (checked relations `cs12`, `cs23`). -/
def redOK (f : CPoly F) (n : ℕ) (l : List (F × F × ℕ)) (V : List (F × F × ℕ × ℕ × ℕ))
    (cs12 cs23 : List F) : Bool :=
  decide (f.getD (f.length - 1) 0 ≠ 0) && decide (0 < f.length - 1) &&
  decide ((V.map fun v ↦ (v.1, v.2.1)).Nodup) &&
  V.all (fun v ↦ decide (v.2.1 ≠ 0 ∧ v.2.1 ^ n = evalC f v.1)) &&
  decide ((redDiv (fun m ↦ m.1) V).filter (fun q ↦ decide (q.2.2 ≠ 0)) =
    l.filter (fun q ↦ decide (q.2.2 ≠ 0))) &&
  relOK (colsNH f n (f.length - 1) (redDiv (fun m ↦ m.1 + m.2.1) V)
    ((redDiv (fun m ↦ m.1 + m.2.1) V).map fun q ↦ q.2.2).sum) cs12 &&
  relOK (colsNH f n (f.length - 1) (redDiv (fun m ↦ m.2.1 + m.2.2) V)
    ((redDiv (fun m ↦ m.2.1 + m.2.2) V).map fun q ↦ q.2.2).sum) cs23

/-- The empty divisor is principal. -/
lemma principalMulN_empty (f : F[X]) {n : ℕ} (hn : 0 < n) (d : ℕ) {r : ℕ} (hr : r = 0)
    (α β : Fin r → F) (mq : Fin r → ℕ) (s : ℕ) : PrincipalMulN f n d α β mq s := by
  subst hr
  refine ⟨1, one_ne_zero, fun j a h ↦ ?_, fun q ↦ q.elim0⟩
  have hj : j = 0 := by
    by_contra hj
    rw [Polynomial.coeff_one, if_neg hj] at h
    simp at h
  subst hj
  have ha : a = 0 := by
    by_contra ha
    rw [Polynomial.coeff_one_zero, Polynomial.coeff_one, if_neg ha] at h
    exact h rfl
  subst ha
  exact ⟨hn, by simp⟩

/-- An oracle that answers `1` on the empty divisor without asking. -/
def torsEmp (tors₀ : List (F × F × ℕ) → Option (Option ℕ)) (l : List (F × F × ℕ)) :
    Option (Option ℕ) :=
  if l.isEmpty then some (some 1) else tors₀ l

lemma torsEmp_spec {f : CPoly F} {n : ℕ} (hn : 0 < n)
    {tors₀ : List (F × F × ℕ) → Option (Option ℕ)} (h0 : TorsSpecN f n tors₀) :
    TorsSpecN f n (torsEmp tors₀) := by
  intro r α β mq hv hinj
  unfold torsEmp
  split_ifs with hemp
  · have hr : r = 0 := by
      have := congrArg List.length (List.isEmpty_iff.mp hemp)
      simpa [gammaL] using this
    refine ⟨fun N hN ↦ ?_, fun hN ↦ by cases hN⟩
    simp only [Option.some.injEq] at hN
    subst hN
    exact ⟨le_refl 1, principalMulN_empty _ hn _ hr α β mq 1⟩
  · exact h0 r α β mq hv hinj

/-- **The torsion oracle on a reduced divisor**: when the proposed reduction passes `redOK`, the
oracle `tors₀` is asked about the divisor of `m₃` (the answer is `1` without asking when that
divisor is `0`); otherwise about the given divisor. -/
def torsRed (prop : List (F × F × ℕ) → Option (List (F × F × ℕ × ℕ × ℕ) × List F × List F))
    (f : CPoly F) (n : ℕ) (tors₀ : List (F × F × ℕ) → Option (Option ℕ))
    (l : List (F × F × ℕ)) : Option (Option ℕ) :=
  match prop l with
  | some (V, cs12, cs23) =>
    if redOK f n l V cs12 cs23 then
      torsEmp tors₀ ((redDiv (fun m ↦ m.2.2) V).filter fun q ↦ decide (q.2.2 ≠ 0))
    else tors₀ l
  | none => tors₀ l

/-- **`torsRed` is a torsion oracle, whatever the proposal.** -/
theorem torsRed_spec [CharZero F]
    (prop : List (F × F × ℕ) → Option (List (F × F × ℕ × ℕ × ℕ) × List F × List F))
    (f : CPoly F) {n : ℕ} (hn : 0 < n) (hsq : Squarefree (toPoly f))
    (hcop : Nat.Coprime n (f.length - 1)) (tors₀ : List (F × F × ℕ) → Option (Option ℕ))
    (h0 : TorsSpecN f n tors₀) : TorsSpecN f n (torsRed prop f n tors₀) := by
  intro r α β mq hv hinj
  unfold torsRed
  split
  · rename_i V cs12 cs23 hprop
    split_ifs with hok
    · simp only [redOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
      obtain ⟨⟨⟨⟨⟨⟨hlc, hpd⟩, hnd⟩, hval⟩, hfil⟩, h12⟩, h23⟩ := hok
      have hdeg : (toPoly f).natDegree = f.length - 1 := natDegree_of_last hlc
      have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hVnd : V.Nodup := List.Nodup.of_map _ hnd
      have hvalV : ∀ v ∈ V, v.2.1 ≠ 0 ∧ v.2.1 ^ n = (toPoly f).eval v.1 := fun v hvV ↦ by
        have := hval v hvV
        rw [evalC_eq] at this
        exact this
      have hΓ : ∀ (g : ℕ × ℕ × ℕ → ℕ), ∀ q ∈ redDiv g V,
          (n : F) * q.2.1 ^ (n - 1) ≠ 0 ∧ q.2.1 ^ n = (toPoly f).eval q.1 := by
        intro g q hq
        obtain ⟨v, hvV, rfl⟩ := List.mem_map.mp hq
        exact ⟨mul_ne_zero hnF (pow_ne_zero _ (hvalV v hvV).1), (hvalV v hvV).2⟩
      -- the family of the points of `V`
      have hinjV : Function.Injective fun i : Fin V.length ↦ ((V.get i).1, (V.get i).2.1) := by
        intro i j hij
        have := List.inj_on_of_nodup_map hnd (List.get_mem V i) (List.get_mem V j) hij
        exact (List.Nodup.get_inj_iff hVnd).mp this
      have hP12 := (prinL_map_iff (toPoly f) n (f.length - 1) V (fun m ↦ m.1 + m.2.1) 1).mp
        (prinL_of_relOK f hn _ _ (hΓ fun m ↦ m.1 + m.2.1) h12)
      have hP23 := (prinL_map_iff (toPoly f) n (f.length - 1) V (fun m ↦ m.2.1 + m.2.2) 1).mp
        (prinL_of_relOK f hn _ _ (hΓ fun m ↦ m.2.1 + m.2.2) h23)
      have hpd' : 0 < (toPoly f).natDegree := hdeg ▸ hpd
      rw [← hdeg] at hP12 hP23 hcop
      have htr := principalMulN_transfer_iff (toPoly f) hn hsq hpd' hcop hnF
        (fun i : Fin V.length ↦ (V.get i).1) (fun i ↦ (V.get i).2.1)
        (fun i ↦ (V.get i).2.2.1) (fun i ↦ (V.get i).2.2.2.1) (fun i ↦ (V.get i).2.2.2.2)
        hinjV (fun i ↦ (hvalV _ (List.get_mem V i)).1) (fun i ↦ (hvalV _ (List.get_mem V i)).2)
        hP12 hP23
      rw [hdeg] at htr
      -- the divisor of `m₃`, as a family
      set l₃ := (redDiv (fun m ↦ m.2.2) V).filter fun q ↦ decide (q.2.2 ≠ 0) with hl₃
      have hsub : (l₃.map fun q ↦ (q.1, q.2.1)).Sublist (V.map fun v ↦ (v.1, v.2.1)) := by
        have h1 : (l₃.map fun q ↦ (q.1, q.2.1)).Sublist
            ((redDiv (fun m ↦ m.2.2) V).map fun q ↦ (q.1, q.2.1)) :=
          List.Sublist.map _ List.filter_sublist
        have h2 : ((redDiv (fun m ↦ m.2.2) V).map fun q ↦ (q.1, q.2.1)) =
            V.map fun v ↦ (v.1, v.2.1) := by
          simp [redDiv, List.map_map, Function.comp_def]
        rwa [h2] at h1
      have hnd₃ : (l₃.map fun q ↦ (q.1, q.2.1)).Nodup := hnd.sublist hsub
      have hinj₃ : Function.Injective fun i : Fin l₃.length ↦ ((l₃.get i).1, (l₃.get i).2.1) := by
        intro i j hij
        have := List.inj_on_of_nodup_map hnd₃ (List.get_mem l₃ i) (List.get_mem l₃ j) hij
        exact (List.Nodup.get_inj_iff (List.Nodup.of_map _ hnd₃)).mp this
      have hval₃ : ∀ i : Fin l₃.length, (l₃.get i).2.1 ≠ 0 ∧
          (l₃.get i).2.1 ^ n = (toPoly f).eval (l₃.get i).1 := by
        intro i
        have hm : l₃.get i ∈ redDiv (fun m ↦ m.2.2) V :=
          (List.mem_filter.mp (List.get_mem l₃ i)).1
        obtain ⟨v, hvV, hve⟩ := List.mem_map.mp hm
        rw [← hve]
        exact hvalV v hvV
      have h3 := torsEmp_spec hn h0 l₃.length (fun i ↦ (l₃.get i).1) (fun i ↦ (l₃.get i).2.1)
        (fun i ↦ (l₃.get i).2.2) hval₃ hinj₃
      rw [gammaL_getR] at h3
      -- the two questions are the same
      have hiff : ∀ N, PrincipalMulN (toPoly f) n (f.length - 1) α β mq N ↔
          PrincipalMulN (toPoly f) n (f.length - 1) (fun i : Fin l₃.length ↦ (l₃.get i).1)
            (fun i ↦ (l₃.get i).2.1) (fun i ↦ (l₃.get i).2.2) N := by
        intro N
        rw [principalMulN_iff_gammaL, ← prinL_filter, ← hfil, prinL_filter]
        rw [show redDiv (fun m ↦ m.1) V = V.map fun v ↦ (v.1, v.2.1, (fun m : ℕ × ℕ × ℕ ↦ m.1) v.2.2)
          from rfl, prinL_map_iff, htr N]
        rw [← prinL_map_iff (toPoly f) n (f.length - 1) V (fun m ↦ m.2.2) N]
        rw [show (V.map fun v ↦ (v.1, v.2.1, (fun m : ℕ × ℕ × ℕ ↦ m.2.2) v.2.2)) =
          redDiv (fun m ↦ m.2.2) V from rfl, ← prinL_filter, ← hl₃]
        rw [principalMulN_iff_gammaL, gammaL_getR]
      refine ⟨fun N hN ↦ ?_, fun hN N hN1 hPN ↦ h3.2 hN N hN1 ((hiff N).mp hPN)⟩
      obtain ⟨hN1, hPN⟩ := h3.1 N hN
      exact ⟨hN1, (hiff N).mpr hPN⟩
    · exact h0 r α β mq hv hinj
  · exact h0 r α β mq hv hinj

/-! ### The proposal (untrusted) -/

/-- The norm of `W₀ + W₁ y + W₂ y²` on `yⁿ = f`, `n = 2` or `3`. -/
def normW23 (f : CPoly F) (n : ℕ) (W : BPoly F) : CPoly F :=
  let w0 := W.getD 0 []
  let w1 := W.getD 1 []
  let w2 := W.getD 2 []
  if n = 2 then sub (mul w0 w0) (mul f (mul w1 w1))
  else
    add (add (mul w0 (mul w0 w0)) (mul f (mul w1 (mul w1 w1))))
      (sub (mul (mul f f) (mul w2 (mul w2 w2))) (smul 3 (mul f (mul w0 (mul w1 w2)))))

/-- **A proposed reduction on a curve of genus 1** (untrusted; `redOK` checks it): for a divisor
`Γ` of degree at least `4` on `yⁿ = f`, `(n, deg f) = (2, 3)` or `(3, 2)`, the function `W` of
pole order `deg Γ + 1` vanishing on `Γ` (a relation proposed by `ker`), its residual zero
`P′ = (a′, b′)` and the other points of the fibre of `a′`; when `W` has no residual zero (`Γ` is
principal), `Γ` itself with `m₂ = m₃ = 0`. -/
def redPropose (ker : List (CPoly F) → Option (List F)) (f : CPoly F) (n : ℕ)
    (l : List (F × F × ℕ)) : Option (List (F × F × ℕ × ℕ × ℕ) × List F × List F) :=
  let d := f.length - 1
  let Γ := l.filter fun q ↦ decide (q.2.2 ≠ 0)
  let s := (Γ.map fun q ↦ q.2.2).sum
  if ¬ ((n = 2 ∧ d = 3) ∨ (n = 3 ∧ d = 2)) ∨ s < 4 then none else
  -- a root of unity: the quotient of two points of the list on one fibre
  let ζo : Option F := if n = 2 then some (-1) else
    l.findSome? fun q ↦
      (l.find? fun q' ↦ decide (q'.1 = q.1 ∧ q'.2.1 ≠ q.2.1 ∧ q.2.1 ≠ 0)).map fun q' ↦
        q'.2.1 / q.2.1
  match ζo with
  | none => none
  | some ζ =>
    let M := s + 1
    match ker (colsNH f n d Γ M) with
    | none => none
    | some cs =>
      let W := lsumB cs (basisN n d M)
      let Q := trim (Γ.foldl (fun (Q : CPoly F) q ↦
        (List.range q.2.2).foldl (fun Q _ ↦ (divMod Q (linC q.1)).1) Q) (trim (normW23 f n W)))
      if Q.length = 1 then
        -- no residual zero: `Γ` is principal, `m₂ = m₃ = 0` (the function `1`)
        some (Γ.map fun q ↦ (q.1, q.2.1, q.2.2, 0, 0),
          (basisN n d s).map fun B ↦ (W.getD B.2 []).getD B.1 0, [1])
      else if Q.length ≠ 2 then none else
        let a' := -(Q.getD 0 0) / Q.getD 1 1
        let fib := l.filter fun q ↦ decide (q.1 = a')
        let V : Option (List (F × F × ℕ × ℕ × ℕ)) :=
          if fib.isEmpty then
            let w0 := evalC (W.getD 0 []) a'
            let w1 := evalC (W.getD 1 []) a'
            let w2 := evalC (W.getD 2 []) a'
            let c := evalC f a'
            -- the common root of `w₂ y² + w₁ y + w₀` and `yⁿ − c`
            let b' : F :=
              if w2 = 0 then -w0 / w1
              else (c - w1 / w2 * (w0 / w2)) / (w1 / w2 * (w1 / w2) - w0 / w2)
            some (Γ.map (fun q ↦ (q.1, q.2.1, q.2.2, 0, 0)) ++ [(a', b', 0, 1, 0)] ++
              (List.range (n - 1)).map fun k ↦ (a', ζ ^ (k + 1) * b', 0, 0, 1))
          else if fib.length ≠ n then none
          else
            -- `P′` is a point of the list: the one where `W` vanishes one order more
            (fib.find? fun q ↦ relOK (colsNH f n d [(q.1, q.2.1, q.2.2 + 1)] M) cs).map fun P ↦
              (l.filter fun q ↦ decide (q.2.2 ≠ 0 ∨ q.1 = a')).map fun q ↦
                (q.1, q.2.1, q.2.2, if q.1 = a' ∧ q.2.1 = P.2.1 then 1 else 0,
                  if q.1 = a' ∧ q.2.1 ≠ P.2.1 then 1 else 0)
        match V with
        | none => none
        | some V =>
          match ker (colsNH f n d (redDiv (fun m ↦ m.2.1 + m.2.2) V) n) with
          | none => none
          | some cs23 => some (V, cs, cs23)

/-- The product in the function field of `yⁿ = f` (components `0, …, n − 1`). -/
def mulBF (f : CPoly F) (n : ℕ) (U V : BPoly F) : BPoly F :=
  (List.range n).map fun k ↦
    (List.range n).foldl (fun (acc : CPoly F) i ↦
      (List.range n).foldl (fun (acc : CPoly F) j ↦
        if i + j = k then add acc (mul (U.getD i []) (V.getD j []))
        else if i + j = k + n then add acc (mul f (mul (U.getD i []) (V.getD j [])))
        else acc) acc) []

/-- **A proposed witness of `N Γ` from a reduction** (untrusted; `witWK` checks it): with `W₁₂`
of divisor `Γ + P′`, `W₃` of divisor `N m₃` (`tors₀` finds `N`, `ker` the relation) and
`div (x − a′) = P′ + m₃`, the function `W₃ W₁₂ᴺ/(x − a′)ᴺ`, as coefficients on
`basisN n d (N deg Γ)`; when `Γ` was found principal, the relation of the reduction itself. -/
def witPropose (ker : List (CPoly F) → Option (List F)) (f : CPoly F) (n : ℕ)
    (tors₀ : List (F × F × ℕ) → Option (Option ℕ)) (l : List (F × F × ℕ))
    (V : List (F × F × ℕ × ℕ × ℕ)) (cs12 : List F) : Option (List F) :=
  let d := f.length - 1
  let s := (l.map fun q ↦ q.2.2).sum
  let l₃ := (redDiv (fun m ↦ m.2.2) V).filter fun q ↦ decide (q.2.2 ≠ 0)
  let s₃ := (l₃.map fun q ↦ q.2.2).sum
  match tors₀ l₃, V.find? fun v ↦ decide (v.2.2.2.1 ≠ 0) with
  | some (some N), some v =>
    match ker (colsNH f n d (l₃.map fun q ↦ (q.1, q.2.1, N * q.2.2)) (N * s₃)) with
    | none => none
    | some c₃ =>
      let W₃ := lsumB c₃ (basisN n d (N * s₃))
      let W₁₂ := lsumB cs12 (basisN n d (s + 1))
      let W := (List.range N).foldl (fun (W : BPoly F) _ ↦
        (mulBF f n W W₁₂).map fun c ↦ (divMod c (linC v.1)).1) W₃
      some ((basisN n d (N * s)).map fun B ↦ (W.getD B.2 []).getD B.1 0)
  | _, none => if l₃.isEmpty then some cs12 else none
  | _, _ => none

/-- The proposals for a list of divisors (untrusted): each divisor with its proposed reduction
and, computed when asked for, the proposed witness. -/
def redTable (ker : List (CPoly F) → Option (List F)) (f : CPoly F) (n : ℕ)
    (tors₀ : List (F × F × ℕ) → Option (Option ℕ)) (divs : List (List (F × F × ℕ))) :
    List (List (F × F × ℕ) × Option (List (F × F × ℕ × ℕ × ℕ) × List F × List F) ×
      Thunk (Option (List F))) :=
  divs.map fun l ↦
    let pr := redPropose ker f n l
    (l, pr, Thunk.mk fun _ ↦
      match pr with
      | none => none
      | some (V, cs12, _) => witPropose ker f n tors₀ l V cs12)

/-- The proposal of the table for `l`, else `dflt l`. -/
def tblProp (tbl : List (List (F × F × ℕ) × Option (List (F × F × ℕ × ℕ × ℕ) × List F × List F) ×
      Thunk (Option (List F))))
    (dflt : List (F × F × ℕ) → Option (List (F × F × ℕ × ℕ × ℕ) × List F × List F))
    (l : List (F × F × ℕ)) : Option (List (F × F × ℕ × ℕ × ℕ) × List F × List F) :=
  match tbl.find? fun e ↦ decide (e.1 = l) with
  | some e => e.2.1
  | none => dflt l

/-- **Relations proposed from the table first** (untrusted, as `ker`): a proposed witness of the
table that is a relation among the columns, else `ker`. -/
def kerT (ker : List (CPoly F) → Option (List F))
    (tbl : List (List (F × F × ℕ) × Option (List (F × F × ℕ × ℕ × ℕ) × List F × List F) ×
      Thunk (Option (List F)))) (cols : List (CPoly F)) : Option (List F) :=
  match tbl.findSome? fun e ↦
      match e.2.2.get with
      | some c => if c.length = cols.length && relOK cols c then some c else none
      | none => none with
  | some c => some c
  | none => ker cols

end Red

end Sup
