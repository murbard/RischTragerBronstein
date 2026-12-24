import RischTragerBronstein.Mixed.TrigTopEq231
import RischTragerBronstein.Mixed.MTFinal

/-!
# `∑ cⱼ e^{i j u}` over a tower: the decision (a231)

A realization `T` of height `k + 1` over the line or a curve, given over `ℚ`; a constant `κ` with
`κ² = −1`; `u = ∑ bⱼ tₖʲ` a polynomial in the last generator (`bn`), and `τ` with
`τ′ = κ u′ τ`, `L = F (k+1)(τ)` — `τ = e^{iu}`. The integrand
`c₀ + ∑ cⱼ τʲ` (`j ≠ 0` distinct integers), `c₀` a code of level `k + 1` and the `cⱼ = Aⱼ / Dⱼ`
polynomials in `tₖ` with pair coefficients.

`trigTopD` answers when
* `u′` has positive degree in `tₖ` (`degOK`), and
* `u′` is not a rational combination of the derivatives of the generators (`indepOK` — the
  certificate of the level `τ`: with it `τ` is transcendental over the tower in every extension,
  `hom_const`),
and then: **the integrand has an elementary integral iff every `y′ + κ j u′ y = cⱼ` is solvable
in `F (k+1)` (`rdeTop`) and `c₀` has an elementary integral (`elM`)** — `trigTop_sound`. Both
answers are proved; the answer `false` is a theorem of non-elementarity.

The proof is `expGen_decides` for the exponential `τ` over the base `F (k+1)`: the lift property
(`ExpLift`) is the realization over the constants of an extension; the equations descend because
`rdeTop` decides them in every realization (`rdeTop_iff`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

/-! ### Laurent polynomials as lists of terms -/

section Lists

variable {F₀ K : Type*} [Field F₀] [Field K] [Algebra F₀ K]

/-- The polynomial `∑ cⱼ X^{j + n₀} + c₀ X^{n₀}`. -/
noncomputable def lauPoly (terms : List (ℤ × F₀)) (n₀ : ℕ) (c0 : F₀) : F₀[X] :=
  (terms.map fun p ↦ Polynomial.monomial (p.1 + (n₀ : ℤ)).toNat p.2).sum +
    Polynomial.monomial n₀ c0

lemma lauPoly_aeval (τ : K) (hτ0 : τ ≠ 0) (n₀ : ℕ) (c0 : F₀) :
    ∀ terms : List (ℤ × F₀), (∀ p ∈ terms, 0 ≤ p.1 + n₀) →
      aeval τ (lauPoly terms n₀ c0) / τ ^ n₀ =
        algebraMap F₀ K c0 + (terms.map fun p ↦ algebraMap F₀ K p.2 * τ ^ p.1).sum
  | [], _ => by
    have h : τ ^ n₀ ≠ 0 := pow_ne_zero _ hτ0
    simp only [lauPoly, List.map_nil, List.sum_nil, zero_add, aeval_monomial, add_zero]
    field_simp
  | p :: l, h => by
    have ih := lauPoly_aeval τ hτ0 n₀ c0 l (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))
    have hp := h p List.mem_cons_self
    have key : τ ^ (p.1 + (n₀ : ℤ)).toNat = τ ^ p.1 * τ ^ n₀ := by
      rw [← zpow_natCast τ (p.1 + (n₀ : ℤ)).toNat, Int.toNat_of_nonneg hp, zpow_add₀ hτ0, zpow_natCast]
    have hn : τ ^ n₀ ≠ 0 := pow_ne_zero _ hτ0
    simp only [lauPoly, List.map_cons, List.sum_cons] at ih ⊢
    rw [add_assoc, map_add, add_div, ih, aeval_monomial, key]
    field_simp
    ring

lemma lauPoly_coeff (n₀ : ℕ) (c0 : F₀) (j : ℕ) : ∀ terms : List (ℤ × F₀),
    (lauPoly terms n₀ c0).coeff j =
      (terms.map fun p ↦ if (p.1 + (n₀ : ℤ)).toNat = j then p.2 else 0).sum +
        if n₀ = j then c0 else 0
  | [] => by simp [lauPoly, coeff_monomial]
  | p :: l => by
    have ih := lauPoly_coeff n₀ c0 j l
    simp only [lauPoly, List.map_cons, List.sum_cons] at ih ⊢
    rw [add_assoc, coeff_add, ih, coeff_monomial, add_assoc]

lemma le_sum_map {α : Type*} (f : α → ℕ) : ∀ l : List α, ∀ p ∈ l, f p ≤ (l.map f).sum
  | [], _, h => absurd h List.not_mem_nil
  | q :: l, p, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := le_sum_map f l p hm
      omega

lemma sum_ite_none {M : Type*} [AddCommMonoid M] (key : ℤ → Prop) [DecidablePred key] :
    ∀ l : List (ℤ × M), (∀ p ∈ l, ¬key p.1) → (l.map fun p ↦ if key p.1 then p.2 else 0).sum = 0
  | [], _ => rfl
  | p :: l, h => by
    rw [List.map_cons, List.sum_cons, if_neg (h p List.mem_cons_self), zero_add,
      sum_ite_none key l (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))]

lemma sum_ite_one {M : Type*} [AddCommMonoid M] (f : ℤ → ℕ) (p₀ : ℤ × M) :
    ∀ l : List (ℤ × M), (l.map Prod.fst).Nodup →
      (∀ p ∈ l, f p.1 = f p₀.1 → p.1 = p₀.1) → p₀ ∈ l →
      (l.map fun p ↦ if f p.1 = f p₀.1 then p.2 else 0).sum = p₀.2
  | [], _, _, h => absurd h List.not_mem_nil
  | q :: l, hnd, hinj, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | hm
    · rw [if_pos rfl, sum_ite_none (fun i ↦ f i = f p₀.1) l (fun p hp hk ↦ hnd.1 (by
        rw [← hinj p (List.mem_cons_of_mem _ hp) hk]
        exact List.mem_map_of_mem hp)), add_zero]
    · rw [if_neg (fun hk ↦ hnd.1 (by
        rw [hinj q List.mem_cons_self hk]
        exact List.mem_map_of_mem hm)), zero_add]
      exact sum_ite_one f p₀ l hnd.2 (fun p hp ↦ hinj p (List.mem_cons_of_mem _ hp)) hm

end Lists

/-! ### The decision -/

section Defs

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m)

/-- The polynomial `u = ∑ bⱼ tₖʲ` as a code of level `k + 1`. -/
def bCode (k : ℕ) (bn : GPoly (LC k)) : LC (k + 1) :=
  ((bn, [(MO Fc ks k).one]) : GFrac (LC k))

/-- A term `(A / D) τʲ`. -/
abbrev TTerm (k : ℕ) : Type := ℤ × GPoly (LC k × LC k) × GPoly (LC k × LC k)

/-- The exponents are distinct and not zero, the denominators are not zero. -/
def termsOK (k : ℕ) (terms : List (TTerm k)) : Bool :=
  terms.all (fun p ↦ decide (p.1 ≠ 0) && !GPoly.isZero (MO Fc ks k).cplx p.2.2) &&
    decide (terms.map Prod.fst).Nodup

/-- **The certificate of the level `τ = e^{iu}`**: `u′` is not a rational combination of the
derivatives of the generators. -/
def indepOK (k : ℕ) (bn : GPoly (LC k)) : Bool :=
  (mrel Fc ks (k + 1) ((MO Fc ks (k + 1)).deriv (bCode Fc ks k bn) :: gensDC Fc ks (k + 1))).all
    fun u ↦ u.getD 0 0 == 0

/-- **The decision** of `c₀ + ∑ (Aⱼ / Dⱼ) τʲ`, `τ = e^{iu}`. -/
def trigTopD (k : ℕ) (bn : GPoly (LC k)) (c0 : LC (k + 1)) (terms : List (TTerm k)) (N : ℕ) :
    Option Bool :=
  if degOK Fc ks k bn && indepOK Fc ks k bn && termsOK Fc ks k terms && curveShape Fc &&
      certC Fc ks lv (k + 1) then
    if terms.all (fun p ↦ (rdeTop Fc ks k bn p.1 p.2.1 p.2.2).isSome) then
      elM Fc ks lv (k + 1) c0 N
    else some false
  else none

end Defs

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}

/-- An answer of `trigTopD` carries the checks on the terms and the certificate of the tower. -/
lemma trigTopD_checks {k : ℕ} {bn : GPoly (LC k)} {c0 : LC (k + 1)} {terms : List (TTerm k)}
    {N : ℕ} {b : Bool} (h : trigTopD Fc ks lv k bn c0 terms N = some b) :
    termsOK Fc ks k terms = true ∧ certC Fc ks lv (k + 1) = true := by
  unfold trigTopD at h
  by_cases hchk : (degOK Fc ks k bn && indepOK Fc ks k bn && termsOK Fc ks k terms &&
      curveShape Fc && certC Fc ks lv (k + 1)) = true
  · simp only [Bool.and_eq_true] at hchk
    exact ⟨hchk.1.1.2, hchk.2⟩
  · rw [if_neg hchk] at h; cases h

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- The value at `tₖ` of a polynomial with pair coefficients. -/
noncomputable def evPC (κ : Cc) (k : ℕ) (p : GPoly (LC k × LC k)) : L :=
  p.foldr (fun c acc ↦ (T.ev k c.1 + algebraMap Cc L κ * T.ev k c.2) + T.ts k * acc) 0

lemma aeval_toPoly_MC (k : ℕ) (h : T.Tr k) (κ : Cc) (hκ : κ ^ 2 = -1)
    (p : GPoly (LC k × LC k)) :
    aeval (T.ts k) (GPoly.toPoly (T.MC k h κ hκ) p) = T.evPC κ k p := by
  induction p with
  | nil => simp [evPC]
  | cons c p ih =>
    rw [GPoly.toPoly_cons, map_add, map_mul, aeval_C, aeval_X, ih, T.sem_MC]
    change (((T.MP k h).sem c.1 : T.F k) : L) +
      algebraMap Cc L κ * (((T.MP k h).sem c.2 : T.F k) : L) + _ = _
    rw [T.sem_MP, T.sem_MP]
    rfl

lemma evPC_mem (k : ℕ) (h : T.Tr k) (κ : Cc) (hκ : κ ^ 2 = -1) (p : GPoly (LC k × LC k)) :
    T.evPC κ k p ∈ T.F (k + 1) := by
  rw [← T.aeval_toPoly_MC k h κ hκ, ← T.coe_phi]
  exact (T.phi k _).2

lemma ev_bCode (k : ℕ) (h : T.Tr k) (bn : GPoly (LC k)) :
    T.ev (k + 1) (bCode Fc ks k bn) = T.evP k bn := by
  change T.evP k bn / T.evP k [(MO Fc ks k).one] = _
  have h1 : T.evP k [(MO Fc ks k).one] = 1 := by
    simp only [evP, evPL, List.foldr_cons, List.foldr_nil, mul_zero, add_zero]
    change T.ev k (MO Fc ks k).one = 1
    rw [← T.sem_MP k h, (T.MP k h).sem_one]
    rfl
  rw [h1, div_one]

lemma aeval_gCode (k : ℕ) (h : T.Tr k) (hkn : k < T.n) (κ : Cc) (hκ : κ ^ 2 = -1)
    (bn : GPoly (LC k)) (n : ℤ) :
    aeval (T.ts k) (GPoly.toPoly (T.MC k h κ hκ) (gCode Fc ks k bn n)) =
      algebraMap Cc L κ * (n : L) * (T.ev (k + 1) (bCode Fc ks k bn))′ := by
  rw [T.toPoly_gCode, map_mul, aeval_C, T.toPoly_wKC k h hkn,
    ← deriv_aeval_eq_implicitDeriv (T.ts k) (T.wPoly k) (T.deriv_ts_aeval k),
    T.aeval_toPoly (T.MP k h) (T.sem_MP k h), T.ev_bCode k h]
  congr 1
  change ((algebraMap Cc (T.F k) κ * ((n : ℚ) : T.F k) : T.F k) : L) = _
  push_cast
  rfl

/-- **The top-level equations are decided**, on values. -/
theorem rdeTop_iff' (k : ℕ) (hM : T.MixHyp (k + 1))
    (hck : ∀ a, ks k = .exp a →
      ∀ u ∈ mrel Fc ks k ((MO Fc ks k).deriv a :: gensDC Fc ks k), u.getD 0 0 = 0)
    (κ : Cc) (hκ : κ ^ 2 = -1) (bn : GPoly (LC k)) (hdb : degOK Fc ks k bn = true)
    (n : ℤ) (hn : n ≠ 0) (A D : GPoly (LC k × LC k))
    (hD : GPoly.isZero (MO Fc ks k).cplx D = false) :
    (∃ y : L, y ∈ T.F (k + 1) ∧
      y′ + algebraMap Cc L κ * (n : L) * (T.ev (k + 1) (bCode Fc ks k bn))′ * y =
        T.evPC κ k A / T.evPC κ k D) ↔
      (rdeTop Fc ks k bn n A D).isSome = true := by
  have hk : T.Tr k := hM.tr.of_succ
  have hkn : k < T.n := T.lt_of_transcendental (hM.tr k (by omega))
  have hD0 : GPoly.toPoly (T.MC k hk κ hκ) D ≠ 0 := fun h0 ↦ by
    rw [(GPoly.isZero_iff _ D).mpr h0] at hD
    exact Bool.noConfusion hD
  rw [← T.rdeTop_iff k hM hck κ hκ bn hdb n hn A D hD0, T.aeval_gCode k hk hkn,
    T.aeval_toPoly_MC, T.aeval_toPoly_MC]

set_option maxHeartbeats 4000000 in
/-- **`c₀ + ∑ cⱼ e^{i j u}` over a tower is decided**: every answer of `trigTopD` is correct, in
every realization `T` of height `k + 1` and every field `L = F (k+1)(τ)`, `τ′ = κ u′ τ`,
`κ² = −1`. -/
theorem trigTop_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (k : ℕ) (hn : T.n = k + 1) (κ : Cc) (hκ : κ ^ 2 = -1) (bn : GPoly (LC k))
    (c0 : LC (k + 1)) (terms : List (TTerm k)) (N : ℕ) (b : Bool)
    (hD : trigTopD Fc ks lv k bn c0 terms N = some b)
    (τ : L) (hτ0 : τ ≠ 0)
    (hτ : τ′ = algebraMap Cc L κ * (T.ev (k + 1) (bCode Fc ks k bn))′ * τ)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (k + 1)) {τ}) :
    HasElementaryIntegral (T.ev (k + 1) c0 +
      (terms.map fun p ↦ T.evPC κ k p.2.1 / T.evPC κ k p.2.2 * τ ^ p.1).sum) ↔ b = true := by
  classical
  unfold trigTopD at hD
  by_cases hchk : (degOK Fc ks k bn && indepOK Fc ks k bn && termsOK Fc ks k terms &&
      curveShape Fc && certC Fc ks lv (k + 1)) = true
  swap
  · rw [if_neg hchk] at hD; cases hD
  rw [if_pos hchk] at hD
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hdb, hind⟩, htok⟩, hsh⟩, hc⟩ := hchk
  have hcl : certLevel Fc ks lv k = true := by
    have hc' := hc
    rw [certX_succ, Bool.and_eq_true] at hc'; exact hc'.2
  have MS := T.mspecs hmon hdeg lv (k + 1) (by omega) hc
  have hM := MS.hyp
  have hk : T.Tr k := hM.tr.of_succ
  have hkn : k < T.n := by omega
  have hck : ∀ a, ks k = .exp a →
      ∀ u ∈ mrel Fc ks k ((MO Fc ks k).deriv a :: gensDC Fc ks k), u.getD 0 0 = 0 :=
    fun a hka ↦ certLevel_exp hka hcl
  have hindc : ∀ u ∈ mrel Fc ks (k + 1)
      ((MO Fc ks (k + 1)).deriv (bCode Fc ks k bn) :: gensDC Fc ks (k + 1)), u.getD 0 0 = 0 :=
    fun u hu ↦ by simpa [indepOK] using List.all_eq_true.mp hind u hu
  simp only [termsOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at htok
  obtain ⟨hterm, hnd⟩ := htok
  set bq := bCode Fc ks k bn with hbq
  -- the exponential `τ` over the base `F (k + 1)`
  obtain ⟨η, hηdef⟩ : ∃ η : T.F (k + 1),
      η = algebraMap Cc (T.F (k + 1)) κ * (T.val (k + 1) bq)′ := ⟨_, rfl⟩
  have hηL : ((η : T.F (k + 1)) : L) = algebraMap Cc L κ * (T.ev (k + 1) bq)′ := by
    rw [hηdef]; rfl
  have ht' : τ′ = algebraMap (T.F (k + 1)) L η * τ := by
    rw [hτ]
    congr 1
    exact hηL.symm
  have hgenK : IntermediateField.adjoin (T.F (k + 1)) {τ} = ⊤ :=
    eq_top_iff.mpr fun z _ ↦ hgen z
  have hEl : IsElementaryExtension (T.F (k + 1)) L :=
    isElementaryExtension_exp (F₀ := T.F (k + 1)) τ hgenK hτ0
      (algebraMap Cc L κ * T.ev (k + 1) bq)
      ⟨algebraMap Cc (T.F (k + 1)) κ * T.val (k + 1) bq, rfl⟩ (by
        rw [logDeriv, hτ, mul_div_assoc, div_self hτ0, mul_one, Derivation.leibniz,
          deriv_algebraMap, T.hC, map_zero, smul_zero, add_zero, smul_eq_mul])
  -- the tower inside `F (k + 1)`
  obtain ⟨Tk, hTkn, hTkev, hTkgen, -⟩ := T.exists_sub (k + 1) (by omega)
  have hc0L : algebraMap (T.F (k + 1)) L (Tk.ev (k + 1) c0) = T.ev (k + 1) c0 :=
    hTkev (k + 1) le_rfl c0
  -- the coefficients
  obtain ⟨cF, hcFdef⟩ : ∃ cF : TTerm k → T.F (k + 1), cF = fun p ↦
      T.phi k (GPoly.toPoly (T.MC k hk κ hκ) p.2.1) /
        T.phi k (GPoly.toPoly (T.MC k hk κ hκ) p.2.2) := ⟨_, rfl⟩
  have hcF : ∀ p, ((cF p : T.F (k + 1)) : L) = T.evPC κ k p.2.1 / T.evPC κ k p.2.2 := fun p ↦ by
    rw [hcFdef]
    change ((T.phi k _ : T.F (k + 1)) : L) / ((T.phi k _ : T.F (k + 1)) : L) = _
    rw [T.coe_phi, T.coe_phi, T.aeval_toPoly_MC, T.aeval_toPoly_MC]
  obtain ⟨tv, htvdef⟩ : ∃ tv : List (ℤ × T.F (k + 1)), tv = terms.map fun p ↦ (p.1, cF p) :=
    ⟨_, rfl⟩
  obtain ⟨n₀, hn₀def⟩ : ∃ n₀ : ℕ, n₀ = (terms.map fun p ↦ p.1.natAbs).sum := ⟨_, rfl⟩
  have hn₀ : ∀ p ∈ terms, 0 ≤ p.1 + (n₀ : ℤ) := fun p hp ↦ by
    have := le_sum_map (fun p : TTerm k ↦ p.1.natAbs) terms p hp
    rw [← hn₀def] at this
    omega
  have htvmem : ∀ q ∈ tv, ∃ p ∈ terms, q = (p.1, cF p) := fun q hq ↦ by
    rw [htvdef] at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨p, hp, rfl⟩
  have htv : ∀ q ∈ tv, 0 ≤ q.1 + (n₀ : ℤ) := fun q hq ↦ by
    obtain ⟨p, hp, rfl⟩ := htvmem q hq
    exact hn₀ p hp
  obtain ⟨c0F, hc0F⟩ : ∃ c0F : T.F (k + 1), c0F = Tk.ev (k + 1) c0 := ⟨_, rfl⟩
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : (T.F (k + 1))[X], Λ = lauPoly tv n₀ c0F := ⟨_, rfl⟩
  have hform : T.ev (k + 1) c0 +
      (terms.map fun p ↦ T.evPC κ k p.2.1 / T.evPC κ k p.2.2 * τ ^ p.1).sum =
      (0 : L)′ + aeval τ Λ / τ ^ n₀ +
        aeval τ (0 : (T.F (k + 1))[X]) / aeval τ (1 : (T.F (k + 1))[X]) := by
    rw [hΛdef, lauPoly_aeval τ hτ0 n₀ c0F tv htv, map_zero, map_zero, zero_div, add_zero,
      zero_add, hc0F, hc0L, htvdef, List.map_map]
    congr 2
    refine List.map_congr_left (fun p _ ↦ ?_)
    simp only [Function.comp]
    rw [← hcF p]
    rfl
  have hnd' : (tv.map Prod.fst).Nodup := by
    rw [htvdef, List.map_map]
    exact hnd
  have hcoefn : Λ.coeff n₀ = c0F := by
    rw [hΛdef, lauPoly_coeff, if_pos rfl,
      sum_ite_none (fun i ↦ (i + (n₀ : ℤ)).toNat = n₀) tv (fun q hq hkq ↦ by
        obtain ⟨p, hp, rfl⟩ := htvmem q hq
        have hk' : (p.1 + (n₀ : ℤ)).toNat = n₀ := hkq
        have := hn₀ p hp
        exact (hterm p hp).1 (by omega)), zero_add]
  have hcoefp : ∀ p ∈ terms, Λ.coeff (p.1 + (n₀ : ℤ)).toNat = cF p := fun p hp ↦ by
    have hpm : (p.1, cF p) ∈ tv := by
      rw [htvdef]
      exact List.mem_map_of_mem (f := fun p : TTerm k ↦ (p.1, cF p)) hp
    have hp1 := hn₀ p hp
    have hp0 := (hterm p hp).1
    rw [hΛdef, lauPoly_coeff, if_neg (by omega), add_zero]
    exact sum_ite_one (fun i ↦ (i + (n₀ : ℤ)).toNat) (p.1, cF p) tv hnd' (fun q hq hkq ↦ by
      have := htv q hq
      have hk' : (q.1 + (n₀ : ℤ)).toNat = (p.1 + (n₀ : ℤ)).toNat := hkq
      change q.1 = p.1
      omega) hpm
  have hcoef0 : ∀ j, j ≠ n₀ → (∀ p ∈ terms, (p.1 + (n₀ : ℤ)).toNat ≠ j) → Λ.coeff j = 0 :=
    fun j hj hno ↦ by
      rw [hΛdef, lauPoly_coeff, if_neg (Ne.symm hj), add_zero]
      exact sum_ite_none (fun i ↦ (i + (n₀ : ℤ)).toNat = j) tv (fun q hq ↦ by
        obtain ⟨p, hp, rfl⟩ := htvmem q hq
        exact hno p hp)
  -- the coefficients are values of codes
  let P : T.F (k + 1) → Prop := fun f ↦ f = 0 ∨ ∃ A D : GPoly (LC k × LC k),
    GPoly.isZero (MO Fc ks k).cplx D = false ∧ (f : L) = T.evPC κ k A / T.evPC κ k D
  have hΛP : ∀ j, j ≠ n₀ → P (Λ.coeff j) := fun j hj ↦ by
    by_cases hex : ∃ p ∈ terms, (p.1 + (n₀ : ℤ)).toNat = j
    · obtain ⟨p, hp, rfl⟩ := hex
      rw [hcoefp p hp]
      exact Or.inr ⟨p.2.1, p.2.2, (hterm p hp).2, hcF p⟩
    · push_neg at hex
      exact Or.inl (hcoef0 j hj hex)
  -- the equations in `F (k + 1)` and on values
  have heq : ∀ (m : ℤ) (f : T.F (k + 1)),
      (∃ y : T.F (k + 1), y′ + (m : T.F (k + 1)) * η * y = f) ↔
        ∃ y : L, y ∈ T.F (k + 1) ∧
          y′ + algebraMap Cc L κ * (m : L) * (T.ev (k + 1) bq)′ * y = (f : L) := fun m f ↦ by
    have em : (((m : T.F (k + 1)) : T.F (k + 1)) : L) = (m : L) := by norm_cast
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, y.2, ?_⟩
      have := congrArg Subtype.val hy
      rw [show ((y′ + (m : T.F (k + 1)) * η * y : T.F (k + 1)) : L) =
        (y : L)′ + ((m : T.F (k + 1)) : L) * (η : L) * (y : L) from rfl, hηL, em] at this
      linear_combination this
    · rintro ⟨y, hyF, hy⟩
      refine ⟨⟨y, hyF⟩, Subtype.ext ?_⟩
      rw [show (((⟨y, hyF⟩ : T.F (k + 1))′ + (m : T.F (k + 1)) * η * ⟨y, hyF⟩ : T.F (k + 1)) : L) =
        y′ + ((m : T.F (k + 1)) : L) * (η : L) * y from rfl, hηL, em]
      linear_combination hy
  -- the lift property
  have hlift : ExpLift (K := L) (T.F (k + 1)) τ η P := by
    intro E _ _ _ _ hE
    haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
    obtain ⟨TE, hTEn, hTEts, hTEev, hTEmem⟩ := T.exists_lift E
    set ψ := algebraMap L E with hψ
    have MSE := TE.mspecs hmon hdeg lv (k + 1) (by omega) hc
    have hME := MSE.hyp
    have hψd : ∀ z : L, (ψ z)′ = ψ z′ := fun z ↦ deriv_algebraMap z
    have hκE0 : (ψ (algebraMap Cc L κ))′ = 0 := by
      rw [hψd, deriv_algebraMap, T.hC, map_zero, map_zero]
    obtain ⟨κE, hκEL⟩ : ∃ κE : constants E, algebraMap (constants E) E κE =
        ψ (algebraMap Cc L κ) := ⟨⟨ψ (algebraMap Cc L κ), hκE0⟩, rfl⟩
    have hκE : κE ^ 2 = -1 := by
      apply (algebraMap (constants E) E).injective
      rw [map_pow, hκEL, ← map_pow, ← map_pow, hκ]
      simp
    have hκE0' : κE ≠ 0 := fun h0 ↦ by
      rw [h0] at hκE
      norm_num at hκE
    have hevPC : ∀ p : GPoly (LC k × LC k), TE.evPC κE k p = ψ (T.evPC κ k p) := fun p ↦ by
      induction p with
      | nil => simp [evPC]
      | cons c p ih =>
        simp only [evPC, List.foldr_cons] at ih ⊢
        rw [ih, hTEev, hTEev, hTEts, hκEL]
        simp only [map_add, map_mul]
    refine ⟨TE.F (k + 1), TE.derivClosed (k + 1), fun f ↦ hTEmem (k + 1) _ f.2, ?_, ?_⟩
    · -- `τ` stays transcendental: the certificate of the level
      have hτE : (ψ τ)′ = algebraMap (TE.F (k + 1)) E
          (algebraMap (constants E) (TE.F (k + 1)) κE * (TE.val (k + 1) bq)′) * ψ τ := by
        rw [hψd, hτ, map_mul, map_mul, ← hψd, ← hTEev, ← hκEL]
        rfl
      refine transcendental_exponential (F := TE.F (k + 1)) _ ((map_ne_zero ψ).mpr hτ0) hτE
        (fun n hn z hz ↦ ?_)
      by_contra hz0
      refine TE.hom_const (k + 1) hME hindc (-(n : constants E) * κE)
        (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)) hκE0') (z : E) z.2
        (fun h ↦ hz0 (Subtype.ext h)) ?_
      have h1 := congrArg Subtype.val hz
      rw [show ((z′ : TE.F (k + 1)) : E) = (z : E)′ from rfl,
        show (((n : TE.F (k + 1)) * (algebraMap (constants E) (TE.F (k + 1)) κE *
          (TE.val (k + 1) bq)′) * z : TE.F (k + 1)) : E) =
          ((n : TE.F (k + 1)) : E) * (algebraMap (constants E) E κE * (TE.ev (k + 1) bq)′) *
            (z : E) from rfl,
        show ((n : TE.F (k + 1)) : E) = (n : E) by norm_cast] at h1
      rw [h1, map_mul, map_neg, map_natCast]
      ring
    · rintro m hm f hPf ⟨y, hyF, hy⟩
      rcases hPf with rfl | ⟨A, D, hDz, hf⟩
      · exact ⟨0, by simp⟩
      · have hy' : y′ + algebraMap (constants E) E κE * (m : E) * (TE.ev (k + 1) bq)′ * y =
            TE.evPC κE k A / TE.evPC κE k D := by
          rw [hevPC, hevPC, ← map_div₀, ← hf, hκEL, hTEev, hψd]
          rw [show ψ ((f : T.F (k + 1)) : L) = algebraMap L E (algebraMap (T.F (k + 1)) L f)
            from rfl, ← hy,
            show algebraMap L E (algebraMap (T.F (k + 1)) L η) = ψ ((η : T.F (k + 1)) : L)
            from rfl, hηL, map_mul]
          ring
        have hokE := (TE.rdeTop_iff' k hME hck κE hκE bn hdb m hm A D hDz).mp ⟨y, hyF, hy'⟩
        obtain ⟨y0, hy0F, hy0⟩ := (T.rdeTop_iff' k hM hck κ hκ bn hdb m hm A D hDz).mpr hokE
        exact (heq m f).mpr ⟨y0, hy0F, by rw [hf]; exact hy0⟩
  -- the constant term
  have hasc : HasElementaryIntegral (algebraMap (T.F (k + 1)) L (Λ.coeff n₀)) →
      HasElementaryIntegralIn (algebraMap (T.F (k + 1)) L (Λ.coeff n₀)) := fun hel ↦ by
    rw [hcoefn, hc0F] at hel ⊢
    obtain ⟨N₀, hN₀⟩ := elM_decides_any (lv := lv) hmon hdeg hsh Tk (k + 1) hTkn hc hTkgen c0
    obtain ⟨b', -, hiff, hIn⟩ := hN₀ N₀ le_rfl
    exact HasElementaryIntegralIn.of_base hEl
      (hIn (hiff.mp (HasElementaryIntegral.of_extension hEl hel)))
  have key := expGen_decides (F₀ := T.F (k + 1)) τ hgenK η hτ0 ht' P hlift (0 : L) Λ n₀ hΛP 0 1 0
    squarefree_one (fun h ↦ not_isUnit_X (isUnit_of_dvd_one h)) (by simp) (by simp)
    (one_dvd _) hasc
  rw [← hform] at key
  -- the Risch equations are the checks
  have hcast : ∀ p ∈ terms, (((p.1 + (n₀ : ℤ)).toNat : ℕ) : T.F (k + 1)) - (n₀ : T.F (k + 1)) =
      ((p.1 : ℤ) : T.F (k + 1)) := fun p hp ↦ by
    have h1 : (((p.1 + (n₀ : ℤ)).toNat : ℕ) : ℤ) = p.1 + n₀ := Int.toNat_of_nonneg (hn₀ p hp)
    have h2 : ((((p.1 + (n₀ : ℤ)).toNat : ℕ) : ℤ) : T.F (k + 1)) =
        ((p.1 + n₀ : ℤ) : T.F (k + 1)) := by rw [h1]
    push_cast at h2
    rw [h2]
    ring
  have hR : (∀ j, j ≠ n₀ → ∃ y : T.F (k + 1),
      y′ + ((j : T.F (k + 1)) - n₀) * η * y = Λ.coeff j) ↔
      terms.all (fun p ↦ (rdeTop Fc ks k bn p.1 p.2.1 p.2.2).isSome) = true := by
    rw [List.all_eq_true]
    constructor
    · intro h p hp
      have hp0 := (hterm p hp).1
      have hpn := hn₀ p hp
      obtain ⟨y, hy⟩ := h (p.1 + (n₀ : ℤ)).toNat (by omega)
      rw [hcoefp p hp, hcast p hp] at hy
      refine (T.rdeTop_iff' k hM hck κ hκ bn hdb p.1 hp0 p.2.1 p.2.2 (hterm p hp).2).mp ?_
      rw [← hcF p]
      exact (heq p.1 (cF p)).mp ⟨y, hy⟩
    · intro h j hj
      by_cases hex : ∃ p ∈ terms, (p.1 + (n₀ : ℤ)).toNat = j
      · obtain ⟨p, hp, rfl⟩ := hex
        rw [hcoefp p hp, hcast p hp]
        refine (heq p.1 (cF p)).mpr ?_
        rw [hcF p]
        exact (T.rdeTop_iff' k hM hck κ hκ bn hdb p.1 (hterm p hp).1 p.2.1 p.2.2
          (hterm p hp).2).mpr (h p hp)
      · push_neg at hex
        exact ⟨0, by rw [hcoef0 j hj hex]; simp⟩
  have hc0iff : ∀ b0, elM Fc ks lv (k + 1) c0 N = some b0 →
      (HasElementaryIntegral (algebraMap (T.F (k + 1)) L (Λ.coeff n₀)) ↔ b0 = true) :=
    fun b0 hb0 ↦ by
      obtain ⟨hiff, hIn⟩ := elM_sound hmon hdeg hsh Tk (k + 1) hTkn hc hTkgen c0 N b0 hb0
      rw [hcoefn, hc0F]
      exact ⟨fun hel ↦ hiff.mp (HasElementaryIntegral.of_extension hEl hel),
        fun hb ↦ hIn hb L hEl⟩
  split_ifs at hD with hall
  · rw [key, hc0iff b hD]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨one_dvd _, hR.mpr hall, h⟩⟩
  · obtain rfl := Option.some.inj hD
    simp only [Bool.false_eq_true, iff_false]
    intro hel
    exact hall (hR.mp (key.mp hel).2.1)

end MTower

end Curves.MT
