import RischTragerBronstein.Mixed.UnifiedLogProd
import RischTragerBronstein.Mixed.UnifiedLogK

/-!
# Two exponentials of logarithms of rationals with independent exponents

`A = exp(q₁ log c)`, `B = exp(q₂ log d)`, `q₁ = m₁ x + n₁`, `q₂ = m₂ x + n₂`: whether the
field `C(x, A, B)` has transcendence degree `2` or `1` over `C(x)` depends on whether
`log c / log d` is rational, which `Realizes` does not fix (with `ρ(log 3) = ρ(log 2)` the
integrand `2ˣ/(3ˣ + 1)` has an elementary integral). Under `LogRelGS` (Gelfond–Schneider:
for multiplicatively independent positive rationals `c`, `d`, `log c / log d` is transcendental
over `ℚ`) the decision is made with the derivation rescaled by `1/log d`
(`hasElementaryIntegral_rescale_iff`): the variable is `x̃ = x log d`, `A′ = m₁ α A`,
`B′ = m₂ B`, `α = log c / log d`, decided in `ℚ(α)(x̃)(A)(B)` by `Tower.decideExpExp` over
`RFC.RatFuncC ℚ`. The expression must not contain `x` other than through a factor `1/x`
(`(2ˣ + 3ˣ)/x`, `2ˣ/(3ˣ + 1)`): then its value in `x̃` is a constant multiple of its value.

`mulIndep_of_chk`: two coprime integers `≥ 2` are multiplicatively independent (the `p`-adic
valuation of a prime factor of the first).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- **`LogRelGS`** (Gelfond–Schneider): the ratio of the logarithms of two multiplicatively
independent positive rationals is transcendental over `ℚ`. True for the real logarithms: the
ratio is irrational, and an algebraic irrational ratio `β` would make `d^β = c` algebraic. -/
def LogRelGS {E : Type*} [Field E] [CharZero E] (ρ : UE → E) (e : UE) : Prop :=
  ∀ c d : ℚ, UE.log (.cst c) ∈ e.nodes → UE.log (.cst d) ∈ e.nodes → 0 < c → 0 < d →
    (∀ p q : ℤ, c ^ p = d ^ q → p = 0 ∧ q = 0) →
    RFC.Transc (algebraMap ℚ E) (ρ (.log (.cst c)) / ρ (.log (.cst d)))

/-- Coprime integers `≥ 2`. -/
def mulIndepChk (c d : ℚ) : Bool :=
  c.den == 1 && d.den == 1 && decide (2 ≤ c.num) && decide (2 ≤ d.num) &&
    Int.gcd c.num d.num == 1

lemma mulIndep_of_chk {c d : ℚ} (h : mulIndepChk c d = true) :
    ∀ p q : ℤ, c ^ p = d ^ q → p = 0 ∧ q = 0 := by
  simp only [mulIndepChk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc, hd⟩, hc2⟩, hd2⟩, hg⟩ := h
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = c.num := ⟨c.num.toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = d.num := ⟨d.num.toNat, Int.toNat_of_nonneg (by omega)⟩
  have hca : c = (a : ℚ) := by
    rw [← Rat.coe_int_num_of_den_eq_one hc, ← ha]; rfl
  have hdb : d = (b : ℚ) := by
    rw [← Rat.coe_int_num_of_den_eq_one hd, ← hb]; rfl
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  have hgab : Nat.gcd a b = 1 := by
    rw [← ha, ← hb, Int.gcd_natCast_natCast] at hg; exact hg
  have hr : (Nat.minFac a).Prime := Nat.minFac_prime (by omega)
  haveI := Fact.mk hr
  have hra : Nat.minFac a ∣ a := Nat.minFac_dvd a
  have hrb : ¬ Nat.minFac a ∣ b := fun h' ↦ by
    have := Nat.dvd_gcd hra h'
    rw [hgab] at this
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)
  intro p q hpq
  have hv := congrArg (padicValRat (Nat.minFac a)) hpq
  rw [padicValRat.zpow, padicValRat.zpow, hca, hdb, padicValRat.of_nat, padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd hrb] at hv
  have hpos : 1 ≤ padicValNat (Nat.minFac a) a := one_le_padicValNat_of_dvd (by omega) hra
  have hp : p = 0 := by
    have : (p : ℤ) * (padicValNat (Nat.minFac a) a : ℤ) = 0 := by
      simpa using hv
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · omega
  refine ⟨hp, ?_⟩
  rw [hp, zpow_zero, hdb] at hpq
  exact (zpow_eq_one_iff_right₀ (by positivity) (by exact_mod_cast (by omega : b ≠ 1))).mp
    hpq.symm

/-- Is an element of `ℚ(α)` a rational number? (Accepts every rational number.) -/
def ratTestQ (c : RFC.RatFuncC ℚ) : Bool :=
  decide (c = (((RFC.canon c).1.getD 0 0 : ℚ) : RFC.RatFuncC ℚ))

lemma ratTestQ_ratCast (q : ℚ) : ratTestQ ((q : ℚ) : RFC.RatFuncC ℚ) = true := by
  unfold ratTestQ
  rw [canon_ratCast_getD (K := ℚ) q, Rat.cast_id]
  simp

/-- The exponents `[0, m α]` (with `α`) and `[0, m]`. -/
def ratioA (withα : Bool) (m : ℚ) : CPoly (RFC.RatFuncC ℚ) :=
  if withα then [0, ((m : ℚ) : RFC.RatFuncC ℚ) * RFC.tvar] else [0, ((m : ℚ) : RFC.RatFuncC ℚ)]

/-- The first exponent of the tower. -/
def ratioA1 (swap : Bool) (m₁ m₂ : ℚ) : CPoly (RFC.RatFuncC ℚ) :=
  if swap then ratioA false m₂ else ratioA true m₁

/-- The second exponent of the tower. -/
def ratioA2 (swap : Bool) (m₁ m₂ : ℚ) : CPoly (RFC.RatFuncC ℚ) :=
  if swap then ratioA true m₁ else ratioA false m₂

/-- One of two expressions. -/
def pick (swap : Bool) (A B : UE) : UE := if swap then B else A

/-- The decision with the tower order `t₁`, `t₂` (`swap`: `B` first). -/
def ratioDec (swap : Bool) (q₁ : UE) (c : ℚ) (q₂ : UE) (d : ℚ) (m₁ m₂ : ℚ) (e : UE) :
    Option Bool :=
  let A : UE := .exp (.mul q₁ (.log (.cst c)))
  let B : UE := .exp (.mul q₂ (.log (.cst d)))
  if CPoly.trim (CPoly.deriv (ratioA1 swap m₁ m₂)) = [] then none
  else if CPoly.trim (CPoly.deriv (ratioA2 swap m₁ m₂)) = [] then none
  else if Tower.expIndZCheck ratTestQ (ratioA1 swap m₁ m₂) (ratioA2 swap m₁ m₂) then
    (toMEk2 (.root 0 (.cst 0)) (pick swap A B) (pick swap B A) e).map fun t ↦
      Tower.decideExpExp (ratioA1 swap m₁ m₂) (ratioA2 swap m₁ m₂) (fun _ ↦ 0) t
  else none

/-- **`c^q₁`, `d^q₂` with linear `q₁`, `q₂`, under `LogRelGS`**: the decision in
`ℚ(α)(x̃)(A)(B)`, both tower orders tried. -/
def ratioRun (q₁ : UE) (c : ℚ) (q₂ : UE) (d : ℚ) (e : UE) : Option Bool :=
  match polyOf q₁, polyOf q₂ with
  | some p₁, some p₂ =>
    match CPoly.trim (CPoly.deriv p₁), CPoly.trim (CPoly.deriv p₂) with
    | [m₁], [m₂] =>
      if mulIndepChk c d && nodesIn e [.log (.cst c), .exp (.mul q₁ (.log (.cst c))),
          .log (.cst d), .exp (.mul q₂ (.log (.cst d)))] &&
          (noX e || ((divX e).map noX == some true)) then
        (ratioDec false q₁ c q₂ d m₁ m₂ e).orElse fun _ ↦ ratioDec true q₁ c q₂ d m₁ m₂ e
      else none
    | _, _ => none
  | _, _ => none

/-- **Two bases with independent logarithms (under `LogRelGS`).** -/
def ratioDecide (e : UE) : Option Bool :=
  match expArgsU e with
  | [a₁, a₂] =>
    match expLogArg a₁, expLogArg a₂ with
    | some (q₁, c₁), some (q₂, c₂) => ratioRun q₁ c₁ q₂ c₂ e
    | _, _ => none
  | _ => none

/-! ### Correctness -/

/-- `decideExpExp_spec` for the exponents `ratioA`, with an explicit derivation. -/
theorem ratioAux {E : Type} [Field E] [CharZero E] (D : Differential E) (swap : Bool)
    (α : E) (hα' : D.deriv α = 0) (hα : RFC.Transc (algebraMap ℚ E) α)
    (y t₁ t₂ : E) (hy : D.deriv y = 1) (m₁ m₂ : ℚ)
    (ht₁ : D.deriv t₁ = (if swap then (m₂ : E) else (m₁ : E) * α) * t₁) (h₁ : t₁ ≠ 0)
    (ht₂ : D.deriv t₂ = (if swap then (m₁ : E) * α else (m₂ : E)) * t₂) (h₂ : t₂ ≠ 0)
    (gen : ∀ z : E, z ∈ Subfield.closure (({y, t₁, t₂} : Set E) ∪ {c : E | D.deriv c = 0}))
    (hd1 : CPoly.trim (CPoly.deriv (ratioA1 swap m₁ m₂)) ≠ [])
    (hd2 : CPoly.trim (CPoly.deriv (ratioA2 swap m₁ m₂)) ≠ [])
    (hind : Tower.expIndZCheck ratTestQ (ratioA1 swap m₁ m₂)
      (ratioA2 swap m₁ m₂) = true) (t : GenAnti.ME) :
    @HasElementaryIntegral E _ D (t.ev (Tower.envEE (RFC.evalHom hα) y t₁ t₂ fun _ ↦ 0)) ↔
      Tower.decideExpExp (ratioA1 swap m₁ m₂)
        (ratioA2 swap m₁ m₂) (fun _ ↦ 0) t = true := by
  letI := D
  have hιc : ∀ r, (RFC.evalHom hα r)′ = 0 := evalHom_deriv α hα' hα
  have hιt : RFC.evalHom hα RFC.tvar = α := RFC.evalHom_tvar hα
  have hev : ∀ (w : Bool) (m : ℚ), eval₂ (RFC.evalHom hα) y (derivative (CPoly.toPoly (ratioA w m))) =
      if w then (m : E) * α else (m : E) := by
    intro w m
    cases w <;> simp [ratioA, CPoly.toPoly, hιt, map_ratCast]
  letI : Differential (RFC.RatFuncC ℚ) := ⟨0⟩
  refine Tower.decideExpExp_spec (R := RFC.RatFuncC ℚ) (L := E) (fun _ ↦ rfl) _ _ hd1 hd2
    (Tower.expIndZCheck_sound ratTestQ ratTestQ_ratCast hind) (RFC.evalHom hα) y t₁ t₂ hιc hy
    ?_ h₁ ?_ h₂ gen _ t
  · rw [ht₁]; cases swap <;> simp [hev, ratioA1]
  · rw [ht₂]; cases swap <;> simp [hev, ratioA2]

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [dE : Differential E]
  [Differential Kc] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the rescaled derivation
/-- **`ratioDec` is correct under `LogRelGS`.** -/
theorem ratioDec_spec (swap : Bool) (q₁ : UE) (c : ℚ) (q₂ : UE) (d : ℚ) (m₁ m₂ : ℚ) (e : UE)
    (p₁ p₂ : CPoly ℚ) (hp₁ : polyOf q₁ = some p₁) (hp₂ : polyOf q₂ = some p₂)
    (hm₁ : CPoly.trim (CPoly.deriv p₁) = [m₁]) (hm₂ : CPoly.trim (CPoly.deriv p₂) = [m₂])
    (hchk : mulIndepChk c d = true)
    (hN : nodesIn e [.log (.cst c), .exp (.mul q₁ (.log (.cst c))), .log (.cst d),
      .exp (.mul q₂ (.log (.cst d)))] = true)
    (hX : noX e = true ∨ (divX e).map noX = some true)
    (ans : Bool) (h : ratioDec swap q₁ c q₂ d m₁ m₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hGS : LogRelGS ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold ratioDec at h
  dsimp only at h
  split_ifs at h with hd1 hd2 hind
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  set A : UE := .exp (.mul q₁ (.log (.cst c))) with hA
  set B : UE := .exp (.mul q₂ (.log (.cst d))) with hB
  have hmc : UE.log (.cst c) ∈ e.nodes := hmem _ (by simp)
  have hmd : UE.log (.cst d) ∈ e.nodes := hmem _ (by simp)
  have hmA : A ∈ e.nodes := hmem _ (by simp)
  have hmB : B ∈ e.nodes := hmem _ (by simp)
  set Lc := ρ (.log (.cst c)) with hLc
  set Ld := ρ (.log (.cst d)) with hLd
  have hlc' : Lc′ = 0 := logCst_deriv x ρ e hR c hmc
  have hld' : Ld′ = 0 := logCst_deriv x ρ e hR d hmd
  have hchk' := hchk
  simp only [mulIndepChk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk'
  have hc0 : (0 : ℚ) < c := by
    have := hchk'.1.1.1.2
    have h1 := Rat.num_pos.mp (by omega : 0 < c.num)
    exact h1
  have hd0 : (0 : ℚ) < d := Rat.num_pos.mp (by omega : 0 < d.num)
  have hd1' : d ≠ 1 := fun h1 ↦ by rw [h1] at hchk'; simp at hchk'
  have hLd0 : Ld ≠ 0 := by
    have := hR.2.2.2.2 d hmd hd1' X X_ne_zero
    rwa [eval₂_X] at this
  have hα := hGS c d hmc hmd hc0 hd0 (mulIndep_of_chk hchk)
  set α := Lc / Ld with hαdef
  have hα' : α′ = 0 := by rw [hαdef, Derivation.leibniz_div, hlc', hld']; simp
  set φ : E := Ld⁻¹ with hφ
  have hφ0 : φ ≠ 0 := inv_ne_zero hLd0
  have hφ' : φ′ = 0 := by
    have h1 : (Ld * Ld⁻¹)′ = 0 := by rw [mul_inv_cancel₀ hLd0]; simp
    rw [Derivation.leibniz, hld', smul_zero, add_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hLd0
  have hdD : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun z ↦ rfl
  have hτA := hR.2.1 _ hmA
  have hτB := hR.2.1 _ hmB
  have hA0 : ρ A ≠ 0 := hτA.2
  have hB0 : ρ B ≠ 0 := hτB.2
  have hq₁' : (val x ρ q₁)′ = (m₁ : E) := by
    rw [deriv_polyOf x hx ρ q₁ p₁ hp₁, hm₁, aeval_short x _ (by simp)]; rfl
  have hq₂' : (val x ρ q₂)′ = (m₂ : E) := by
    rw [deriv_polyOf x hx ρ q₂ p₂ hp₂, hm₂, aeval_short x _ (by simp)]; rfl
  have hA' : (rescale dE φ).deriv (ρ A) = (m₁ : E) * α * ρ A := by
    rw [hdD, hτA.1]
    simp only [UE.val]
    rw [Derivation.leibniz, hlc', hq₁', hαdef, hφ]
    simp only [smul_zero, zero_add, smul_eq_mul]
    field_simp
    simp only [hLc, hA, mul_zero, zero_add]
    ring
  have hB' : (rescale dE φ).deriv (ρ B) = (m₂ : E) * ρ B := by
    rw [hdD, hτB.1]
    simp only [UE.val]
    rw [Derivation.leibniz, hld', hq₂', hφ]
    simp only [smul_zero, zero_add, smul_eq_mul]
    field_simp
    simp only [hLd, hB, mul_zero, zero_add]
  set y : E := Ld * x with hy
  have hy' : (rescale dE φ).deriv y = 1 := by
    rw [hdD, hy, Derivation.leibniz, hld', hx, hφ]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
    exact inv_mul_cancel₀ hLd0
  have hconstD : ∀ z : E, (rescale dE φ).deriv z = 0 ↔ z′ = 0 := fun z ↦ by
    rw [hdD]; exact ⟨fun h1 ↦ (mul_eq_zero.mp h1).resolve_left hφ0, fun h1 ↦ by rw [h1, mul_zero]⟩
  -- generation
  have gen : ∀ z : E, z ∈ Subfield.closure
      (({y, if swap then ρ B else ρ A, if swap then ρ A else ρ B} : Set E) ∪
        {c : E | (rescale dE φ).deriv c = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    have hcl : ∀ w : E, w′ = 0 → w ∈ Subfield.closure
        (({y, if swap then ρ B else ρ A, if swap then ρ A else ρ B} : Set E) ∪
          {c : E | (rescale dE φ).deriv c = 0}) := fun w hw ↦
      Subfield.subset_closure (Or.inr ((hconstD w).mpr hw))
    have hAm : ρ A ∈ Subfield.closure
        (({y, if swap then ρ B else ρ A, if swap then ρ A else ρ B} : Set E) ∪
          {c : E | (rescale dE φ).deriv c = 0}) := by
      cases swap
      · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
      · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inr rfl)))
    have hBm : ρ B ∈ Subfield.closure
        (({y, if swap then ρ B else ρ A, if swap then ρ A else ρ B} : Set E) ∪
          {c : E | (rescale dE φ).deriv c = 0}) := by
      cases swap
      · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inr rfl)))
      · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · exact hcl _ (by rw [deriv_algebraMap, hC, map_zero])
    · have e1 : w = φ * y := by rw [hy, hφ, ← mul_assoc, inv_mul_cancel₀ hLd0, one_mul]
      rw [e1]
      exact mul_mem (hcl _ hφ') (Subfield.subset_closure (Or.inl (Or.inl rfl)))
    · have hs' := hsub s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl | rfl
      · exact hcl _ hlc'
      · exact hAm
      · exact hcl _ hld'
      · exact hBm
  have key := ratioAux (rescale dE φ) swap α (by rw [hdD, hα', mul_zero]) hα y
    (if swap then ρ B else ρ A) (if swap then ρ A else ρ B) hy' m₁ m₂
    (by cases swap <;> simp [hA', hB']) (by cases swap <;> assumption)
    (by cases swap <;> simp [hA', hB']) (by cases swap <;> assumption)
    gen hd1 hd2 hind t
  set ρ' : UE → E := fun n ↦ if n = UE.root 0 (.cst 0) then 0 else ρ n with hρ'
  have hρ'e : ∀ n ∈ e.nodes, ρ' n = ρ n := fun n hn ↦ by
    have h1 : n ≠ UE.root 0 (.cst 0) := fun h1 ↦ by
      have := hsub n hn; rw [h1] at this; simp at this
    simp [hρ', h1]
  have hv : t.ev (Tower.envEE (RFC.evalHom hα) y (if swap then ρ B else ρ A)
      (if swap then ρ A else ρ B) fun _ ↦ 0) = val y ρ e := by
    rw [← val_congr' y ρ' ρ e hρ'e]
    refine toMEk2_val y ρ' (.root 0 (.cst 0)) (pick swap A B) (pick swap B A) _
      rfl ?_ ?_ ?_ e t ht
    · cases swap
      · exact (hρ'e _ hmA).symm
      · exact (hρ'e _ hmB).symm
    · cases swap
      · exact (hρ'e _ hmB).symm
      · exact (hρ'e _ hmA).symm
    · simp [Tower.envEE, hρ']
  rw [hv] at key
  rw [← hasElementaryIntegral_rescale_iff dE φ _ hφ0, ← key]
  rcases hX with hX | hX
  · rw [val_noX y x ρ e hX]
    exact (@hei_const_mul_iff E _ (rescale dE φ) φ _ (by rw [hdD, hφ', mul_zero]) hφ0).symm
  · obtain ⟨g, hg, hgX⟩ := Option.map_eq_some_iff.mp hX
    rw [divX_val y ρ e g hg, divX_val x ρ e g hg, val_noX y x ρ g hgX, hy, hφ, mul_inv,
      mul_assoc]

/-- **`ratioRun` is correct under `LogRelGS`.** -/
theorem ratioRun_spec (q₁ : UE) (c : ℚ) (q₂ : UE) (d : ℚ) (e : UE) (ans : Bool)
    (h : ratioRun q₁ c q₂ d e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hGS : LogRelGS ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold ratioRun at h
  split at h
  · rename_i p₁ p₂ hp₁ hp₂
    split at h
    · rename_i m₁ m₂ hm₁ hm₂
      split_ifs at h with hchk
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨hI, hN⟩, hX⟩ := hchk
      rcases h1 : ratioDec false q₁ c q₂ d m₁ m₂ e with _ | b
      · rw [h1] at h
        exact ratioDec_spec true q₁ c q₂ d m₁ m₂ e p₁ p₂ hp₁ hp₂ hm₁ hm₂ hI hN hX ans h hC x ρ
          hx hR hGS hG
      · rw [h1] at h
        cases h
        exact ratioDec_spec false q₁ c q₂ d m₁ m₂ e p₁ p₂ hp₁ hp₂ hm₁ hm₂ hI hN hX _ h1 hC x ρ
          hx hR hGS hG
    · cases h
  · cases h

/-- **`ratioDecide` is correct under `LogRelGS`.** -/
theorem ratioDecide_spec (e : UE) (ans : Bool) (h : ratioDecide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hGS : LogRelGS ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold ratioDecide at h
  split at h
  · split at h
    · exact ratioRun_spec _ _ _ _ e ans h hC x ρ hx hR hGS hG
    · cases h
  · cases h

end Spec

end Uni
