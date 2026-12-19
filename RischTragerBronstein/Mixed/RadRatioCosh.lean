import RischTragerBronstein.Mixed.SinhSub
import RischTragerBronstein.Mixed.ProdFresh
import RischTragerBronstein.Mixed.ReadField

/-!
# Constant-ratio radicals (`root(n, c a) = root(n, c) root(n, a)`) and `L = cosh t` (a172)

Two `UOK` transformations for algebraic/logarithmic integrands whose radicands differ by a
rational constant factor (including `c < 0`, where the real open domain is empty and the decision
holds over `ℂ`, e.g. `r111`, `r700`, `r706`) and for `acosh L = log(L + √(L² - 1))`:

1. **`Uni.RR.rrRun`** (`rrRun_ok : UOK D → UOK (rrRun D n c a₁ a₂)`):
   When `root(n, a₁)` and `root(n, a₂)` are nodes of `e` whose polynomial radicands satisfy
   `a₁ = c · a₂` (`c ≠ 0`, `a₂ ≠ 0`), and `fr = root(n, cst c)` is fresh (`fr ∉ e.nodes`), in any
   differential field `[CharZero F']` with `x′ = 1`:
   * `poly_val_ne_zero`: `val x ρ a₂ ≠ 0` (by induction on polynomial degree via differentiation),
     hence `ρ (root(n, a₂)) ≠ 0`;
   * `ζ := ρ (root(n, a₁)) / ρ (root(n, a₂))` satisfies `ζⁿ = c ≠ 0`, hence `ζ ≠ 0` and `ζ′ = 0`,
     so `ζ` lies in `K'` (`hconst`);
   * replacing `root(n, a₁)` by `fr · root(n, a₂)` (`rrRepl`) and stripping top-level constant
     factors in `ℚ` and `fr` (`stripFr`) yields an expression `q₁` in the remaining nodes of `e`
     whose value differs from `e`'s by a nonzero constant factor, preserving `Realizes`, `Gen`,
     and `HasElementaryIntegral` (`RM.hei_const_mul_iff`) with no branch hypothesis.
2. **`Uni.CH.chD` and `Uni.CH.chDecide`** (`chD_ok : UOK D → UOK (chD D)`, `chDecide_spec`):
   The counterpart of a160's `L = sinh t` (`Mixed/SinhSub.lean`) for `acosh L = log(L + C)`,
   `C = root(2, R)` with `R = L² - 1` (`L = q + p x`, `p ≠ 0`). With `D = (C/p) d/dx`,
   `D A = 1`, `E = L + C` satisfies `D E = E` and `1/E = L - C`, so
   `L = (E + 1/E)/2 = cosh t`, `C = (E - 1/E)/2 = sinh t`, `x = (cosh t - q)/p`,
   `dx/dt = sinh t / p`.

No Schanuel axiom: `#print axioms` uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.show false

namespace Uni

/-! ### 1. Constant-ratio polynomial radicals (`Uni.RR`) -/

namespace RR

open UE CPoly Biquad

/-- Replace `root(n, a₁)` by `root(n, cst c) · root(n, a₂)` throughout `UE`. -/
def rrRepl (n : ℕ) (c : ℚ) (a₁ a₂ : UE) : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add u v => .add (rrRepl n c a₁ a₂ u) (rrRepl n c a₁ a₂ v)
  | .mul u v => .mul (rrRepl n c a₁ a₂ u) (rrRepl n c a₁ a₂ v)
  | .neg u => .neg (rrRepl n c a₁ a₂ u)
  | .inv u => .inv (rrRepl n c a₁ a₂ u)
  | .root m u =>
    if m = n ∧ u = a₁ then .mul (.root n (.cst c)) (.root n a₂)
    else .root m (rrRepl n c a₁ a₂ u)
  | .exp u => .exp (rrRepl n c a₁ a₂ u)
  | .log u => .log (rrRepl n c a₁ a₂ u)
  | .atan u => .atan (rrRepl n c a₁ a₂ u)

/-- A nonzero constant expression built from nonzero rationals, `fr`, `*`, `-`, `⁻¹`. -/
def isConstFr (fr : UE) : UE → Bool
  | .cst q => decide (UE.cst q = fr) || decide (q ≠ 0)
  | .mul a b => decide (UE.mul a b = fr) || (isConstFr fr a && isConstFr fr b)
  | .neg a => decide (UE.neg a = fr) || isConstFr fr a
  | .inv a => decide (UE.inv a = fr) || isConstFr fr a
  | e => decide (e = fr)

/-- Factor `u` into `(c_fac, q_keep)` with `isConstFr fr c_fac = true` and `u = c_fac * q_keep`. -/
def stripFr (fr : UE) : UE → UE × UE
  | .mul a b =>
    if isConstFr fr (.mul a b) then (.mul a b, .cst 1)
    else
      let ra := stripFr fr a
      let rb := stripFr fr b
      (.mul ra.1 rb.1,
        if ra.2 == .cst 1 then rb.2 else if rb.2 == .cst 1 then ra.2 else .mul ra.2 rb.2)
  | .neg a =>
    if isConstFr fr (.neg a) then (.neg a, .cst 1)
    else
      let ra := stripFr fr a
      (.neg ra.1, ra.2)
  | .inv a =>
    if isConstFr fr (.inv a) then (.inv a, .cst 1)
    else
      let ra := stripFr fr a
      (.inv ra.1, .inv ra.2)
  | u =>
    if isConstFr fr u then (u, .cst 1) else (.cst 1, u)

/-- Cleaned expression after replacing `root(n, a₁)` and stripping constant factors. -/
def rrClean (n : ℕ) (c : ℚ) (a₁ a₂ e : UE) : UE :=
  (stripFr (.root n (.cst c)) (rrRepl n c a₁ a₂ e)).2

/-- Exact checks for the radical-ratio reading `root(n, a₁) = root(n, c) · root(n, a₂)`. -/
def rrOK (n : ℕ) (c : ℚ) (a₁ a₂ e : UE) : Bool :=
  let r₁ := UE.root n a₁
  let r₂ := UE.root n a₂
  let fr := UE.root n (.cst c)
  let q₁ := rrClean n c a₁ a₂ e
  decide (n ≠ 0) && decide (c ≠ 0) &&
    decide (r₁ ∈ e.nodes) && decide (r₂ ∈ e.nodes) && decide (a₁ ≠ a₂) &&
    decide (fr ∉ e.nodes) &&
    (match polyOf a₁, polyOf a₂ with
      | some p₁, some p₂ =>
        decide (CPoly.trim p₂ ≠ []) &&
          decide (CPoly.trim p₁ = CPoly.trim (CPoly.smul c p₂))
      | _, _ => false) &&
    e.nodes.all (fun s ↦ decide (s = r₁ ∨ (rrRepl n c a₁ a₂ s = s ∧ s ∈ q₁.nodes))) &&
    q₁.nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
    decide (r₂ ∈ q₁.nodes)

/-- Run `D` on the cleaned expression when `rrOK` passes. -/
def rrRun (D : UE → Option Bool) (n : ℕ) (c : ℚ) (a₁ a₂ e : UE) : Option Bool :=
  if rrOK n c a₁ a₂ e then D (rrClean n c a₁ a₂ e) else none

section Proofs

variable {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
  [Differential K'] [Differential F'] [DifferentialAlgebra K' F']
  [CharZero K'] [CharZero F']

private lemma ratCast_deriv (hC : ∀ c : K', c′ = 0) (q : ℚ) : ((q : F'))′ = 0 := by
  rw [← map_ratCast (algebraMap K' F') q, deriv_algebraMap, hC, map_zero]

private lemma algRat_deriv (hC : ∀ c : K', c′ = 0) (q : ℚ) : ((algebraMap ℚ F' q))′ = 0 := by
  rw [eq_ratCast]
  exact ratCast_deriv hC q

private lemma deriv_eval₂_rat (hC : ∀ c : K', c′ = 0) {x : F'} (hx : x′ = 1) (Q : ℚ[X]) :
    (Q.eval₂ (algebraMap ℚ F') x)′ = (Polynomial.derivative Q).eval₂ (algebraMap ℚ F') x := by
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.eval₂_add, map_add, ihp, ihq, Polynomial.derivative_add, Polynomial.eval₂_add]
  | monomial k c =>
    rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial]
    cases k with
    | zero =>
      have h0 : c * ((0 : ℕ) : ℚ) = 0 := by simp
      rw [h0, pow_zero, mul_one, Polynomial.monomial_zero_right, Polynomial.eval₂_zero]
      exact algRat_deriv hC c
    | succ m =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, algRat_deriv hC c, mul_zero, add_zero,
        Derivation.leibniz_pow, hx]
      simp only [Polynomial.eval₂_monomial, eq_ratCast, Nat.add_sub_cancel,
        smul_eq_mul, mul_one, nsmul_eq_mul]
      push_cast
      ring

private lemma eval₂_ne_zero_aux (hC : ∀ c : K', c′ = 0) {x : F'} (hx : x′ = 1) :
    ∀ (d : ℕ) (Q : ℚ[X]), Q.natDegree ≤ d → Q ≠ 0 → Q.eval₂ (algebraMap ℚ F') x ≠ 0
  | 0, Q, hd, hQ => by
    have hd0 : Q.natDegree = 0 := Nat.eq_zero_of_le_zero hd
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hQ ⊢
    have hc : Q.coeff 0 ≠ 0 := fun hc0 ↦ hQ (by rw [hc0, map_zero])
    simp only [Polynomial.eval₂_C, eq_ratCast]
    exact Rat.cast_ne_zero.mpr hc
  | d + 1, Q, hd, hQ => by
    by_cases hle : Q.natDegree ≤ d
    · exact eval₂_ne_zero_aux hC hx d Q hle hQ
    · have hdeg_eq : Q.natDegree = d + 1 := by omega
      have hderiv_ne : Polynomial.derivative Q ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : ℚ[X] ↦ p.coeff d) h0
        simp only [Polynomial.coeff_zero, Polynomial.coeff_derivative] at hc
        rw [← hdeg_eq] at hc
        have hlc : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
        have hnat : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [hdeg_eq] at hlc hc
        have hc' : Q.coeff (d + 1) * ((d + 1 : ℕ) : ℚ) = 0 := by push_cast at hc ⊢; exact hc
        exact mul_ne_zero hlc hnat hc'
      have hderiv_deg : (Polynomial.derivative Q).natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
        rw [Polynomial.coeff_derivative]
        have hgt : Q.natDegree < N + 1 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      intro hval0
      have hd0 : (Polynomial.derivative Q).eval₂ (algebraMap ℚ F') x = 0 := by
        rw [← deriv_eval₂_rat hC hx Q, hval0, map_zero]
      exact eval₂_ne_zero_aux hC hx d (Polynomial.derivative Q) hderiv_deg hderiv_ne hd0

/-- A nonzero polynomial in `x` over `ℚ` evaluates to a nonzero element in any differential field
of characteristic zero with `x′ = 1`. -/
lemma poly_val_ne_zero (hC : ∀ c : K', c′ = 0) {x : F'} (hx : x′ = 1)
    {p : CPoly ℚ} (hp : CPoly.trim p ≠ []) : P x p ≠ 0 := by
  have htoPoly : CPoly.toPoly p ≠ 0 := fun h0 ↦ hp ((CPoly.trim_eq_nil_iff p).mpr h0)
  have hev := eval₂_ne_zero_aux hC hx (CPoly.toPoly p).natDegree (CPoly.toPoly p) le_rfl htoPoly
  simpa [P, Polynomial.aeval_def] using hev

/-- If `ζⁿ = c` (`n ≠ 0`, `c ∈ ℚ`, `c ≠ 0`), then `ζ ≠ 0` and `ζ′ = 0`. -/
lemma root_rat_const_deriv (hC : ∀ c : K', c′ = 0) {n : ℕ} (hn : n ≠ 0) {c : ℚ} (hc : c ≠ 0)
    {ζ : F'} (hζ : ζ ^ n = (c : F')) : ζ ≠ 0 ∧ ζ′ = 0 := by
  have hcF : (c : F') ≠ 0 := Rat.cast_ne_zero.mpr hc
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hζ
    exact hcF hζ.symm
  refine ⟨hζ0, ?_⟩
  have hd := congrArg Differential.deriv hζ
  change (ζ ^ n)′ = ((c : F'))′ at hd
  rw [ratCast_deriv hC c, Derivation.leibniz_pow] at hd
  simp only [smul_eq_mul, nsmul_eq_mul, ← mul_assoc] at hd
  have hnF : (n : F') ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpow_ne : ζ ^ (n - 1) ≠ 0 := pow_ne_zero _ hζ0
  exact (mul_eq_zero.mp hd).resolve_left (mul_ne_zero hnF hpow_ne)

private lemma isConstFr_spec (hC : ∀ c : K', c′ = 0) {fr : UE} (x : F') (ρ₁ : UE → F')
    (hfrv : val x ρ₁ fr = ρ₁ fr) (hfr0 : ρ₁ fr ≠ 0) (hfrd : (ρ₁ fr)′ = 0) :
    ∀ {u : UE}, isConstFr fr u = true → val x ρ₁ u ≠ 0 ∧ (val x ρ₁ u)′ = 0
  | .cst q, h => by
    simp only [isConstFr, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with heq | hq
    · rw [heq, hfrv]; exact ⟨hfr0, hfrd⟩
    · exact ⟨Rat.cast_ne_zero.mpr hq, ratCast_deriv hC q⟩
  | .mul a b, h => by
    simp only [isConstFr, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with heq | ⟨ha, hb⟩
    · rw [heq, hfrv]; exact ⟨hfr0, hfrd⟩
    · obtain ⟨ha0, had⟩ := isConstFr_spec hC x ρ₁ hfrv hfr0 hfrd ha
      obtain ⟨hb0, hbd⟩ := isConstFr_spec hC x ρ₁ hfrv hfr0 hfrd hb
      refine ⟨mul_ne_zero ha0 hb0, ?_⟩
      simp only [UE.val, Derivation.leibniz, smul_eq_mul, had, hbd, mul_zero, add_zero]
  | .neg a, h => by
    simp only [isConstFr, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with heq | ha
    · rw [heq, hfrv]; exact ⟨hfr0, hfrd⟩
    · obtain ⟨ha0, had⟩ := isConstFr_spec hC x ρ₁ hfrv hfr0 hfrd ha
      exact ⟨neg_ne_zero.mpr ha0, by simp only [UE.val, map_neg, had, neg_zero]⟩
  | .inv a, h => by
    simp only [isConstFr, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with heq | ha
    · rw [heq, hfrv]; exact ⟨hfr0, hfrd⟩
    · obtain ⟨ha0, had⟩ := isConstFr_spec hC x ρ₁ hfrv hfr0 hfrd ha
      refine ⟨inv_ne_zero ha0, ?_⟩
      change ((val x ρ₁ a)⁻¹)′ = 0
      have h1 : (val x ρ₁ a * (val x ρ₁ a)⁻¹)′ = 0 := by
        rw [mul_inv_cancel₀ ha0, Derivation.map_one_eq_zero]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, had, mul_zero, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left ha0
  | .x, h | .add _ _, h | .root _ _, h | .exp _, h | .log _, h | .atan _, h => by
    simp only [isConstFr, decide_eq_true_eq] at h
    rw [h, hfrv]; exact ⟨hfr0, hfrd⟩

private lemma stripFr_spec (fr : UE) (x : F') (ρ₁ : UE → F') :
    ∀ u : UE, isConstFr fr (stripFr fr u).1 = true ∧
      val x ρ₁ u = val x ρ₁ (stripFr fr u).1 * val x ρ₁ (stripFr fr u).2
  | .mul a b => by
    simp only [stripFr]
    by_cases hc : isConstFr fr (.mul a b) = true
    · rw [if_pos hc]; simp [hc, UE.val]
    · rw [if_neg hc]
      obtain ⟨hca, hva⟩ := stripFr_spec fr x ρ₁ a
      obtain ⟨hcb, hvb⟩ := stripFr_spec fr x ρ₁ b
      have hc_mul : isConstFr fr (.mul (stripFr fr a).1 (stripFr fr b).1) = true := by
        simp [isConstFr, hca, hcb]
      refine ⟨hc_mul, ?_⟩
      dsimp only
      split_ifs with hqa1 hqb1
      · have hqa : (stripFr fr a).2 = .cst 1 := by simpa using hqa1
        simp only [UE.val, hva, hvb, hqa, Rat.cast_one, mul_one]; ring
      · have hqb : (stripFr fr b).2 = .cst 1 := by simpa using hqb1
        simp only [UE.val, hva, hvb, hqb, Rat.cast_one, mul_one]; ring
      · simp only [UE.val, hva, hvb]; ring
  | .neg a => by
    simp only [stripFr]
    split_ifs with hc
    · simp [hc, UE.val]
    · obtain ⟨hca, hva⟩ := stripFr_spec fr x ρ₁ a
      exact ⟨by simp [isConstFr, hca], by simp only [UE.val, hva, neg_mul]⟩
  | .inv a => by
    simp only [stripFr]
    split_ifs with hc
    · simp [hc, UE.val]
    · obtain ⟨hca, hva⟩ := stripFr_spec fr x ρ₁ a
      exact ⟨by simp [isConstFr, hca], by simp only [UE.val, hva, mul_inv]⟩
  | .x | .cst _ | .add _ _ | .root _ _ | .exp _ | .log _ | .atan _ => by
    simp only [stripFr]
    split_ifs with hc
    · simp [hc, UE.val]
    · exact ⟨by simp [isConstFr], by simp [UE.val]⟩

private lemma rrRepl_val {n : ℕ} {c : ℚ} {a₁ a₂ : UE} (x : F') (ρ₁ : UE → F')
    (hprod : ρ₁ (.root n (.cst c)) * ρ₁ (.root n a₂) = ρ₁ (.root n a₁)) :
    ∀ w : UE, (∀ s ∈ w.nodes, s = .root n a₁ ∨ rrRepl n c a₁ a₂ s = s) →
      val x ρ₁ (rrRepl n c a₁ a₂ w) = val x ρ₁ w
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add u v, h => by
    simp only [rrRepl, UE.val,
      rrRepl_val x ρ₁ hprod u (fun s hs ↦ h s (List.mem_append_left _ hs)),
      rrRepl_val x ρ₁ hprod v (fun s hs ↦ h s (List.mem_append_right _ hs))]
  | .mul u v, h => by
    simp only [rrRepl, UE.val,
      rrRepl_val x ρ₁ hprod u (fun s hs ↦ h s (List.mem_append_left _ hs)),
      rrRepl_val x ρ₁ hprod v (fun s hs ↦ h s (List.mem_append_right _ hs))]
  | .neg u, h => by simp only [rrRepl, UE.val, rrRepl_val x ρ₁ hprod u h]
  | .inv u, h => by simp only [rrRepl, UE.val, rrRepl_val x ρ₁ hprod u h]
  | .root m u, h => by
    by_cases hm : m = n ∧ u = a₁
    · obtain ⟨rfl, rfl⟩ := hm
      simp only [rrRepl, and_self, ↓reduceIte, UE.val]
      exact hprod
    · have hself := h (.root m u) (List.mem_append_right _ (List.mem_singleton_self _))
      rcases hself with heq | hfix
      · exact absurd (UE.root.inj heq) hm
      · rw [hfix]
  | .exp u, h => by
    have hself := h (.exp u) (List.mem_append_right _ (List.mem_singleton_self _))
    rcases hself with heq | hfix
    · cases heq
    · rw [hfix]
  | .log u, h => by
    have hself := h (.log u) (List.mem_append_right _ (List.mem_singleton_self _))
    rcases hself with heq | hfix
    · cases heq
    · rw [hfix]
  | .atan u, h => by
    have hself := h (.atan u) (List.mem_append_right _ (List.mem_singleton_self _))
    rcases hself with heq | hfix
    · cases heq
    · rw [hfix]

/-- **`rrRun` is `UOK` for every `UOK` decider `D` (no branch hypothesis).** -/
theorem rrRun_ok (D : UE → Option Bool) (hD : UOK D) (n : ℕ) (c : ℚ) (a₁ a₂ : UE) :
    UOK (rrRun D n c a₁ a₂) := by
  intro e ans h K₀ F₀ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold rrRun at h
  split_ifs at h with hok
  simp only [rrOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn0, hc0⟩, hr₁⟩, hr₂⟩, _⟩, hfresh⟩, hpoly⟩, he_nodes⟩, hq_sub⟩, hr₂_q⟩ := hok
  set r₁ := UE.root n a₁
  set r₂ := UE.root n a₂
  set fr := UE.root n (.cst c)
  set q₁ := rrClean n c a₁ a₂ e
  cases hp₁ : polyOf a₁ with
  | none => rw [hp₁] at hpoly; simp at hpoly
  | some p₁ =>
    rw [hp₁] at hpoly
    cases hp₂ : polyOf a₂ with
    | none => rw [hp₂] at hpoly; simp at hpoly
    | some p₂ =>
      rw [hp₂] at hpoly
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpoly
      obtain ⟨hp₂_nz, hp₁_eq⟩ := hpoly
      -- 1. `val x ρ a₂ ≠ 0`, `ρ r₂ ≠ 0`, and `val x ρ a₁ = c * val x ρ a₂`
      have hva₂_nz : val x ρ a₂ ≠ 0 := by
        rw [UE.polyOf_val x ρ a₂ p₂ hp₂]
        exact poly_val_ne_zero hC hx hp₂_nz
      have hρ₂_pow : ρ r₂ ^ n = val x ρ a₂ := hR.1 n a₂ hr₂
      have hρ₁_pow : ρ r₁ ^ n = val x ρ a₁ := hR.1 n a₁ hr₁
      have hρ₂_nz : ρ r₂ ≠ 0 := by
        intro h0
        rw [h0, zero_pow hn0] at hρ₂_pow
        exact hva₂_nz hρ₂_pow.symm
      have hva_rel : val x ρ a₁ = (c : F₀) * val x ρ a₂ := by
        rw [UE.polyOf_val x ρ a₁ p₁ hp₁, UE.polyOf_val x ρ a₂ p₂ hp₂,
          ← P_trim' x p₁, hp₁_eq, P_trim', P_smul]
      -- 2. `ζ := ρ r₁ / ρ r₂` satisfies `ζⁿ = c`, hence `ζ ≠ 0`, `ζ′ = 0`, `ζ ∈ range (algebraMap K₀ F₀)`
      set ζ : F₀ := ρ r₁ / ρ r₂
      have hζ_pow : ζ ^ n = (c : F₀) := by
        simp only [ζ, div_pow, hρ₁_pow, hρ₂_pow, hva_rel, mul_div_cancel_right₀ _ hva₂_nz]
      obtain ⟨hζ_nz, hζ_deriv⟩ := root_rat_const_deriv hC hn0 hc0 hζ_pow
      obtain ⟨ζK, hζK⟩ := hconst ζ hζ_deriv
      -- 3. `Realizes x ρ q₁` and `Gen K₀ x ρ q₁`
      have hR_q₁ : Realizes x ρ q₁ := realizes_mono hq_sub hR
      have hG_q₁ : Gen K₀ x ρ q₁ := by
        intro z
        refine (adjoin_le_iff.mpr ?_) (hG z)
        rintro y (rfl | ⟨s, hs, rfl⟩)
        · exact subset_adjoin K₀ _ (Set.mem_insert _ _)
        · rcases he_nodes s hs with rfl | ⟨_, hs_q⟩
          · have hr₁_eq : ρ r₁ = algebraMap K₀ F₀ ζK * ρ r₂ := by
              rw [hζK]; simp only [ζ, div_mul_cancel₀ _ hρ₂_nz]
            rw [hr₁_eq]
            exact (adjoin K₀ _).mul_mem ((adjoin K₀ _).algebraMap_mem ζK)
              (subset_adjoin K₀ _ (Set.mem_insert_of_mem _ ⟨r₂, hr₂_q, rfl⟩))
          · exact subset_adjoin K₀ _ (Set.mem_insert_of_mem _ ⟨s, hs_q, rfl⟩)
      -- 4. Value relation `val x ρ e = k_const * val x ρ q₁` via `ρ₁ = Function.update ρ fr ζ`
      set ρ₁ : UE → F₀ := Function.update ρ fr ζ with hρ₁
      have hagree_e : ∀ s ∈ e.nodes, ρ s = ρ₁ s := by
        intro s hs
        rw [hρ₁, Function.update_of_ne]
        rintro rfl; exact hfresh hs
      have hagree_q₁ : ∀ s ∈ q₁.nodes, ρ s = ρ₁ s := fun s hs ↦ hagree_e s (hq_sub s hs)
      have hρ₁_fr : ρ₁ fr = ζ := by rw [hρ₁, Function.update_self]
      have hprod : ρ₁ fr * ρ₁ r₂ = ρ₁ r₁ := by
        rw [hρ₁_fr, ← hagree_e r₂ hr₂, ← hagree_e r₁ hr₁]
        exact div_mul_cancel₀ _ hρ₂_nz
      have hval_repl : val x ρ₁ (rrRepl n c a₁ a₂ e) = val x ρ e := by
        rw [rrRepl_val x ρ₁ hprod e fun s hs ↦ (he_nodes s hs).imp_right And.left]
        exact (val_congr x ρ ρ₁ e hagree_e).symm
      obtain ⟨hc_fac, hstrip_val⟩ := stripFr_spec fr x ρ₁ (rrRepl n c a₁ a₂ e)
      obtain ⟨hk_nz, hk_deriv⟩ := isConstFr_spec hC x ρ₁ rfl
        (by rw [hρ₁_fr]; exact hζ_nz) (by rw [hρ₁_fr]; exact hζ_deriv) hc_fac
      have hval_q₁ : val x ρ₁ q₁ = val x ρ q₁ :=
        (val_congr x ρ ρ₁ q₁ hagree_q₁).symm
      have hval_tot : val x ρ e = val x ρ₁ (stripFr fr (rrRepl n c a₁ a₂ e)).1 * val x ρ q₁ := by
        rw [← hval_repl, hstrip_val, ← hval_q₁]; rfl
      have hdec := hD q₁ ans h K₀ F₀ hC hconst x ρ hx hR_q₁ hG_q₁
      rw [hdec, hval_tot]
      exact (RM.hei_const_mul_iff hk_nz hk_deriv (val x ρ q₁)).symm

end Proofs

end RR

/-! ### 2. The change of variable `L = cosh t` (`Uni.CH`) -/

namespace CH

open UE CPoly Biquad

/-- **The data of a substitution**: `L` with `linOf L = (q, p)`, the radicand `R` of
`C = root(2, R)` (`R = L² - 1`). -/
structure Dat where
  L : UE
  R : UE
  q : ℚ
  p : ℚ
  deriving DecidableEq, Repr

/-- `C = root(2, R)`. -/
def Dat.C (d : Dat) : UE := .root 2 d.R

/-- `L + C`. -/
def Dat.LC (d : Dat) : UE := .add d.L d.C

/-- `A = log(L + C)`, the parser's `acosh L`. -/
def Dat.A (d : Dat) : UE := .log d.LC

/-- `eᵗ`. -/
def Ex : UE := .exp .x

/-- `x = ((eᵗ + e⁻ᵗ)/2 − q)/p`. -/
def Dat.XcT (d : Dat) : UE :=
  .mul (.add (.mul (.cst (1 / 2)) (.add Ex (.inv Ex))) (.cst (-d.q))) (.cst (1 / d.p))

/-- `C = (eᵗ − e⁻ᵗ)/2`. -/
def SnT : UE := .mul (.cst (1 / 2)) (.add Ex (.neg (.inv Ex)))

/-- **The reading in `t`**. -/
def sig (d : Dat) : UE → UE
  | .x => d.XcT
  | .cst c => .cst c
  | .add a b => .add (sig d a) (sig d b)
  | .mul a b => .mul (sig d a) (sig d b)
  | .neg a => .neg (sig d a)
  | .inv a => .inv (sig d a)
  | .root n a => if UE.root n a = d.C then SnT else .root n (sig d a)
  | .exp a => .exp (sig d a)
  | .log a => if UE.log a = d.A then .x else .log (sig d a)
  | .atan a => .atan (sig d a)

/-- **The reading back**: `t ↦ A`, `eᵗ ↦ L + C`, the images of `x` and `C` back to them. -/
def tau (d : Dat) : UE → UE
  | .x => d.A
  | .cst c => .cst c
  | .add a b => .add (tau d a) (tau d b)
  | .mul a b =>
    if UE.mul a b = d.XcT then .x else if UE.mul a b = SnT then d.C
    else .mul (tau d a) (tau d b)
  | .neg a => .neg (tau d a)
  | .inv a => .inv (tau d a)
  | .root n a => .root n (tau d a)
  | .exp a => if a = .x then d.LC else .exp (tau d a)
  | .log a => .log (tau d a)
  | .atan a => .atan (tau d a)

/-- **The expression in `t`**: `(C/p) · sig e`. -/
def newE (d : Dat) (e : UE) : UE := .mul (.mul SnT (.cst (1 / d.p))) (sig d e)

/-- **The checks**: `linOf L = (q, p)`, `p ≠ 0`, `R = L² − 1` as polynomials, `A` a node of `e`,
the reading back faithful on `e` and on its nodes. -/
def ok (d : Dat) (e : UE) : Bool :=
  decide (AT.linOf d.L = some (d.q, d.p)) && decide (d.p ≠ 0) &&
    decide (((polyOf d.R).map CPoly.trim) =
      ((polyOf (.add (.mul d.L d.L) (.cst (-1)))).map CPoly.trim)) &&
    (polyOf d.R).isSome &&
    decide (d.A ∈ e.nodes) && decide (tau d (sig d e) = e) &&
    e.nodes.all fun n ↦ decide (tau d (sig d n) = n)

/-- The candidates: the nodes `log(L + root(2, R))` of `e` with `L` linear. -/
def cands (e : UE) : List Dat :=
  e.nodes.eraseDups.filterMap fun n ↦
    match n with
    | .log (.add L (.root 2 R)) =>
      match AT.linOf L with
      | some (q, p) => if p ≠ 0 then some ⟨L, R, q, p⟩ else none
      | none => none
    | _ => none

/-- **The decision after `L = cosh t`** by a decision function `D`. -/
def chD (D : UE → Option Bool) (e : UE) : Option Bool :=
  (cands e).findSome? fun d ↦ if ok d e then D (newE d e) else none

lemma Ex_nodes : Ex.nodes = [Ex] := rfl
lemma XcT_nodes (d : Dat) : d.XcT.nodes = [Ex, Ex] := rfl
lemma SnT_nodes : SnT.nodes = [Ex, Ex] := rfl

lemma nodes_sig (d : Dat) (hR : d.R.nodes = []) (hL : d.L.nodes = []) :
    ∀ (m n' : UE), n' ∈ (sig d m).nodes →
      n' = Ex ∨ ∃ n ∈ m.nodes, n ≠ d.C ∧ n ≠ d.A ∧ n' = sig d n
  | .x, n', h => Or.inl (by simpa [sig, XcT_nodes] using h)
  | .cst _, n', h => by simp [sig, nodes] at h
  | .add a b, n', h => by
    simp only [sig, nodes, List.mem_append] at h
    rcases h with h | h
    · rcases nodes_sig d hR hL a n' h with h' | ⟨n, hn, h1, h2, h3⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n, by simp [nodes, hn], h1, h2, h3⟩
    · rcases nodes_sig d hR hL b n' h with h' | ⟨n, hn, h1, h2, h3⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n, by simp [nodes, hn], h1, h2, h3⟩
  | .mul a b, n', h => by
    simp only [sig, nodes, List.mem_append] at h
    rcases h with h | h
    · rcases nodes_sig d hR hL a n' h with h' | ⟨n, hn, h1, h2, h3⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n, by simp [nodes, hn], h1, h2, h3⟩
    · rcases nodes_sig d hR hL b n' h with h' | ⟨n, hn, h1, h2, h3⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n, by simp [nodes, hn], h1, h2, h3⟩
  | .neg a, n', h => by
    simp only [sig, nodes] at h
    rcases nodes_sig d hR hL a n' h with h' | ⟨n, hn, h1, h2, h3⟩
    · exact Or.inl h'
    · exact Or.inr ⟨n, by simpa [nodes] using hn, h1, h2, h3⟩
  | .inv a, n', h => by
    simp only [sig, nodes] at h
    rcases nodes_sig d hR hL a n' h with h' | ⟨n, hn, h1, h2, h3⟩
    · exact Or.inl h'
    · exact Or.inr ⟨n, by simpa [nodes] using hn, h1, h2, h3⟩
  | .root k a, n', h => by
    by_cases hc : UE.root k a = d.C
    · left
      simp only [sig, if_pos hc, SnT_nodes, List.mem_cons, List.not_mem_nil, or_false,
        or_self] at h
      exact h
    · simp only [sig, if_neg hc, nodes, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · rcases nodes_sig d hR hL a n' h with h' | ⟨n, hn, h1, h2, h3⟩
        · exact Or.inl h'
        · exact Or.inr ⟨n, by simp [nodes, hn], h1, h2, h3⟩
      · refine Or.inr ⟨.root k a, by simp [nodes], hc, by simp [Dat.A], ?_⟩
        simp [sig, if_neg hc]
  | .exp a, n', h => by
    simp only [sig, nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases nodes_sig d hR hL a n' h with h' | ⟨n, hn, h1, h2, h3⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n, by simp [nodes, hn], h1, h2, h3⟩
    · exact Or.inr ⟨.exp a, by simp [nodes], by simp [Dat.C], by simp [Dat.A], by simp [sig]⟩
  | .log a, n', h => by
    by_cases hc : UE.log a = d.A
    · simp [sig, if_pos hc, nodes] at h
    · simp only [sig, if_neg hc, nodes, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · rcases nodes_sig d hR hL a n' h with h' | ⟨n, hn, h1, h2, h3⟩
        · exact Or.inl h'
        · exact Or.inr ⟨n, by simp [nodes, hn], h1, h2, h3⟩
      · refine Or.inr ⟨.log a, by simp [nodes], by simp [Dat.C], hc, ?_⟩
        simp [sig, if_neg hc]
  | .atan a, n', h => by
    simp only [sig, nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases nodes_sig d hR hL a n' h with h' | ⟨n, hn, h1, h2, h3⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n, by simp [nodes, hn], h1, h2, h3⟩
    · exact Or.inr ⟨.atan a, by simp [nodes], by simp [Dat.C], by simp [Dat.A], by simp [sig]⟩

lemma A_nodes (d : Dat) (hR : d.R.nodes = []) (hL : d.L.nodes = []) :
    d.A.nodes = [d.C, d.A] := by
  simp [Dat.A, Dat.LC, Dat.C, nodes, hR, hL]

lemma sig_mem (d : Dat) (hR : d.R.nodes = []) (hL : d.L.nodes = []) :
    ∀ (m n : UE), n ∈ m.nodes → n ≠ d.C → n ≠ d.A → sig d n ∈ (sig d m).nodes
  | .x, n, h, _, _ => by simp [nodes] at h
  | .cst _, n, h, _, _ => by simp [nodes] at h
  | .add a b, n, h, h1, h2 => by
    simp only [nodes, List.mem_append] at h
    simp only [sig, nodes, List.mem_append]
    rcases h with h | h
    · exact Or.inl (sig_mem d hR hL a n h h1 h2)
    · exact Or.inr (sig_mem d hR hL b n h h1 h2)
  | .mul a b, n, h, h1, h2 => by
    simp only [nodes, List.mem_append] at h
    simp only [sig, nodes, List.mem_append]
    rcases h with h | h
    · exact Or.inl (sig_mem d hR hL a n h h1 h2)
    · exact Or.inr (sig_mem d hR hL b n h h1 h2)
  | .neg a, n, h, h1, h2 => by
    simp only [nodes] at h
    simpa only [sig, nodes] using sig_mem d hR hL a n h h1 h2
  | .inv a, n, h, h1, h2 => by
    simp only [nodes] at h
    simpa only [sig, nodes] using sig_mem d hR hL a n h h1 h2
  | .root k a, n, h, h1, h2 => by
    by_cases hc : UE.root k a = d.C
    · exfalso
      have : n ∈ d.C.nodes := by rw [← hc]; exact h
      simp [Dat.C, nodes, hR] at this
      exact h1 this
    · simp only [nodes, List.mem_append, List.mem_singleton] at h
      simp only [sig, if_neg hc, nodes, List.mem_append, List.mem_singleton]
      rcases h with h | rfl
      · exact Or.inl (sig_mem d hR hL a n h h1 h2)
      · right; simp [sig, if_neg hc]
  | .exp a, n, h, h1, h2 => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    simp only [sig, nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (sig_mem d hR hL a n h h1 h2)
    · right; simp [sig]
  | .log a, n, h, h1, h2 => by
    by_cases hc : UE.log a = d.A
    · exfalso
      have : n ∈ d.A.nodes := by rw [← hc]; exact h
      rw [A_nodes d hR hL] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with h3 | h3
      · exact h1 h3
      · exact h2 h3
    · simp only [nodes, List.mem_append, List.mem_singleton] at h
      simp only [sig, if_neg hc, nodes, List.mem_append, List.mem_singleton]
      rcases h with h | rfl
      · exact Or.inl (sig_mem d hR hL a n h h1 h2)
      · right; simp [sig, if_neg hc]
  | .atan a, n, h, h1, h2 => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    simp only [sig, nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (sig_mem d hR hL a n h h1 h2)
    · right; simp [sig]

section Val

variable {E : Type*} [Field E] [CharZero E] (d : Dat) (x : E) (ρ : UE → E)

lemma val_tau (hp : (d.p : E) ≠ 0) (hLv : UE.val x ρ d.L = (d.q : E) + (d.p : E) * x)
    (hC2 : ρ d.C ^ 2 = UE.val x ρ d.L ^ 2 - 1) (hE : UE.val x ρ d.LC ≠ 0) :
    ∀ m : UE, UE.val (ρ d.A) (fun n ↦ UE.val x ρ (tau d n)) m = UE.val x ρ (tau d m) := by
  have hEv : UE.val x ρ d.LC = UE.val x ρ d.L + ρ d.C := by simp [Dat.LC, Dat.C, UE.val]
  have hEx : UE.val (ρ d.A) (fun n ↦ UE.val x ρ (tau d n)) Ex = UE.val x ρ d.L + ρ d.C := by
    show UE.val x ρ (tau d (.exp .x)) = _
    simp only [tau, if_pos rfl]
    exact hEv
  have hinv : (UE.val x ρ d.L + ρ d.C)⁻¹ = UE.val x ρ d.L - ρ d.C := by
    have h1 : (UE.val x ρ d.L + ρ d.C) * (UE.val x ρ d.L - ρ d.C) = 1 := by
      linear_combination -hC2
    exact inv_eq_of_mul_eq_one_right h1
  intro m
  induction m with
  | x => rfl
  | cst c => rfl
  | add a b iha ihb => simp only [UE.val, tau, iha, ihb]
  | mul a b iha ihb =>
    by_cases h1 : UE.mul a b = d.XcT
    · rw [h1]
      have ht : tau d d.XcT = .x := by simp only [Dat.XcT, tau]; simp
      rw [ht]
      simp only [Dat.XcT, UE.val, hEx, hinv]
      show _ = x
      rw [hLv]
      push_cast
      field_simp
      ring
    · by_cases h2 : UE.mul a b = SnT
      · rw [h2]
        have ht : tau d SnT = d.C := by
          have hne : SnT ≠ d.XcT := by simp [SnT, Dat.XcT]
          simp only [SnT, tau] at hne ⊢
          rw [if_neg hne]; simp
        rw [ht]
        simp only [SnT, UE.val, hEx, hinv]
        show _ = ρ d.C
        ring
      · simp only [UE.val, tau, if_neg h1, if_neg h2, iha, ihb]
  | neg a ih => simp only [UE.val, tau, ih]
  | inv a ih => simp only [UE.val, tau, ih]
  | root n a _ => rfl
  | exp a _ => rfl
  | log a _ => rfl
  | atan a _ => rfl

end Val

lemma tau_arg (d : Dat) {n a : UE} (hn : tau d (sig d n) = n) (hC : n ≠ d.C) (hA : n ≠ d.A) :
    (∃ k, n = .root k a) ∨ n = .exp a ∨ n = .log a ∨ n = .atan a → tau d (sig d a) = a := by
  rintro (⟨k, rfl⟩ | rfl | rfl | rfl)
  · simp only [sig, if_neg hC, tau] at hn
    exact (UE.root.inj hn).2
  · simp only [sig, tau] at hn
    split_ifs at hn with h
    · simp [Dat.LC] at hn
    · exact UE.exp.inj hn
  · simp only [sig, if_neg hA, tau] at hn
    exact UE.log.inj hn
  · simp only [sig, tau] at hn
    exact UE.atan.inj hn

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
theorem ch_core (d : Dat) (e : UE) (hok : ok d e = true) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ρ d.C / d.p ≠ 0 ∧ ∃ (_ : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE (ρ d.C / d.p))),
      (∀ z : E, (rescale dE (ρ d.C / d.p)).deriv z = 0 → z ∈ Set.range (algebraMap Kc E)) ∧
      (rescale dE (ρ d.C / d.p)).deriv (ρ d.A) = 1 ∧
      @Realizes E _ _ (rescale dE (ρ d.C / d.p)) (ρ d.A) (fun n ↦ UE.val x ρ (tau d n))
        (newE d e) ∧
      Gen Kc (ρ d.A) (fun n ↦ UE.val x ρ (tau d n)) (newE d e) ∧
      UE.val (ρ d.A) (fun n ↦ UE.val x ρ (tau d n)) (newE d e) =
        ρ d.C / d.p * UE.val x ρ e := by
  classical
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.isSome_iff_exists]
    at hok
  obtain ⟨⟨⟨⟨⟨⟨hlin, hp⟩, hpoly⟩, ⟨pR, hpR⟩⟩, hA⟩, hte⟩, htn⟩ := hok
  have hRn : d.R.nodes = [] := polyOf_nodes d.R pR hpR
  have hLn : d.L.nodes = [] := AT.linOf_nodes d.L d.q d.p hlin
  have hpE : (d.p : E) ≠ 0 := by exact_mod_cast hp
  have hLv : UE.val x ρ d.L = (d.q : E) + (d.p : E) * x := AT.linOf_val x ρ d.L d.q d.p hlin
  have hCmem : d.C ∈ e.nodes := by
    have : d.C ∈ d.A.nodes := by rw [A_nodes d hRn hLn]; simp
    exact nodes_sub e d.A hA _ this
  -- `C² = L² - 1`
  have hC2 : ρ d.C ^ 2 = UE.val x ρ d.L ^ 2 - 1 := by
    have h1 := hR.1 2 d.R hCmem
    obtain ⟨p2, hp2⟩ : ∃ p2, polyOf (.add (.mul d.L d.L) (.cst (-1))) = some p2 := by
      rw [hpR] at hpoly
      cases h : polyOf (.add (.mul d.L d.L) (.cst (-1))) with
      | none => rw [h] at hpoly; simp at hpoly
      | some p2 => exact ⟨p2, rfl⟩
    rw [hpR, hp2] at hpoly
    simp only [Option.map_some, Option.some.injEq] at hpoly
    have h2 : UE.val x ρ d.R = UE.val x ρ (.add (.mul d.L d.L) (.cst (-1))) := by
      rw [UE.polyOf_val x ρ _ _ hpR, UE.polyOf_val x ρ _ _ hp2, ← P_trim' x pR,
        ← P_trim' x p2, hpoly]
    show ρ (.root 2 d.R) ^ 2 = _
    rw [h1, h2]
    simp [UE.val]
    ring
  obtain ⟨hAd, hE0⟩ := hR.2.2.1 d.LC hA
  have hEv : UE.val x ρ d.LC = UE.val x ρ d.L + ρ d.C := by simp [Dat.LC, Dat.C, UE.val]
  have hq0 : ∀ r : ℚ, ((r : E))′ = 0 := fun r ↦ by
    rw [← map_ratCast (algebraMap Kc E) r, deriv_algebraMap, hC, map_zero]
  have hLd : (UE.val x ρ d.L)′ = d.p := by
    rw [hLv, map_add, Derivation.leibniz, hq0, hq0, hx]
    simp
  have hCne : ρ d.C ≠ 0 := by
    intro h0
    have h1 : UE.val x ρ d.L ^ 2 - 1 = 0 := by rw [← hC2, h0]; ring
    have h2 : (UE.val x ρ d.L ^ 2 - 1)′ = 0 := by rw [h1]; simp
    rw [map_sub, Derivation.leibniz_pow, hLd] at h2
    simp only [Derivation.map_one_eq_zero, sub_zero, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h2
    have hL0 : UE.val x ρ d.L = 0 := by
      have : (2 : E) * d.p * UE.val x ρ d.L = 0 := by linear_combination h2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (mul_ne_zero two_ne_zero hpE)
      · exact h
    rw [hL0] at h1
    norm_num at h1
  have hCd : (ρ d.C)′ = UE.val x ρ d.L * d.p / ρ d.C := by
    have h2 : (ρ d.C ^ 2)′ = (UE.val x ρ d.L ^ 2 - 1)′ := by rw [hC2]
    rw [map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow, hLd] at h2
    simp only [Derivation.map_one_eq_zero, sub_zero, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h2
    field_simp
    linear_combination h2 / 2
  obtain ⟨c, hc⟩ : ∃ c : E, c = ρ d.C / d.p := ⟨_, rfl⟩
  rw [← hc]
  have hc0 : c ≠ 0 := by rw [hc]; exact div_ne_zero hCne hpE
  have hd : ∀ z : E, (rescale dE c).deriv z = c * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c) (fun a ↦ by
      change c * dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′)
      rw [show dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hEd : c * (UE.val x ρ d.LC)′ = UE.val x ρ d.LC := by
    rw [hEv, map_add, hLd, hCd, hc]
    field_simp
    ring
  have ht1 : (rescale dE c).deriv (ρ d.A) = 1 := by
    rw [hd]
    show c * (ρ (.log d.LC))′ = 1
    rw [hAd, mul_div_assoc', hEd, div_self hE0]
  set ρ' : UE → E := fun n ↦ UE.val x ρ (tau d n) with hρ'
  have hB := val_tau d x ρ hpE hLv hC2 hE0
  have hnodes := nodes_sig d hRn hLn
  have hvn : ∀ n ∈ e.nodes, UE.val x ρ n = ρ n := fun n hn ↦ UE.val_node x ρ e n hn
  have hmem : ∀ n' ∈ (newE d e).nodes,
      n' = Ex ∨ ∃ n ∈ e.nodes, n ≠ d.C ∧ n ≠ d.A ∧ n' = sig d n := by
    intro n' hn'
    simp only [newE, nodes, SnT_nodes, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.nil_append, List.append_nil] at hn'
    rcases hn' with (h | h) | h
    · exact Or.inl h
    · exact Or.inl h
    · exact hnodes e n' h
  have hExmem : Ex ∈ (newE d e).nodes := by simp [newE, nodes, SnT_nodes]
  have hsv : ∀ n ∈ e.nodes, ρ' (sig d n) = ρ n := fun n hn ↦ by
    simp only [hρ']
    rw [htn n hn, hvn n hn]
  refine ⟨hc0, hDA, ?_, ht1, ?_, ?_, ?_⟩
  · intro z hz
    rw [hd] at hz
    exact hconst z ((mul_eq_zero.mp hz).resolve_left hc0)
  · refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun cq hn hcq P hP ↦ ?_⟩
    · rcases hmem _ hn with h | ⟨n, hn0, h1, h2, h3⟩
      · simp [Ex] at h
      · cases n with
        | root k' a' =>
          have hs : sig d (.root k' a') = .root k' (sig d a') := by simp [sig, if_neg h1]
          rw [hs] at h3
          obtain ⟨rfl, rfl⟩ := UE.root.inj h3
          have ha' := tau_arg d (htn _ hn0) h1 h2 (Or.inl ⟨_, rfl⟩)
          rw [← hs, hsv _ hn0, hB, ha']
          exact hR.1 _ a' hn0
        | exp a' => simp [sig] at h3
        | log a' => simp only [sig] at h3; split_ifs at h3 <;> simp at h3
        | atan a' => simp [sig] at h3
        | x => simp [sig, Dat.XcT] at h3
        | cst _ => simp [sig] at h3
        | add _ _ => simp [sig] at h3
        | mul _ _ => simp [sig] at h3
        | neg _ => simp [sig] at h3
        | inv _ => simp [sig] at h3
    · rcases hmem _ hn with h | ⟨n, hn0, h1, h2, h3⟩
      · obtain rfl : a = .x := by simpa [Ex] using h
        have hv : ρ' (.exp .x) = UE.val x ρ d.LC := by simp [hρ', tau]
        refine ⟨?_, by rw [hv]; exact hE0⟩
        show (rescale dE c).deriv (ρ' (.exp .x)) = (rescale dE c).deriv (ρ d.A) * ρ' (.exp .x)
        rw [ht1, one_mul, hv, hd, hEd]
      · cases n with
        | exp a' =>
          have hs : sig d (.exp a') = .exp (sig d a') := by simp [sig]
          rw [hs] at h3
          obtain rfl := UE.exp.inj h3
          have ha' := tau_arg d (htn _ hn0) h1 h2 (Or.inr (Or.inl rfl))
          obtain ⟨h4, h5⟩ := hR.2.1 a' hn0
          show (rescale dE c).deriv (ρ' (.exp (sig d a'))) =
              (rescale dE c).deriv (UE.val (ρ d.A) ρ' (sig d a')) * ρ' (.exp (sig d a')) ∧
            ρ' (.exp (sig d a')) ≠ 0
          rw [← hs, hsv _ hn0, hB, ha', hd, hd, h4]
          exact ⟨by ring, h5⟩
        | root k' a' => simp only [sig] at h3; split_ifs at h3 <;> simp [SnT] at h3
        | log a' => simp only [sig] at h3; split_ifs at h3 <;> simp at h3
        | atan a' => simp [sig] at h3
        | x => simp [sig, Dat.XcT] at h3
        | cst _ => simp [sig] at h3
        | add _ _ => simp [sig] at h3
        | mul _ _ => simp [sig] at h3
        | neg _ => simp [sig] at h3
        | inv _ => simp [sig] at h3
    · rcases hmem _ hn with h | ⟨n, hn0, h1, h2, h3⟩
      · simp [Ex] at h
      · cases n with
        | log a' =>
          have hs : sig d (.log a') = .log (sig d a') := by simp [sig, if_neg h2]
          rw [hs] at h3
          obtain rfl := UE.log.inj h3
          have ha' := tau_arg d (htn _ hn0) h1 h2 (Or.inr (Or.inr (Or.inl rfl)))
          obtain ⟨h4, h5⟩ := hR.2.2.1 a' hn0
          show (rescale dE c).deriv (ρ' (.log (sig d a'))) =
              (rescale dE c).deriv (UE.val (ρ d.A) ρ' (sig d a')) /
                UE.val (ρ d.A) ρ' (sig d a') ∧ UE.val (ρ d.A) ρ' (sig d a') ≠ 0
          rw [← hs, hsv _ hn0, hB, ha', hd, hd, h4]
          exact ⟨by ring, h5⟩
        | root k' a' => simp only [sig] at h3; split_ifs at h3 <;> simp [SnT] at h3
        | exp a' => simp [sig] at h3
        | atan a' => simp [sig] at h3
        | x => simp [sig, Dat.XcT] at h3
        | cst _ => simp [sig] at h3
        | add _ _ => simp [sig] at h3
        | mul _ _ => simp [sig] at h3
        | neg _ => simp [sig] at h3
        | inv _ => simp [sig] at h3
    · rcases hmem _ hn with h | ⟨n, hn0, h1, h2, h3⟩
      · simp [Ex] at h
      · cases n with
        | atan a' =>
          have hs : sig d (.atan a') = .atan (sig d a') := by simp [sig]
          rw [hs] at h3
          obtain rfl := UE.atan.inj h3
          have ha' := tau_arg d (htn _ hn0) h1 h2 (Or.inr (Or.inr (Or.inr rfl)))
          obtain ⟨h4, h5⟩ := hR.2.2.2.1 a' hn0
          show (rescale dE c).deriv (ρ' (.atan (sig d a'))) =
              (rescale dE c).deriv (UE.val (ρ d.A) ρ' (sig d a')) /
                (1 + UE.val (ρ d.A) ρ' (sig d a') ^ 2) ∧ 1 + UE.val (ρ d.A) ρ' (sig d a') ^ 2 ≠ 0
          rw [← hs, hsv _ hn0, hB, ha', hd, hd, h4]
          exact ⟨by ring, h5⟩
        | root k' a' => simp only [sig] at h3; split_ifs at h3 <;> simp [SnT] at h3
        | exp a' => simp [sig] at h3
        | log a' => simp only [sig] at h3; split_ifs at h3 <;> simp at h3
        | x => simp [sig, Dat.XcT] at h3
        | cst _ => simp [sig] at h3
        | add _ _ => simp [sig] at h3
        | mul _ _ => simp [sig] at h3
        | neg _ => simp [sig] at h3
        | inv _ => simp [sig] at h3
    · rcases hmem _ hn with h | ⟨n, hn0, h1, h2, h3⟩
      · simp [Ex] at h
      · cases n with
        | log a' =>
          have hs : sig d (.log a') = .log (sig d a') := by simp [sig, if_neg h2]
          rw [hs] at h3
          have h4 := UE.log.inj h3
          have ha' : a' = .cst cq := by
            cases a' with
            | cst c' => simp [sig] at h4; rw [h4]
            | x => simp [sig, Dat.XcT] at h4
            | add _ _ => simp [sig] at h4
            | mul _ _ => simp [sig] at h4
            | neg _ => simp [sig] at h4
            | inv _ => simp [sig] at h4
            | root _ _ => simp only [sig] at h4; split_ifs at h4 <;> simp [SnT] at h4
            | exp _ => simp [sig] at h4
            | log _ => simp only [sig] at h4; split_ifs at h4 <;> simp at h4
            | atan _ => simp [sig] at h4
          subst ha'
          have h5 : ρ' (.log (.cst cq)) = ρ (.log (.cst cq)) := by
            have := hsv _ hn0
            simpa [sig, if_neg h2] using this
          show P.eval₂ (algebraMap ℚ E) (ρ' (.log (.cst cq))) ≠ 0
          rw [h5]
          exact hR.2.2.2.2 cq hn0 hcq P hP
        | root k' a' => simp only [sig] at h3; split_ifs at h3 <;> simp [SnT] at h3
        | exp a' => simp [sig] at h3
        | atan a' => simp [sig] at h3
        | x => simp [sig, Dat.XcT] at h3
        | cst _ => simp [sig] at h3
        | add _ _ => simp [sig] at h3
        | mul _ _ => simp [sig] at h3
        | neg _ => simp [sig] at h3
        | inv _ => simp [sig] at h3
  · intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    set M := adjoin Kc (insert (ρ d.A) (ρ' '' {s | s ∈ (newE d e).nodes}))
    have htM : ρ d.A ∈ M := subset_adjoin Kc _ (Set.mem_insert _ _)
    have hExM : ∀ n ∈ Ex.nodes, ρ' n ∈ M := fun n hn ↦ by
      rw [Ex_nodes, List.mem_singleton] at hn
      rw [hn]
      exact subset_adjoin Kc _ (Set.mem_insert_of_mem _ ⟨Ex, hExmem, rfl⟩)
    have hXM : ∀ m : UE, m.nodes ⊆ [Ex, Ex] → UE.val (ρ d.A) ρ' m ∈ M := fun m hm ↦
      val_mem_of_nodes (ρ d.A) ρ' M htM m fun n hn ↦ by
        have := hm hn
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at this
        rw [this]
        exact hExM Ex (by simp [Ex_nodes])
    rintro w (rfl | ⟨n, hn, rfl⟩)
    · have hxv : UE.val (ρ d.A) ρ' d.XcT = w := by
        rw [hB]
        simp [Dat.XcT, tau, UE.val]
      rw [← hxv]
      exact hXM _ (by rw [XcT_nodes])
    · by_cases h1 : n = d.C
      · subst h1
        have hcv : UE.val (ρ d.A) ρ' SnT = ρ d.C := by
          rw [hB]
          have hne : SnT ≠ d.XcT := by simp [SnT, Dat.XcT]
          simp only [SnT, tau] at hne ⊢
          rw [if_neg hne]; simp [Dat.C, UE.val]
        rw [← hcv]
        exact hXM _ (by rw [SnT_nodes])
      · by_cases h2 : n = d.A
        · rw [h2]; exact htM
        · rw [← hsv n hn]
          exact subset_adjoin Kc _ (Set.mem_insert_of_mem _
            ⟨sig d n, by
              simp only [newE, nodes, List.mem_append, Set.mem_setOf_eq]
              exact Or.inr (sig_mem d hRn hLn e n hn h1 h2), rfl⟩)
  · show UE.val (ρ d.A) ρ' (newE d e) = c * UE.val x ρ e
    have hcv : UE.val (ρ d.A) ρ' SnT = ρ d.C := by
      rw [hB]
      have hne : SnT ≠ d.XcT := by simp [SnT, Dat.XcT]
      simp only [SnT, tau] at hne ⊢
      rw [if_neg hne]; simp [Dat.C, UE.val]
    simp only [newE, UE.val]
    rw [hcv, hB, hte, hc]
    push_cast
    ring

/-- **`chD` is `UOK` for every `UOK` decider `D`.** -/
theorem chD_ok (D : UE → Option Bool) (hD : UOK D) : UOK (chD D) := by
  intro e ans h K F _ _ _ _ dF _ _ _ hC hconst x ρ hx hR hG
  unfold chD at h
  obtain ⟨d, -, hd⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hd with hok
  obtain ⟨hc0, hDA, hconst', ht, hR', hG', hval⟩ :=
    ch_core (Kc := K) (dE := dF) d e hok hC hconst x ρ hx hR hG
  have key := @hD (newE d e) ans hd K F _ _ _ _ (rescale dF (ρ d.C / d.p)) hDA _ _ hC hconst'
    (ρ d.A) _ ht hR' hG'
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dF _ _ hc0

/-- **`L = cosh t`, then `SH.shDec`.** -/
def chDecide (search : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) :
    Option Bool :=
  chD (SH.shDec search) e

lemma chDecide_ok (search : UE → (α : Type) → (UCert → Option α) → Option α) :
    UOK (chDecide search) :=
  chD_ok _ (SH.shDec_ok search)

theorem chDecide_spec (search : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : chDecide search e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  chDecide_ok search e ans h Kc E hC hconst x ρ hx hR hG

end CH

end Uni
