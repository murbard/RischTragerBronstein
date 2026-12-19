import RischTragerBronstein.Mixed.UnifiedTrigEPLog
import RischTragerBronstein.Mixed.ExpLaurentRDE
import RischTragerBronstein.Mixed.UnifiedResTrig
import RischTragerBronstein.Mixed.UnifiedPadK
import RischTragerBronstein.Computable.ModelIn

/-!
# Residue criterion at a constant point of `exp(Laurent(T))` over `ℚ(i)(x, log u, T)` (a173)

For `f036 = log(x) tanh(sin x)` (and `log(x) tan(sin x)`, `log(x² + 1) coth(cos 2x)`,
`atan(x) sech(sin x)`, `x tanh(sin x)`, `log(x) sech²(sin x)`), the reading `PE.trigNestUE`
writes `T = exp(a₁)` (`a₁′ = c₁ ∈ ℚ(i) \ {0}`) and `θ = exp(a₂)` where `a₂ ∈ ℚ(i)(T)` has a
Laurent derivative `a₂′ = G(T) / Tᵏ` (`k ≥ 1`, `T ∤ G`, `deg G > k`), while the integrand splits
as `g(x, v, T) · r(i, θ)` (`v` optional non-exact `log u` or `atan u`, `u ∈ ℚ(x)`).

At any constant pole `θ = α ∈ ℚ(i) \ {0}` of order `≤ 2`,
`r(i, θ) = a₂/(θ − α)² + a₁/(θ − α) + P(θ)/Q(θ)` with `Q(α) ≠ 0`:

* `Differential.hermite_exp_point_gen`: Hermite reduction at `θ = α` for `θ′ = η θ` with
  *arbitrary* non-zero `η` (`η′` need not vanish):
  `g (a₂/(θ − α)² + a₁/(θ − α)) = (-(a₂/α) ((g/η)/(θ − α)))′ + (a₁ g + (a₂/α)((g/η)′ − g))/(θ − α)`;
* `Differential.no_liouville_exp_point`: combining `hermite_exp_point_gen` with
  `Differential.residue_exp_point` (`Mixed/ResAlg.lean`), a Liouville form in `F(θ)` forces
  `w / (η α)` to be a constant, where `w = a₁ g + (a₂/α)((g/η)′ − g)`;
* **`Uni.lauLogDecide`** (`lauLogDecide_ok : UOK lauLogDecide`): checks `(w / (η α))′ ≠ 0` on
  tower codes in `ℚ(i)(x)(T)` or `ℚ(i)(x)(v)(T)`, certifying `¬HasElementaryIntegral` in any
  differential field realizing the nodes.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

/-- **Hermite reduction at a constant point** `θ = α` of an exponential monomial `θ′ = η θ` with
arbitrary non-zero `η` (`η` need not be constant). -/
theorem hermite_exp_point_gen {L : Type*} [Field L] [Differential L]
    (g θ η α a₁ a₂ : L) (hα : α′ = 0) (ha₂ : a₂′ = 0) (hθ : θ′ = η * θ)
    (hη : η ≠ 0) (hα0 : α ≠ 0) (hθα : θ - α ≠ 0) :
    g * (a₂ / (θ - α) ^ 2 + a₁ / (θ - α)) =
      (-(a₂ / α) * ((g / η) / (θ - α)))′ +
        (a₁ * g + (a₂ / α) * ((g / η)′ - g)) / (θ - α) := by
  have hk : (-(a₂ / α))′ = 0 := by
    rw [map_neg, Derivation.leibniz_div, ha₂, hα]
    simp
  have hd : (θ - α)′ = η * θ := by rw [map_sub, hθ, hα, sub_zero]
  set u := g / η
  have hu : u * η = g := div_mul_cancel₀ g hη
  rw [Derivation.leibniz, hk, Derivation.leibniz_div, hd]
  simp only [smul_eq_mul, mul_zero, add_zero]
  field_simp
  linear_combination -a₂ * θ * hu

set_option maxHeartbeats 1600000 in
-- transport of Hermite-reduced integrand into F(θ) for residue_exp_point
/-- **No Liouville form in `F(θ)` when the constant-point residue is non-constant**, for any
exponential monomial `θ′ = η θ` (`Transcendental F θ`, `η ∈ F \ {0}`). -/
theorem no_liouville_exp_point {F L : Type*} [Field F] [CharZero F] [Differential F]
    [Field L] [CharZero L] [Algebra F L] [Differential L] [DifferentialAlgebra F L]
    (hFc : ∀ z : L, z′ = 0 → ∃ c : F, algebraMap F L c = z)
    (θ : L) (htr : Transcendental F θ) (η : F) (hη0 : η ≠ 0)
    (hθ : θ′ = algebraMap F L η * θ)
    (α a₁ a₂ : F) (hα : α′ = 0) (_ha₁ : a₁′ = 0) (ha₂ : a₂′ = 0) (hα0 : α ≠ 0)
    (g : F) (P Q : F[X]) (hQα : Q.eval α ≠ 0)
    (hw : ((a₁ * g + (a₂ / α) * ((g / η)′ - g)) / (η * α))′ ≠ 0)
    {ι : Type*} (s : Finset ι) (c : ι → L) (u : ι → L) (v : L)
    (hd : ∀ i ∈ s, (c i)′ = 0 ∧ u i ∈ F⟮θ⟯ ∧ u i ≠ 0) (hv : v ∈ F⟮θ⟯) :
    algebraMap F L g *
        (algebraMap F L a₂ / (θ - algebraMap F L α) ^ 2 +
          algebraMap F L a₁ / (θ - algebraMap F L α) +
          aeval θ P / aeval θ Q) ≠
      ∑ i ∈ s, c i * logDeriv (u i) + v′ := by
  classical
  intro heq
  set φ := algebraMap F L
  have hinj : Function.Injective (aeval θ : F[X] →ₐ[F] L) :=
    transcendental_iff_injective.mp htr
  have hθα : θ - φ α ≠ 0 := by
    intro h0
    have h1 : aeval θ (X - C α : F[X]) = 0 := by rw [map_sub, aeval_X, aeval_C]; exact h0
    exact X_sub_C_ne_zero α (hinj (by rw [h1, map_zero]))
  have hQ0 : Q ≠ 0 := fun h0 ↦ hQα (by rw [h0, eval_zero])
  have hQθ : aeval θ Q ≠ 0 := fun h0 ↦ hQ0 (hinj (by rw [h0, map_zero]))
  have hφd : ∀ y : F, (φ y)′ = φ y′ := fun y ↦ deriv_algebraMap y
  have hηL : φ η ≠ 0 := (map_ne_zero φ).mpr hη0
  have hαL : φ α ≠ 0 := (map_ne_zero φ).mpr hα0
  have hαL' : (φ α)′ = 0 := by rw [hφd, hα, map_zero]
  have ha₂L' : (φ a₂)′ = 0 := by rw [hφd, ha₂, map_zero]
  set v₀ : L := -(φ a₂ / φ α) * ((φ g / φ η) / (θ - φ α))
  have hv₀m : v₀ ∈ F⟮θ⟯ := by
    refine mul_mem (neg_mem (div_mem (F⟮θ⟯.algebraMap_mem a₂) (F⟮θ⟯.algebraMap_mem α)))
      (div_mem (div_mem (F⟮θ⟯.algebraMap_mem g) (F⟮θ⟯.algebraMap_mem η))
        (sub_mem (mem_adjoin_simple_self F θ) (F⟮θ⟯.algebraMap_mem α)))
  set wF : F := a₁ * g + (a₂ / α) * ((g / η)′ - g)
  have hwL : φ wF = φ a₁ * φ g + (φ a₂ / φ α) * ((φ g / φ η)′ - φ g) := by
    rw [← map_div₀ φ g η, hφd (g / η)]
    simp only [wF, map_add, map_mul, map_div₀, map_sub]
  have hher := hermite_exp_point_gen (φ g) θ (φ η) (φ α) (φ a₁) (φ a₂)
    hαL' ha₂L' hθ hηL hαL hθα
  set b : F[X] := C wF * Q + C g * P * (X - C α)
  have hbdiv : aeval θ b / aeval θ ((X - C α) * Q) =
      φ wF / (θ - φ α) + φ g * (aeval θ P / aeval θ Q) := by
    simp only [b, map_add, map_mul, map_sub, aeval_C, aeval_X]
    change (φ wF * aeval θ Q + φ g * aeval θ P * (θ - φ α)) / ((θ - φ α) * aeval θ Q) = _
    field_simp
  let cF : ι → F := fun i ↦ if hi : i ∈ s then (hFc (c i) (hd i hi).1).choose else 0
  have hcF : ∀ i ∈ s, φ (cF i) = c i := fun i hi ↦ by
    simp only [cF, dif_pos hi]
    exact (hFc (c i) (hd i hi).1).choose_spec
  have hcF' : ∀ i ∈ s, (cF i)′ = 0 := fun i hi ↦ by
    apply φ.injective
    rw [← hφd, hcF i hi, (hd i hi).1, map_zero]
  have key : aeval θ b / aeval θ ((X - C α) * Q) =
      ∑ i ∈ s, φ (cF i) * logDeriv (u i) + (v - v₀)′ := by
    rw [hbdiv, map_sub]
    have hsum : ∑ i ∈ s, φ (cF i) * logDeriv (u i) = ∑ i ∈ s, c i * logDeriv (u i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hcF i hi]
    rw [hsum]
    have heq' : φ g * (φ a₂ / (θ - φ α) ^ 2 + φ a₁ / (θ - φ α)) +
        φ g * (aeval θ P / aeval θ Q) = ∑ i ∈ s, c i * logDeriv (u i) + v′ := by
      linear_combination heq
    rw [hher, ← hwL] at heq'
    change φ wF / (θ - φ α) + φ g * (aeval θ P / aeval θ Q) = _ + (v′ - v₀′)
    linear_combination heq'
  obtain ⟨N, hN, hres⟩ := residue_exp_point (F := F) θ htr η hθ s cF u
    (fun i hi ↦ ⟨(hd i hi).2.1, (hd i hi).2.2⟩) hcF' (v - v₀) (sub_mem hv hv₀m)
    α hα (mul_ne_zero hη0 hα0) b Q hQα key
  have hbe : b.eval α = wF * Q.eval α := by
    simp [b]
  rw [hbe] at hres
  have hwN : wF = N * (η * α) :=
    mul_right_cancel₀ hQα (by linear_combination hres)
  have hw0 : (wF / (η * α))′ = 0 := by
    rw [hwN, mul_div_cancel_right₀ _ (mul_ne_zero hη0 hα0), hN]
  exact hw hw0

end Differential

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE Tower

/-! ### Laurent derivative `a₂′ = G(T) / Tᵏ` over `ℚ(i)` -/

/-- Factor `X^v` out of a `CPoly R`: `(v, r)` when `p = X^v * r` and `r(0) ≠ 0` (or `r = []`). -/
def cpolySplitX {R : Type*} [Zero R] [DecidableEq R] : CPoly R → ℕ × CPoly R
  | [] => (0, [])
  | a :: p =>
    if a = 0 then
      let s := cpolySplitX p
      if s.2.isEmpty then (0, []) else (s.1 + 1, s.2)
    else (0, a :: p)

/-- Untrusted proposal `(G, k)` for `(A(T)/B(T))′ = G(T)/T^k` when `T′ = c₁ T`. -/
def lauArgProp {R : Type*} [Field R] [DecidableEq R] (c₁ : R) (An Ad : CPoly R) :
    Option (CPoly R × ℕ) :=
  let num := CPoly.mul [0, c₁]
    (CPoly.sub (CPoly.mul (CPoly.deriv An) Ad) (CPoly.mul An (CPoly.deriv Ad)))
  let den := CPoly.mul Ad Ad
  let sn := cpolySplitX (CPoly.trim num)
  let sd := cpolySplitX (CPoly.trim den)
  match CPoly.trim sd.2 with
  | [d₀] =>
    if d₀ ≠ 0 && sn.1 < sd.1 then
      some (CPoly.trim (sn.2.map (· / d₀)), sd.1 - sn.1)
    else none
  | _ => none

/-- Trusted certificate that `c₁ ≠ 0`, `Ad ≠ 0`, `k ≥ 1`, `X ∤ G`, `deg G > k`, and
`X^k * (c₁ X (An′ Ad − An Ad′)) = G * Ad²`. -/
def lauArgChk {R : Type*} [Field R] [DecidableEq R] (c₁ : R) (An Ad G : CPoly R) (k : ℕ) :
    Bool :=
  decide (c₁ ≠ 0) && !CPoly.isZero Ad && decide (1 ≤ k) &&
    decide (G.headD 0 ≠ 0) && decide (k + 2 ≤ (CPoly.trim G).length) &&
    CPoly.beq
      (CPoly.mul (CPoly.monomial k 1)
        (CPoly.mul [0, c₁]
          (CPoly.sub (CPoly.mul (CPoly.deriv An) Ad) (CPoly.mul An (CPoly.deriv Ad)))))
      (CPoly.mul G (CPoly.mul Ad Ad))

lemma deriv_eval₂_exp {R E : Type*} [Field R] [Field E] [Differential E]
    (ι : R →+* E) (hι : ∀ r, (ι r)′ = 0) (T : E) (c₁ : R) (hT : T′ = ι c₁ * T) :
    ∀ P : R[X], (eval₂ ι T P)′ = eval₂ ι T (C c₁ * X * derivative P) := fun P ↦ by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [eval₂_add, map_add, hP, hQ, derivative_add, mul_add, eval₂_add]
  | monomial n a =>
    rw [eval₂_monomial, Derivation.leibniz, hι a, smul_zero, add_zero, smul_eq_mul,
      derivative_monomial]
    rcases n with _ | n
    · simp
    · rw [Derivation.leibniz_pow, hT]
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel,
        eval₂_mul, eval₂_C, eval₂_X, eval₂_monomial, map_mul, map_natCast]
      ring

lemma lauArgChk_sound {R E : Type*} [Field R] [DecidableEq R] [Field E] [Differential E]
    (ι : R →+* E) (hι : ∀ r, (ι r)′ = 0) (T : E) (hT0 : T ≠ 0) (c₁ : R)
    (hT : T′ = ι c₁ * T) (hinj : ∀ P : R[X], eval₂ ι T P = 0 → P = 0)
    (An Ad G : CPoly R) (k : ℕ) (h : lauArgChk c₁ An Ad G k = true) :
    c₁ ≠ 0 ∧ 1 ≤ k ∧ ¬X ∣ toPoly G ∧ k < (toPoly G).natDegree ∧
      (eval₂ ι T (toPoly An) / eval₂ ι T (toPoly Ad))′ =
        eval₂ ι T (toPoly G) / T ^ k := by
  simp only [lauArgChk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hc₁, hAd⟩, hk⟩, hG0⟩, hGdeg⟩, hbeq⟩ := h
  have hGX : ¬X ∣ toPoly G := by
    intro hd
    have hc0 := X_dvd_iff.mp hd
    cases G with
    | nil => simp at hG0
    | cons a gs =>
      simp only [CPoly.toPoly, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero] at hc0
      exact hG0 hc0
  have hGd : k < (toPoly G).natDegree := by
    have htr : trim G ≠ [] := fun h0 ↦ by rw [h0] at hGdeg; simp at hGdeg
    have hL := length_trim htr
    omega
  refine ⟨hc₁, hk, hGX, hGd, ?_⟩
  have hAdP : toPoly Ad ≠ 0 := fun h0 ↦ by
    rw [(CPoly.isZero_iff _).mpr h0] at hAd; cases hAd
  have hAdT : eval₂ ι T (toPoly Ad) ≠ 0 := fun h0 ↦ hAdP (hinj _ h0)
  have hTk : T ^ k ≠ 0 := pow_ne_zero k hT0
  have hid := congrArg (eval₂ ι T) ((CPoly.beq_iff _ _).mp hbeq)
  have hmon : eval₂ ι T (toPoly (CPoly.monomial k (1 : R))) = T ^ k := by
    rw [CPoly.toPoly_monomial, eval₂_mul, eval₂_C, map_one, one_mul, eval₂_pow, eval₂_X]
  have hlin : toPoly ([0, c₁] : CPoly R) = C c₁ * X := by
    simp [CPoly.toPoly]
  simp only [toPoly_mul, toPoly_sub, toPoly_deriv, eval₂_mul, eval₂_sub] at hid
  rw [hmon, hlin] at hid
  rw [Derivation.leibniz_div, deriv_eval₂_exp ι hι T c₁ hT, deriv_eval₂_exp ι hι T c₁ hT]
  simp only [smul_eq_mul]
  have hid' : T ^ k * (eval₂ ι T (C c₁ * X * derivative (toPoly An)) * eval₂ ι T (toPoly Ad) -
      eval₂ ι T (toPoly An) * eval₂ ι T (C c₁ * X * derivative (toPoly Ad))) =
      eval₂ ι T (toPoly G) * eval₂ ι T (toPoly Ad) ^ 2 := by
    simp only [eval₂_mul] at hid ⊢
    linear_combination hid
  field_simp
  linear_combination hid'

/-! ### Generic compilation of `g(x, v, T)` and residue check over any `CField` -/

section Generic

variable {R Code : Type*} [Field R]

/-- Compile an expression in `{x, κ, nodeT, pN?}` into `Code`. -/
def lauComp (O : COps Code) (cC : R → Code) (rκ : UE) (κVal : R)
    (xC : Code) (rT : UE) (tC : Code) (vC? : Option (UE × Code)) : UE → Option Code
  | .x => some xC
  | .cst q => some (cC (q : R))
  | .add a b => (lauComp O cC rκ κVal xC rT tC vC? a).bind fun u ↦
      (lauComp O cC rκ κVal xC rT tC vC? b).bind fun v ↦ some (O.add u v)
  | .mul a b => (lauComp O cC rκ κVal xC rT tC vC? a).bind fun u ↦
      (lauComp O cC rκ κVal xC rT tC vC? b).bind fun v ↦ some (O.mul u v)
  | .neg a => (lauComp O cC rκ κVal xC rT tC vC? a).map O.neg
  | .inv a => (lauComp O cC rκ κVal xC rT tC vC? a).map O.inv
  | .root n a => if UE.root n a = rκ then some (cC κVal) else none
  | .exp a => if UE.exp a = rT then some tC else none
  | .log a =>
    match vC? with
    | some (pN, vC) => if UE.log a = pN then some vC else none
    | none => none
  | .atan a =>
    match vC? with
    | some (pN, vC) => if UE.atan a = pN then some vC else none
    | none => none

lemma lauComp_sem {F L : Type*} [Field F] [Differential F] [Field L] [CharZero L]
    {O : COps Code} (M : CField Code F O) (φ : F →+* L) (ι : R →+* L)
    (cC : R → Code) (hcC : ∀ r, φ (M.sem (cC r)) = ι r)
    (x : L) (ρ : UE → L) (rκ : UE) (κVal : R) (hκ : ι κVal = ρ rκ)
    (xC : Code) (hxC : φ (M.sem xC) = x)
    (rT : UE) (tC : Code) (htC : φ (M.sem tC) = ρ rT)
    (vC? : Option (UE × Code))
    (hvC : ∀ pN vC, vC? = some (pN, vC) → φ (M.sem vC) = ρ pN) :
    ∀ (g : UE) (q : Code), lauComp O cC rκ κVal xC rT tC vC? g = some q →
      φ (M.sem q) = UE.val x ρ g
  | .x, _, h => by obtain rfl := Option.some.inj h; exact hxC
  | .cst c, _, h => by
    obtain rfl := Option.some.inj h
    rw [hcC, map_ratCast, UE.val]
  | .add a b, _, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [M.sem_add, map_add, UE.val,
      lauComp_sem M φ ι cC hcC x ρ rκ κVal hκ xC hxC rT tC htC vC? hvC a u hu,
      lauComp_sem M φ ι cC hcC x ρ rκ κVal hκ xC hxC rT tC htC vC? hvC b v hv]
  | .mul a b, _, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [M.sem_mul, map_mul, UE.val,
      lauComp_sem M φ ι cC hcC x ρ rκ κVal hκ xC hxC rT tC htC vC? hvC a u hu,
      lauComp_sem M φ ι cC hcC x ρ rκ κVal hκ xC hxC rT tC htC vC? hvC b v hv]
  | .neg a, _, h => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [M.sem_neg, map_neg, UE.val,
      lauComp_sem M φ ι cC hcC x ρ rκ κVal hκ xC hxC rT tC htC vC? hvC a u hu]
  | .inv a, _, h => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [M.sem_inv, map_inv₀, UE.val,
      lauComp_sem M φ ι cC hcC x ρ rκ κVal hκ xC hxC rT tC htC vC? hvC a u hu]
  | .root n a, _, h => by
    unfold lauComp at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    rw [hcC, hκ, ← hr, UE.val]
  | .exp a, _, h => by
    unfold lauComp at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    rw [htC, ← hr, UE.val]
  | .log a, _, h => by
    unfold lauComp at h
    cases hv : vC? with
    | none => rw [hv] at h; cases h
    | some pv =>
      obtain ⟨pN, vC⟩ := pv
      rw [hv] at h
      dsimp only at h
      split_ifs at h with hr
      obtain rfl := Option.some.inj h
      rw [hvC pN vC hv, ← hr, UE.val]
  | .atan a, _, h => by
    unfold lauComp at h
    cases hv : vC? with
    | none => rw [hv] at h; cases h
    | some pv =>
      obtain ⟨pN, vC⟩ := pv
      rw [hv] at h
      dsimp only at h
      split_ifs at h with hr
      obtain rfl := Option.some.inj h
      rw [hvC pN vC hv, ← hr, UE.val]

/-- Code of `eval₂ cC tC (toPoly p)`. -/
def polyTCode (O : COps Code) (cC : R → Code) (tC : Code) : CPoly R → Code
  | [] => O.zero
  | a :: p => O.add (cC a) (O.mul tC (polyTCode O cC tC p))

lemma polyTCode_sem {F : Type*} [Field F] [Differential F] {O : COps Code} (M : CField Code F O)
    (ιF : R →+* F) (cC : R → Code) (hcC : ∀ r, M.sem (cC r) = ιF r)
    (tC : Code) : ∀ p : CPoly R,
      M.sem (polyTCode O cC tC p) = eval₂ ιF (M.sem tC) (toPoly p)
  | [] => by simp [polyTCode, M.sem_zero, CPoly.toPoly]
  | a :: p => by
    simp only [polyTCode, M.sem_add, M.sem_mul, hcC, CPoly.toPoly, eval₂_add, eval₂_C,
      eval₂_mul, eval₂_X, polyTCode_sem M ιF cC hcC tC p]

/-- Code of `tC ^ k`. -/
def powCode (O : COps Code) (tC : Code) : ℕ → Code
  | 0 => O.one
  | k + 1 => O.mul tC (powCode O tC k)

lemma powCode_sem {F : Type*} [Field F] [Differential F] {O : COps Code} (M : CField Code F O)
    (tC : Code) : ∀ k : ℕ, M.sem (powCode O tC k) = M.sem tC ^ k
  | 0 => by simp [powCode, M.sem_one]
  | k + 1 => by simp [powCode, M.sem_mul, powCode_sem M tC k, pow_succ']

/-- Non-constant residue code check `(w / (η α))′ ≠ 0` in `O`. -/
def lauResCodeChk (O : COps Code) (cC : R → Code) (gC ηC : Code) (α a₁ a₂ : R) : Bool :=
  let hq := O.mul gC (O.inv ηC)
  let wq := O.add (O.mul (cC a₁) gC)
    (O.mul (cC (a₂ / α)) (O.add (O.deriv hq) (O.neg gC)))
  let rq := O.deriv (O.mul wq (O.inv (O.mul ηC (cC α))))
  !O.isZero rq

lemma lauResCodeChk_sound {F : Type*} [Field F] [Differential F] {O : COps Code}
    (M : CField Code F O) (ιF : R →+* F) (cC : R → Code) (hcC : ∀ r, M.sem (cC r) = ιF r)
    (gC ηC : Code) (α a₁ a₂ : R) (h : lauResCodeChk O cC gC ηC α a₁ a₂ = true) :
    ((ιF a₁ * M.sem gC + (ιF a₂ / ιF α) * ((M.sem gC / M.sem ηC)′ - M.sem gC)) /
      (M.sem ηC * ιF α))′ ≠ 0 := by
  unfold lauResCodeChk at h
  rw [Bool.not_eq_true'] at h
  intro h0
  apply Bool.noConfusion (Eq.trans h.symm ((M.isZero_iff _).mpr ?_))
  simp only [M.sem_deriv, M.sem_mul, M.sem_inv, M.sem_add, M.sem_neg, hcC, map_div₀]
  simpa [div_eq_mul_inv, sub_eq_add_neg] using h0

end Generic

/-! ### Splitting `e = g · r` and testing candidate poles in `ℚ(i)` -/

section Split

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

def lauLeaf {Code : Type*} (O : COps Code) (cC : NFC.NF f → Code) (xC : Code)
    (rT : UE) (tC : Code) (vC? : Option (UE × Code)) (rθ : UE) (e : UE) :
    Option (UE × UE) :=
  if (UE.resToFr f UT.kap rθ e).isSome then some (.cst 1, e)
  else if (lauComp O cC UT.kap (NFC.mk f [0, 1]) xC rT tC vC? e).isSome then
    some (e, .cst 1)
  else none

def lauSplit {Code : Type*} (O : COps Code) (cC : NFC.NF f → Code) (xC : Code)
    (rT : UE) (tC : Code) (vC? : Option (UE × Code)) (rθ : UE) : UE → Option (UE × UE)
  | .mul a b => (lauLeaf f O cC xC rT tC vC? rθ (.mul a b)).orElse fun _ ↦
      (lauSplit O cC xC rT tC vC? rθ a).bind fun u ↦
        (lauSplit O cC xC rT tC vC? rθ b).bind fun v ↦
          some (.mul u.1 v.1, .mul u.2 v.2)
  | .inv a => (lauLeaf f O cC xC rT tC vC? rθ (.inv a)).orElse fun _ ↦
      (lauSplit O cC xC rT tC vC? rθ a).map fun u ↦ (.inv u.1, .inv u.2)
  | .neg a => (lauLeaf f O cC xC rT tC vC? rθ (.neg a)).orElse fun _ ↦
      (lauSplit O cC xC rT tC vC? rθ a).map fun u ↦ (.neg u.1, u.2)
  | e => lauLeaf f O cC xC rT tC vC? rθ e

lemma lauLeaf_val {E Code : Type*} [Field E] (x : E) (ρ : UE → E) (O : COps Code)
    (cC : NFC.NF f → Code) (xC : Code) (rT : UE) (tC : Code) (vC? : Option (UE × Code))
    (rθ e : UE) (w : UE × UE) (h : lauLeaf f O cC xC rT tC vC? rθ e = some w) :
    UE.val x ρ e = UE.val x ρ w.1 * UE.val x ρ w.2 := by
  unfold lauLeaf at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h; simp [UE.val]
  · obtain rfl := Option.some.inj h; simp [UE.val]

lemma lauSplit_val {E Code : Type*} [Field E] (x : E) (ρ : UE → E) (O : COps Code)
    (cC : NFC.NF f → Code) (xC : Code) (rT : UE) (tC : Code) (vC? : Option (UE × Code))
    (rθ : UE) :
    ∀ (e : UE) (w : UE × UE), lauSplit f O cC xC rT tC vC? rθ e = some w →
      UE.val x ρ e = UE.val x ρ w.1 * UE.val x ρ w.2
  | .mul a b, w, h => by
    unfold lauSplit at h
    rcases res_orElse_some _ _ _ h with h1 | h2
    · exact lauLeaf_val f x ρ O cC xC rT tC vC? rθ _ w h1
    · obtain ⟨u, hu, h2⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨v, hv, h2⟩ := Option.bind_eq_some_iff.mp h2
      obtain rfl := Option.some.inj h2
      simp only [UE.val, lauSplit_val x ρ O cC xC rT tC vC? rθ a u hu,
        lauSplit_val x ρ O cC xC rT tC vC? rθ b v hv]
      ring
  | .inv a, w, h => by
    unfold lauSplit at h
    rcases res_orElse_some _ _ _ h with h1 | h2
    · exact lauLeaf_val f x ρ O cC xC rT tC vC? rθ _ w h1
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h2
      simp only [UE.val, lauSplit_val x ρ O cC xC rT tC vC? rθ a u hu, mul_inv]
  | .neg a, w, h => by
    unfold lauSplit at h
    rcases res_orElse_some _ _ _ h with h1 | h2
    · exact lauLeaf_val f x ρ O cC xC rT tC vC? rθ _ w h1
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h2
      simp only [UE.val, lauSplit_val x ρ O cC xC rT tC vC? rθ a u hu, neg_mul]
  | .x, w, h => lauLeaf_val f x ρ O cC xC rT tC vC? rθ _ w h
  | .cst _, w, h => lauLeaf_val f x ρ O cC xC rT tC vC? rθ _ w h
  | .add _ _, w, h => lauLeaf_val f x ρ O cC xC rT tC vC? rθ _ w h
  | .root _ _, w, h => lauLeaf_val f x ρ O cC xC rT tC vC? rθ _ w h
  | .exp _, w, h => lauLeaf_val f x ρ O cC xC rT tC vC? rθ _ w h
  | .log _, w, h => lauLeaf_val f x ρ O cC xC rT tC vC? rθ _ w h
  | .atan _, w, h => lauLeaf_val f x ρ O cC xC rT tC vC? rθ _ w h

/-- Candidate constant poles `α ∈ ℚ(i) \ {0}` (including `{±1, ±i}` for `tanh`, `coth`, `sech`,
`csch`, `tan`, `cot`, `sec`, `csc`, plus any linear denominator root). -/
def lauCandPoles (D : CPoly (NFC.NF f)) : List (NFC.NF f) :=
  let i := NFC.mk f [0, 1]
  let linRoot : List (NFC.NF f) :=
    match CPoly.trim D with
    | [d₀, d₁] => if d₀ ≠ 0 && d₁ ≠ 0 then [-d₀ / d₁] else []
    | _ => []
  linRoot ++ [1, -1, i, -i, 2, -2, (1 / 2 : NFC.NF f), -(1 / 2 : NFC.NF f),
    2 * i, -2 * i, (1 / 2 : NFC.NF f) * i, -(1 / 2 : NFC.NF f) * i,
    1 + i, 1 - i, -1 + i, -1 - i]

/-- Run the constant-point residue check at `(α, two)`. -/
def lauAtPoint {Code : Type*} (O : COps Code) (cC : NFC.NF f → Code)
    (tC : Code) (G : CPoly (NFC.NF f)) (k : ℕ) (gC : Code)
    (ND : CPoly (NFC.NF f) × CPoly (NFC.NF f)) (α : NFC.NF f) (two : Bool) : Option Bool :=
  let d := resPoleData ND.1 ND.2 α two
  let ηC := O.mul (polyTCode O cC tC G) (O.inv (powCode O tC k))
  if resPoleChk ND.1 ND.2 α d.1 d.2.1 d.2.2.1 d.2.2.2 &&
      lauResCodeChk O cC gC ηC α d.1 d.2.1 then
    some false
  else none

/-- Run `lauSplit`, `lauComp`, `resToFr`, and test candidate poles of order 2 or 1. -/
def lauCheckWith {Code : Type*} (O : COps Code) (cC : NFC.NF f → Code) (xC : Code)
    (rT : UE) (tC : Code) (vC? : Option (UE × Code)) (rθ : UE)
    (G : CPoly (NFC.NF f)) (k : ℕ) (e : UE) : Option Bool :=
  (lauSplit f O cC xC rT tC vC? rθ e).bind fun gr ↦
    (lauComp O cC UT.kap (NFC.mk f [0, 1]) xC rT tC vC? gr.1).bind fun gC ↦
      (UE.resToFr f UT.kap rθ gr.2).bind fun ND ↦
        (lauCandPoles f ND.2).findSome? fun α ↦
          (lauAtPoint f O cC tC G k gC ND α true).orElse fun _ ↦
            lauAtPoint f O cC tC G k gC ND α false

end Split

/-! ### Two-level (`ℚ(i)(x)(T)`) and three-level (`ℚ(i)(x)(v)(T)`) base towers -/

section Towers

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- Executable operations on `ℚ(i)(x)(T)` with `T′ = c₁ T`. -/
def lauW2T (c₁ : NFC.NF f) : GPoly (GFrac (NFC.NF f)) :=
  [(ops₁g (NFC.NF f)).zero, ([c₁], [1])]

def lauOps2 (c₁ : NFC.NF f) : COps (GFrac (GFrac (NFC.NF f))) :=
  (ops₁g (NFC.NF f)).monomial (lauW2T f c₁)

def lauC2 (r : NFC.NF f) : GFrac (GFrac (NFC.NF f)) :=
  liftC (ops₁g (NFC.NF f)) ([r], [1])

def lauX2 : GFrac (GFrac (NFC.NF f)) :=
  liftC (ops₁g (NFC.NF f)) ([0, 1], [1])

def lauT2 : GFrac (GFrac (NFC.NF f)) :=
  tC (ops₁g (NFC.NF f))

/-- Executable operations on `ℚ(i)(x)(v)(T)` with `v′ = En/Ed`, `T′ = c₁ T`. -/
def lauW2P (En Ed : CPoly (NFC.NF f)) : GPoly (GFrac (NFC.NF f)) :=
  [(En, Ed)]

def lauOpsP (En Ed : CPoly (NFC.NF f)) : COps (GFrac (GFrac (NFC.NF f))) :=
  (ops₁g (NFC.NF f)).monomial (lauW2P f En Ed)

def lauW3T (En Ed : CPoly (NFC.NF f)) (c₁ : NFC.NF f) :
    GPoly (GFrac (GFrac (NFC.NF f))) :=
  [(lauOpsP f En Ed).zero, liftC (ops₁g (NFC.NF f)) ([c₁], [1])]

def lauOps3 (En Ed : CPoly (NFC.NF f)) (c₁ : NFC.NF f) :
    COps (GFrac (GFrac (GFrac (NFC.NF f)))) :=
  (lauOpsP f En Ed).monomial (lauW3T f En Ed c₁)

def lauC3 (En Ed : CPoly (NFC.NF f)) (r : NFC.NF f) :
    GFrac (GFrac (GFrac (NFC.NF f))) :=
  liftC (lauOpsP f En Ed) (liftC (ops₁g (NFC.NF f)) ([r], [1]))

def lauX3 (En Ed : CPoly (NFC.NF f)) :
    GFrac (GFrac (GFrac (NFC.NF f))) :=
  liftC (lauOpsP f En Ed) (liftC (ops₁g (NFC.NF f)) ([0, 1], [1]))

def lauV3 (En Ed : CPoly (NFC.NF f)) :
    GFrac (GFrac (GFrac (NFC.NF f))) :=
  liftC (lauOpsP f En Ed) (tC (ops₁g (NFC.NF f)))

def lauT3 (En Ed : CPoly (NFC.NF f)) :
    GFrac (GFrac (GFrac (NFC.NF f))) :=
  tC (lauOpsP f En Ed)

end Towers

/-- Try an ordered pair `(a₁, a₂)` of exponential arguments (`T = exp a₁`, `θ = exp a₂`),
with either 0 primitives or 1 non-exact primitive `(isAt, u)`. -/
def lauTryPair (a₁ a₂ : UE) (prim? : Option (Bool × UE)) (e : UE) : Option Bool :=
  let rT := UE.exp a₁
  let rθ := UE.exp a₂
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    (polyK fIae UT.kap a₁).bind fun p₁ ↦
      match CPoly.trim p₁ with
      | [_, c₁] =>
        (UE.resToFr fIae UT.kap rT a₂).bind fun A₂ ↦
          (lauArgProp c₁ A₂.1 A₂.2).bind fun gk ↦
            if lauArgChk c₁ A₂.1 A₂.2 gk.1 gk.2 then
              match prim? with
              | none =>
                if nodesIn e [UT.kap, rT, rθ] then
                  lauCheckWith fIae (lauOps2 fIae c₁) (lauC2 fIae) (lauX2 fIae) rT
                    (lauT2 fIae) none rθ gk.1 gk.2 e
                else none
              | some (isAt, u) =>
                let pN := primNodeU isAt u
                if nodesIn e [UT.kap, pN, rT, rθ] then
                  (primED isAt u).bind fun ED ↦
                    let Iη := CPoly.integrateRational ED.1 ED.2
                    if primChk isAt u ED.1 ED.2 && !isZero ED.2 &&
                        CPoly.rationalCheck ED.1 ED.2 Iη && !isZero Iη.r then
                      let En := castNF fIae ED.1
                      let Ed := castNF fIae ED.2
                      lauCheckWith fIae (lauOps3 fIae En Ed c₁) (lauC3 fIae En Ed)
                        (lauX3 fIae En Ed) rT (lauT3 fIae En Ed)
                        (some (pN, lauV3 fIae En Ed)) rθ gk.1 gk.2 e
                    else none
                else none
            else none
      | _ => none
  else none

/-- Core residue decider (with `i = UT.kap` already among the nodes). -/
def lauLogDecide0 (e : UE) : Option Bool :=
  let pr? : Option (Option (Bool × UE)) :=
    match primNodes e with
    | [] => some none
    | [pu] => some (some pu)
    | _ => none
  pr?.bind fun p? ↦
    match expNodes e with
    | [.exp a₁, .exp a₂] =>
      (lauTryPair a₁ a₂ p? e).orElse fun _ ↦ lauTryPair a₂ a₁ p? e
    | _ => none

/-- **Residue decider for `exp(Laurent(T))` over `ℚ(i)(x, T)` or `ℚ(i)(x, v, T)`**, with `i`
padded via `padKRun` when absent. -/
def lauLogDecide (e : UE) : Option Bool :=
  padKRun lauLogDecide0 (-1) e

/-! ### Soundness (`UOK lauLogDecide`) -/

section Soundness

lemma findSome_orElse_point {α β : Type*} (l : List α) (f₁ f₂ : α → Option β) (b : β)
    (h : (l.findSome? fun a ↦ (f₁ a).orElse fun _ ↦ f₂ a) = some b) :
    ∃ a ∈ l, f₁ a = some b ∨ f₂ a = some b := by
  obtain ⟨a, ha, hab⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨a, ha, res_orElse_some _ _ _ hab⟩

lemma lauCheckWith_ans {Code : Type*} (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]
    (O : COps Code) (cC : NFC.NF f → Code) (xC : Code) (rT : UE) (tC : Code)
    (vC? : Option (UE × Code)) (rθ : UE) (G : CPoly (NFC.NF f)) (k : ℕ) (e : UE) (ans : Bool)
    (h : lauCheckWith f O cC xC rT tC vC? rθ G k e = some ans) : ans = false := by
  unfold lauCheckWith at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, hp | hp⟩ := findSome_orElse_point _ _ _ _ h <;>
    (unfold lauAtPoint at hp; dsimp only at hp; split_ifs at hp;
     exact (Option.some.inj hp).symm)

set_option maxHeartbeats 3200000 in
-- connects abstract CField codes on F to Differential.no_liouville_exp_point in K'
lemma lauCheckWith_sound {Code K' F : Type}
    [Field K'] [CharZero K'] [Differential K']
    [Field F] [CharZero F] [Differential F] [Algebra F K'] [DifferentialAlgebra F K']
    (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]
    (O : COps Code) (M : CField Code F O)
    (hFc : ∀ z : K', z′ = 0 → ∃ c : F, algebraMap F K' c = z)
    (ιF : NFC.NF f →+* F) (hιF0 : ∀ r, (ιF r)′ = 0)
    (cC : NFC.NF f → Code) (hcC : ∀ r, M.sem (cC r) = ιF r)
    (xK : K') (ρK : UE → K')
    (hκ : algebraMap F K' (ιF (NFC.mk f [0, 1])) = ρK UT.kap)
    (xC : Code) (hxC : algebraMap F K' (M.sem xC) = xK)
    (rT : UE) (tC : Code) (htC : algebraMap F K' (M.sem tC) = ρK rT)
    (vC? : Option (UE × Code))
    (hvC : ∀ pN vC, vC? = some (pN, vC) → algebraMap F K' (M.sem vC) = ρK pN)
    (rθ : UE) (htrθ : Transcendental F (ρK rθ))
    (G : CPoly (NFC.NF f)) (k : ℕ)
    (hη0 : eval₂ ιF (M.sem tC) (toPoly G) / M.sem tC ^ k ≠ 0)
    (hθd : (ρK rθ)′ =
      algebraMap F K' (eval₂ ιF (M.sem tC) (toPoly G) / M.sem tC ^ k) * ρK rθ)
    (e : UE) (ans : Bool)
    (h : lauCheckWith f O cC xC rT tC vC? rθ G k e = some ans)
    {ι : Type} (s : Finset ι) (cc : ι → K') (u : ι → K') (v : K')
    (hd : ∀ i ∈ s, (cc i)′ = 0 ∧ u i ∈ F⟮ρK rθ⟯ ∧ u i ≠ 0) (hv : v ∈ F⟮ρK rθ⟯) :
    UE.val xK ρK e ≠ ∑ i ∈ s, cc i * logDeriv (u i) + v′ := by
  unfold lauCheckWith at h
  obtain ⟨gr, hgr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨gC, hgC, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨α, -, hpt⟩ := findSome_orElse_point _ _ _ _ h
  have runPt : ∀ two : Bool,
      lauAtPoint f O cC tC G k gC ND α two = some ans →
      UE.val xK ρK e ≠ ∑ i ∈ s, cc i * logDeriv (u i) + v′ := by
    intro two hp
    unfold lauAtPoint at hp
    dsimp only at hp
    split_ifs at hp with hboth
    rw [Bool.and_eq_true] at hboth
    obtain ⟨hpole, hcode⟩ := hboth
    set d := resPoleData ND.1 ND.2 α two
    set φ := algebraMap F K'
    set ιK : NFC.NF f →+* K' := φ.comp ιF
    have hinjθ : ∀ W : (NFC.NF f)[X], eval₂ ιK (ρK rθ) W = 0 → W = 0 := by
      intro W hW
      have h1 : aeval (ρK rθ) (W.map ιF) = 0 := by
        rw [aeval_def, eval₂_map]; exact hW
      have h2 : W.map ιF = 0 :=
        (transcendental_iff_injective.mp htrθ) (by rw [h1, map_zero])
      exact Polynomial.map_injective ιF ιF.injective (by rw [h2, Polynomial.map_zero])
    obtain ⟨hND2, hrval⟩ := UE.resToFr_val f xK ρK UT.kap rθ ιK hκ hinjθ gr.2 ND hND
    obtain ⟨hα0, hQα, hfrac⟩ :=
      resPoleChk_eval ιK (ρK rθ) ND.1 ND.2 α d.1 d.2.1 d.2.2.1 d.2.2.2 hpole hinjθ hND2
    have hgval : φ (M.sem gC) = UE.val xK ρK gr.1 :=
      lauComp_sem M φ ιK cC (fun r ↦ by rw [hcC]; rfl) xK ρK UT.kap (NFC.mk f [0, 1]) hκ
        xC hxC rT tC htC vC? hvC gr.1 gC hgC
    set ηC := O.mul (polyTCode O cC tC G) (O.inv (powCode O tC k))
    have hηsem : M.sem ηC = eval₂ ιF (M.sem tC) (toPoly G) / M.sem tC ^ k := by
      simp only [ηC, M.sem_mul, M.sem_inv, polyTCode_sem M ιF cC hcC tC G,
        powCode_sem M tC k, div_eq_mul_inv]
    have hw0 := lauResCodeChk_sound M ιF cC hcC gC ηC α d.1 d.2.1 hcode
    rw [hηsem] at hw0
    have hsplit := lauSplit_val f xK ρK O cC xC rT tC vC? rθ e gr hgr
    rw [hsplit, ← hgval, hrval, hfrac]
    have hevP : ∀ R : (NFC.NF f)[X], eval₂ ιK (ρK rθ) R = aeval (ρK rθ) (R.map ιF) :=
      fun R ↦ by rw [aeval_def, eval₂_map]
    rw [hevP (toPoly d.2.2.1), hevP (toPoly d.2.2.2)]
    exact Differential.no_liouville_exp_point hFc (ρK rθ) htrθ
      (eval₂ ιF (M.sem tC) (toPoly G) / M.sem tC ^ k) hη0 hθd
      (ιF α) (ιF d.1) (ιF d.2.1) (hιF0 α) (hιF0 d.1) (hιF0 d.2.1)
      ((map_ne_zero ιF).mpr hα0) (M.sem gC)
      ((toPoly d.2.2.1).map ιF) ((toPoly d.2.2.2).map ιF)
      (by rw [eval_map, eval₂_at_apply]; exact (map_ne_zero ιF).mpr hQα)
      hw0 s cc u v hd hv
  rcases hpt with hp | hp
  · exact runPt true hp
  · exact runPt false hp

lemma val_map_hom {E K' : Type*} [Field E] [CharZero E] [Field K'] [CharZero K']
    (ψ : E →+* K') (x : E) (ρ : UE → E) :
    ∀ e : UE, ψ (UE.val x ρ e) = UE.val (ψ x) (fun n ↦ ψ (ρ n)) e
  | .x => rfl
  | .cst q => map_ratCast ψ q
  | .add a b => by simp [UE.val, val_map_hom ψ x ρ a, val_map_hom ψ x ρ b]
  | .mul a b => by simp [UE.val, val_map_hom ψ x ρ a, val_map_hom ψ x ρ b]
  | .neg a => by simp [UE.val, val_map_hom ψ x ρ a]
  | .inv a => by simp [UE.val, val_map_hom ψ x ρ a]
  | .root _ _ | .exp _ | .log _ | .atan _ => rfl

lemma sem_liftC_monomialIn {α K L : Type*} [Field K] [Differential K] {O : COps α}
    (M : CField α K O) (w : GPoly α) [Field L] [Differential L] [Algebra K[X] L]
    [IsFractionRing K[X] L] [Differential K[X]] [DifferentialAlgebra K[X] L]
    (hD : ∀ P : K[X], P′ = implicitDeriv (GPoly.toPoly M w) P) (c : α) :
    (M.monomialIn w L hD).sem (liftC O c) = algebraMap K[X] L (C (M.sem c)) := by
  change GFrac.semIn M L ([c], [O.one]) = _
  simp [GFrac.semIn, M.sem_one]

lemma sem_tC_monomialIn {α K L : Type*} [Field K] [Differential K] {O : COps α}
    (M : CField α K O) (w : GPoly α) [Field L] [Differential L] [Algebra K[X] L]
    [IsFractionRing K[X] L] [Differential K[X]] [DifferentialAlgebra K[X] L]
    (hD : ∀ P : K[X], P′ = implicitDeriv (GPoly.toPoly M w) P) :
    (M.monomialIn w L hD).sem (tC O) = algebraMap K[X] L X := by
  change GFrac.semIn M L ([O.zero, O.one], [O.one]) = _
  simp [GFrac.semIn, M.sem_zero, M.sem_one]

lemma constField_mem_of_nodes {Kc E K' : Type} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero E]
    [Field K'] [Differential K'] [Algebra E K'] [DifferentialAlgebra E K']
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (e : UE) (hG : Gen Kc x ρ e)
    (S : Subfield K') (hSc : ∀ z : K', z′ = 0 → z ∈ S)
    (hxS : algebraMap E K' x ∈ S)
    (hnS : ∀ n ∈ e.nodes, algebraMap E K' (ρ n) ∈ S) :
    ∀ z ∈ constField E K', z ∈ S := by
  have hE : ∀ z : E, algebraMap E K' z ∈ S := fun z ↦ by
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {n | n ∈ e.nodes})) := hG z
    refine (Subfield.closure_le (t := S.comap (algebraMap E K'))).mpr ?_ hz
    rintro w (⟨k, rfl⟩ | hw | ⟨n, hn, rfl⟩)
    · exact hSc _ (by rw [deriv_algebraMap, deriv_algebraMap, hC, map_zero, map_zero])
    · change algebraMap E K' w ∈ S; rwa [hw]
    · exact hnS n hn
  let N : IntermediateField E K' := { S with algebraMap_mem' := hE }
  have hle : constField E K' ≤ N := adjoin_le_iff.mpr fun z hz ↦ hSc z hz
  exact fun z hz ↦ hle hz

set_option maxHeartbeats 1600000 in
-- core step above an already-constructed monomial extension (F, MF) of (KB, MB)
lemma lauStepT_core {CodeB E K' KB : Type}
    [Field E] [CharZero E] [Differential E]
    [Field K'] [CharZero K'] [Differential K'] [Algebra E K'] [DifferentialAlgebra E K']
    [Field KB] [CharZero KB] [Differential KB] [Algebra KB K'] [DifferentialAlgebra KB K']
    [Fact (Irreducible (toPoly fIae))]
    (OB : COps CodeB) (MB : CField CodeB KB OB)
    (hKBc : ∀ z : K', z′ = 0 → ∃ c : KB, algebraMap KB K' c = z)
    (x : E) (ρ : UE → E) (hκ' : (ρ UT.kap)′ = 0)
    (ι : NFC.NF fIae →+* E) (hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap)
    (hιc : ∀ r, (ι r)′ = 0)
    (ιKB : NFC.NF fIae →+* KB)
    (hιKB : ∀ r, algebraMap KB K' (ιKB r) = algebraMap E K' (ι r))
    (cCB : NFC.NF fIae → CodeB) (hcCB : ∀ r, MB.sem (cCB r) = ιKB r)
    (xCB : CodeB) (hxCB : algebraMap KB K' (MB.sem xCB) = algebraMap E K' x)
    (vCB? : Option (UE × CodeB))
    (hvCB : ∀ pN vC, vCB? = some (pN, vC) →
      algebraMap KB K' (MB.sem vC) = algebraMap E K' (ρ pN))
    (a₁ a₂ : UE) (c₁ : NFC.NF fIae)
    (hTdE : (ρ (.exp a₁))′ = ι c₁ * ρ (.exp a₁)) (hT0E : ρ (.exp a₁) ≠ 0)
    (htrT : Transcendental KB (algebraMap E K' (ρ (.exp a₁))))
    (A₂ : CPoly (NFC.NF fIae) × CPoly (NFC.NF fIae))
    (hA₂ : UE.resToFr fIae UT.kap (.exp a₁) a₂ = some A₂)
    (gk : CPoly (NFC.NF fIae) × ℕ) (harg : lauArgChk c₁ A₂.1 A₂.2 gk.1 gk.2 = true)
    (hθdE : (ρ (.exp a₂))′ = (UE.val x ρ a₂)′ * ρ (.exp a₂)) (hθ0E : ρ (.exp a₂) ≠ 0)
    (e : UE) (ans : Bool)
    (h : lauCheckWith fIae (OB.monomial [OB.zero, cCB c₁]) (fun r ↦ liftC OB (cCB r))
      (liftC OB xCB) (.exp a₁) (tC OB) (vCB?.map fun pv ↦ (pv.1, liftC OB pv.2))
      (.exp a₂) gk.1 gk.2 e = some ans)
    (hconst_sub : ∀ S : Subfield K', (∀ z : K', z′ = 0 → z ∈ S) →
      algebraMap E K' x ∈ S → (∀ n ∈ e.nodes, algebraMap E K' (ρ n) ∈ S) →
      ∀ z ∈ constField E K', z ∈ S)
    (hnodes_KB : ∀ n ∈ e.nodes, n = UT.kap ∨ n = .exp a₁ ∨ n = .exp a₂ ∨
      ∃ b : KB, algebraMap KB K' b = algebraMap E K' (ρ n))
    (F : Type) [Field F] [CharZero F] [Differential F] [Algebra KB F] [Algebra F K']
    [IsScalarTower KB F K'] [DifferentialAlgebra F K']
    [Differential KB[X]] [Algebra KB[X] F] [IsFractionRing KB[X] F] [DifferentialAlgebra KB[X] F]
    (hderP : ∀ P : KB[X], (P′).natDegree ≤ P.natDegree)
    (MF : CField (GFrac CodeB) F (OB.monomial [OB.zero, cCB c₁]))
    (hsem_lift : ∀ c : CodeB, MF.sem (liftC OB c) = algebraMap KB[X] F (C (MB.sem c)))
    (hsem_t : MF.sem (tC OB) = algebraMap KB[X] F X)
    (hcoeF : ∀ P : KB[X],
      algebraMap F K' (algebraMap KB[X] F P) = aeval (algebraMap E K' (ρ (.exp a₁))) P)
    (ht_memF : ∃ tF : F, algebraMap F K' tF = algebraMap E K' (ρ (.exp a₁)))
    {ι_s : Type} (s : Finset ι_s) (cc : ι_s → K') (u : ι_s → K') (v : K')
    (hd : ∀ i ∈ s, (cc i)′ = 0 ∧ u i ∈ constField E K' ∧ u i ≠ 0)
    (hv : v ∈ constField E K')
    (heq : algebraMap E K' (UE.val x ρ e) = ∑ i ∈ s, cc i * logDeriv (u i) + v′) : False := by
  classical
  have hψd : ∀ z : E, (algebraMap E K' z)′ = algebraMap E K' z′ := fun z ↦ deriv_algebraMap z
  obtain ⟨ιF, hιF_def⟩ : ∃ ιF : NFC.NF fIae →+* F, ιF = (algebraMap KB F).comp ιKB := ⟨_, rfl⟩
  have hKBF : ∀ b : KB, algebraMap F K' (algebraMap KB F b) = algebraMap KB K' b :=
    fun b ↦ (IsScalarTower.algebraMap_apply KB F K' b).symm
  have hιFK : ∀ r, algebraMap F K' (ιF r) = algebraMap KB K' (ιKB r) := fun r ↦ by
    rw [hιF_def]; exact hKBF (ιKB r)
  have hιF0 : ∀ r, (ιF r)′ = 0 := fun r ↦ by
    apply (algebraMap F K').injective
    rw [← deriv_algebraMap, hιFK, hιKB, hψd, hιc, map_zero, map_zero]
  have hcCF : ∀ r, MF.sem (liftC OB (cCB r)) = ιF r := fun r ↦ by
    apply (algebraMap F K').injective
    rw [hsem_lift, hcoeF, aeval_C, hcCB, hιFK]
  have hxCF : algebraMap F K' (MF.sem (liftC OB xCB)) = algebraMap E K' x := by
    rw [hsem_lift, hcoeF, aeval_C, hxCB]
  have htCF : algebraMap F K' (MF.sem (tC OB)) = algebraMap E K' (ρ (.exp a₁)) := by
    rw [hsem_t, hcoeF, aeval_X]
  have hvCF : ∀ pN vC, vCB?.map (fun pv ↦ (pv.1, liftC OB pv.2)) = some (pN, vC) →
      algebraMap F K' (MF.sem vC) = algebraMap E K' (ρ pN) := by
    intro pN vC hm
    obtain ⟨pv, hpv, heq'⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'
    rw [hsem_lift, hcoeF, aeval_C, hvCB pv.1 pv.2 hpv]
  have hinjTK : ∀ P : (NFC.NF fIae)[X],
      eval₂ ((algebraMap E K').comp ι) (algebraMap E K' (ρ (.exp a₁))) P = 0 → P = 0 := by
    intro P hP
    have hcomp : (algebraMap KB K').comp ιKB = (algebraMap E K').comp ι := RingHom.ext hιKB
    have h1 : aeval (algebraMap E K' (ρ (.exp a₁))) (P.map ιKB) = 0 := by
      rw [aeval_def, eval₂_map, hcomp]; exact hP
    have h2 : P.map ιKB = 0 :=
      (transcendental_iff_injective.mp htrT) (by rw [h1]; exact (map_zero _).symm)
    exact Polynomial.map_injective _ ιKB.injective (by rw [h2, Polynomial.map_zero])
  have hinjTE : ∀ P : (NFC.NF fIae)[X], eval₂ ι (ρ (.exp a₁)) P = 0 → P = 0 := fun P hP ↦
    hinjTK P (by rw [← hom_eval₂, hP, map_zero])
  obtain ⟨_, ha₂v⟩ := UE.resToFr_val fIae x ρ UT.kap (.exp a₁) ι hιg hinjTE a₂ A₂ hA₂
  obtain ⟨_, _, _, hGd, ha₂d⟩ :=
    lauArgChk_sound ι hιc (ρ (.exp a₁)) hT0E c₁ hTdE hinjTE A₂.1 A₂.2 gk.1 gk.2 harg
  have hθK0 : algebraMap E K' (ρ (.exp a₂)) ≠ 0 := (map_ne_zero (algebraMap E K')).mpr hθ0E
  obtain ⟨GKB, hGKB_def⟩ : ∃ GKB : KB[X], GKB = (toPoly gk.1).map ιKB := ⟨_, rfl⟩
  have hGKBdeg : gk.2 < GKB.natDegree := by
    rw [hGKB_def, natDegree_map_eq_of_injective ιKB.injective]; exact hGd
  have hcompF : (algebraMap F K').comp ιF = (algebraMap E K').comp ι :=
    RingHom.ext fun r ↦ (hιFK r).trans (hιKB r)
  have hcompKB : (algebraMap KB K').comp ιKB = (algebraMap E K').comp ι := RingHom.ext hιKB
  have hηF_eq : eval₂ ιF (MF.sem (tC OB)) (toPoly gk.1) / MF.sem (tC OB) ^ gk.2 =
      algebraMap KB[X] F GKB / algebraMap KB[X] F X ^ gk.2 := by
    apply (algebraMap F K').injective
    rw [map_div₀, map_div₀, map_pow, map_pow, hom_eval₂, htCF, hcompF, hcoeF GKB, hcoeF X,
      aeval_X, hGKB_def, aeval_def, eval₂_map, hcompKB]
  have hθKd : (algebraMap E K' (ρ (.exp a₂)))′ =
      algebraMap F K' (eval₂ ιF (MF.sem (tC OB)) (toPoly gk.1) /
        MF.sem (tC OB) ^ gk.2) * algebraMap E K' (ρ (.exp a₂)) := by
    rw [hψd, hθdE, ha₂v, ha₂d, map_mul, map_div₀, map_pow, hom_eval₂]
    congr 1
    symm
    rw [map_div₀, map_pow, hom_eval₂, htCF, hcompF]
  have htrθ : Transcendental F (algebraMap E K' (ρ (.exp a₂))) :=
    Differential.transcendental_exp_laurent hderP GKB gk.2 hGKBdeg hθK0 (by rw [hθKd, hηF_eq])
  have hη0 : eval₂ ιF (MF.sem (tC OB)) (toPoly gk.1) / MF.sem (tC OB) ^ gk.2 ≠ 0 := by
    rw [hηF_eq]
    have hinjF := IsFractionRing.injective KB[X] F
    have hG0 : GKB ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hGKBdeg; omega
    exact div_ne_zero ((map_ne_zero_iff _ hinjF).mpr hG0)
      (pow_ne_zero _ ((map_ne_zero_iff _ hinjF).mpr X_ne_zero))
  have hFc : ∀ z : K', z′ = 0 → ∃ c : F, algebraMap F K' c = z := fun z hz ↦ by
    obtain ⟨c, hc⟩ := hKBc z hz
    exact ⟨algebraMap KB F c, (hKBF c).trans hc⟩
  have hBc : ∀ z : K', z′ = 0 → z ∈ F⟮algebraMap E K' (ρ (.exp a₂))⟯ := fun z hz ↦ by
    obtain ⟨c, rfl⟩ := hFc z hz
    exact (F⟮algebraMap E K' (ρ (.exp a₂))⟯).algebraMap_mem c
  obtain ⟨tF, htF⟩ := ht_memF
  have hcf : ∀ z ∈ constField E K', z ∈ F⟮algebraMap E K' (ρ (.exp a₂))⟯ :=
    hconst_sub (F⟮algebraMap E K' (ρ (.exp a₂))⟯).toSubfield hBc
      (by
        rw [← hxCB, ← hKBF]
        exact (F⟮algebraMap E K' (ρ (.exp a₂))⟯).algebraMap_mem (algebraMap KB F (MB.sem xCB)))
      (fun n hn ↦ by
        rcases hnodes_KB n hn with rfl | rfl | rfl | ⟨b, hb⟩
        · exact hBc _ (by rw [hψd, hκ', map_zero])
        · rw [← htF]; exact (F⟮algebraMap E K' (ρ (.exp a₂))⟯).algebraMap_mem tF
        · exact mem_adjoin_simple_self F (algebraMap E K' (ρ (.exp a₂)))
        · rw [← hb, ← hKBF]
          exact (F⟮algebraMap E K' (ρ (.exp a₂))⟯).algebraMap_mem (algebraMap KB F b))
  have hκF : algebraMap F K' (ιF (NFC.mk fIae [0, 1])) = algebraMap E K' (ρ UT.kap) := by
    rw [hιFK (NFC.mk fIae [0, 1]), hιKB (NFC.mk fIae [0, 1]), hιg]
  have hval_eq : UE.val (algebraMap E K' x) (fun n ↦ algebraMap E K' (ρ n)) e =
      ∑ i ∈ s, cc i * logDeriv (u i) + v′ := by
    rw [← val_map_hom (algebraMap E K') x ρ e, heq]
  exact lauCheckWith_sound fIae (OB.monomial [OB.zero, cCB c₁]) MF hFc ιF hιF0
    (fun r ↦ liftC OB (cCB r)) hcCF (algebraMap E K' x) (fun n ↦ algebraMap E K' (ρ n)) hκF
    (liftC OB xCB) hxCF (.exp a₁) (tC OB) htCF
    (vCB?.map fun pv ↦ (pv.1, liftC OB pv.2)) hvCF
    (.exp a₂) htrθ gk.1 gk.2 hη0 hθKd e ans h s cc u v
    (fun i hi ↦ ⟨(hd i hi).1, hcf (u i) (hd i hi).2.1, (hd i hi).2.2⟩) (hcf v hv) hval_eq

-- single monomial step F = KB⟮T⟯ above an abstract base CField MB on KB
lemma lauStepT_sound {CodeB E K' KB : Type}
    [Field E] [CharZero E] [Differential E]
    [Field K'] [CharZero K'] [Differential K'] [Algebra E K'] [DifferentialAlgebra E K']
    [Field KB] [CharZero KB] [Differential KB] [Algebra KB K'] [DifferentialAlgebra KB K']
    [Fact (Irreducible (toPoly fIae))]
    (OB : COps CodeB) (MB : CField CodeB KB OB)
    (hKBc : ∀ z : K', z′ = 0 → ∃ c : KB, algebraMap KB K' c = z)
    (x : E) (ρ : UE → E) (_hx : x′ = 1) (hκ' : (ρ UT.kap)′ = 0)
    (ι : NFC.NF fIae →+* E) (hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap)
    (hιc : ∀ r, (ι r)′ = 0)
    (ιKB : NFC.NF fIae →+* KB)
    (hιKB : ∀ r, algebraMap KB K' (ιKB r) = algebraMap E K' (ι r))
    (cCB : NFC.NF fIae → CodeB) (hcCB : ∀ r, MB.sem (cCB r) = ιKB r)
    (xCB : CodeB) (hxCB : algebraMap KB K' (MB.sem xCB) = algebraMap E K' x)
    (vCB? : Option (UE × CodeB))
    (hvCB : ∀ pN vC, vCB? = some (pN, vC) →
      algebraMap KB K' (MB.sem vC) = algebraMap E K' (ρ pN))
    (a₁ a₂ : UE) (c₁ : NFC.NF fIae)
    (hTdE : (ρ (.exp a₁))′ = ι c₁ * ρ (.exp a₁)) (hT0E : ρ (.exp a₁) ≠ 0)
    (htrT : Transcendental KB (algebraMap E K' (ρ (.exp a₁))))
    (A₂ : CPoly (NFC.NF fIae) × CPoly (NFC.NF fIae))
    (hA₂ : UE.resToFr fIae UT.kap (.exp a₁) a₂ = some A₂)
    (gk : CPoly (NFC.NF fIae) × ℕ) (harg : lauArgChk c₁ A₂.1 A₂.2 gk.1 gk.2 = true)
    (hθdE : (ρ (.exp a₂))′ = (UE.val x ρ a₂)′ * ρ (.exp a₂)) (hθ0E : ρ (.exp a₂) ≠ 0)
    (e : UE) (ans : Bool)
    (h : lauCheckWith fIae (OB.monomial [OB.zero, cCB c₁]) (fun r ↦ liftC OB (cCB r))
      (liftC OB xCB) (.exp a₁) (tC OB) (vCB?.map fun pv ↦ (pv.1, liftC OB pv.2))
      (.exp a₂) gk.1 gk.2 e = some ans)
    (hconst_sub : ∀ S : Subfield K', (∀ z : K', z′ = 0 → z ∈ S) →
      algebraMap E K' x ∈ S → (∀ n ∈ e.nodes, algebraMap E K' (ρ n) ∈ S) →
      ∀ z ∈ constField E K', z ∈ S)
    (hnodes_KB : ∀ n ∈ e.nodes, n = UT.kap ∨ n = .exp a₁ ∨ n = .exp a₂ ∨
      ∃ b : KB, algebraMap KB K' b = algebraMap E K' (ρ n))
    {ι_s : Type} (s : Finset ι_s) (cc : ι_s → K') (u : ι_s → K') (v : K')
    (hd : ∀ i ∈ s, (cc i)′ = 0 ∧ u i ∈ constField E K' ∧ u i ≠ 0)
    (hv : v ∈ constField E K')
    (heq : algebraMap E K' (UE.val x ρ e) = ∑ i ∈ s, cc i * logDeriv (u i) + v′) : False := by
  have hwT : (algebraMap E K' (ρ (.exp a₁)))′ =
      aeval (algebraMap E K' (ρ (.exp a₁))) (C (ιKB c₁) * X : KB[X]) := by
    rw [map_mul, aeval_C, aeval_X, deriv_algebraMap, hTdE, map_mul, hιKB]
  let _ := algebraAdjoinSimple (F := KB) (algebraMap E K' (ρ (.exp a₁)))
  let _ : Differential KB[X] := polynomialOfDeriv (C (ιKB c₁) * X)
  let _ : Differential (KB⟮algebraMap E K' (ρ (.exp a₁))⟯) :=
    differentialOfDerivClosed
      (derivClosed_adjoin_simple (algebraMap E K' (ρ (.exp a₁))) (C (ιKB c₁) * X) hwT)
  have _ : IsFractionRing KB[X] (KB⟮algebraMap E K' (ρ (.exp a₁))⟯) :=
    isFractionRing_adjoin_simple (algebraMap E K' (ρ (.exp a₁))) htrT
  have _ : DifferentialAlgebra KB[X] (KB⟮algebraMap E K' (ρ (.exp a₁))⟯) :=
    differentialAlgebra_adjoin_simple (algebraMap E K' (ρ (.exp a₁))) (C (ιKB c₁) * X) hwT
  have _ : DifferentialAlgebra (KB⟮algebraMap E K' (ρ (.exp a₁))⟯) K' :=
    differentialAlgebra_of_derivClosed
      (derivClosed_adjoin_simple (algebraMap E K' (ρ (.exp a₁))) (C (ιKB c₁) * X) hwT)
  have _ : CharZero (KB⟮algebraMap E K' (ρ (.exp a₁))⟯) :=
    charZero_of_injective_algebraMap (algebraMap KB (KB⟮algebraMap E K' (ρ (.exp a₁))⟯)).injective
  have hWT : GPoly.toPoly MB [OB.zero, cCB c₁] = C (ιKB c₁) * X := by
    rw [GPoly.toPoly_cons, GPoly.toPoly_cons, GPoly.toPoly_nil, MB.sem_zero, hcCB]
    simp
  have hDT : ∀ P : KB[X], P′ = implicitDeriv (GPoly.toPoly MB [OB.zero, cCB c₁]) P := fun P ↦ by
    rw [hWT]; rfl
  exact lauStepT_core OB MB hKBc x ρ hκ' ι hιg hιc ιKB hιKB cCB hcCB xCB hxCB vCB? hvCB
    a₁ a₂ c₁ hTdE hT0E htrT A₂ hA₂ gk harg hθdE hθ0E e ans h hconst_sub hnodes_KB
    (KB⟮algebraMap E K' (ρ (.exp a₁))⟯)
    (fun P ↦ natDegree_implicitDeriv_C_mul_X_le (ιKB c₁) P)
    (MB.monomialIn [OB.zero, cCB c₁] (KB⟮algebraMap E K' (ρ (.exp a₁))⟯) hDT)
    (fun c ↦ sem_liftC_monomialIn MB _ hDT c)
    (sem_tC_monomialIn MB _ hDT)
    (fun P ↦ algebraMap_adjoinSimple (algebraMap E K' (ρ (.exp a₁))) P)
    ⟨⟨algebraMap E K' (ρ (.exp a₁)), mem_adjoin_simple_self KB _⟩, rfl⟩
    s cc u v hd hv heq

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- constructs the 2-level CField model over constants K' (no primitive) for lauCheckWith_sound
theorem lauTryPair_none_spec (a₁ a₂ : UE) (e : UE) (ans : Bool)
    (h : lauTryPair a₁ a₂ none e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold lauTryPair at h
  dsimp only at h
  set rT := UE.exp a₁
  set rθ := UE.exp a₂
  by_cases hf : Kron.irredQ fIae = true; swap
  · rw [dif_neg hf] at h; cases h
  rw [dif_pos hf] at h
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨p₁, hp₁, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i c₀ c₁ hp₁tr
    obtain ⟨A₂, hA₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨gk, -, h⟩ := Option.bind_eq_some_iff.mp h
    by_cases harg : lauArgChk c₁ A₂.1 A₂.2 gk.1 gk.2 = true; swap
    · rw [if_neg harg] at h; cases h
    rw [if_pos harg] at h
    have hmain : ans = false ∧ ¬HasElementaryIntegral (UE.val x ρ e) := by
        split_ifs at h with hN
        obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
        have hκm : UT.kap ∈ e.nodes := hmem _ (by simp)
        have hTm : rT ∈ e.nodes := hmem _ (by simp)
        have hθm : rθ ∈ e.nodes := hmem _ (by simp)
        refine ⟨lauCheckWith_ans fIae _ _ _ _ _ _ _ _ _ _ _ h, fun hEl ↦ ?_⟩
        obtain ⟨K', _, _, _, _, _, s, cc, u, v, hd, hv, heq⟩ :=
          (hasElementaryIntegral_iff_liouvilleIn _).mp hEl
        set ψ := algebraMap E K'
        have _ : CharZero K' := charZero_of_injective_algebraMap ψ.injective
        have hψd : ∀ z : E, (ψ z)′ = ψ z′ := fun z ↦ deriv_algebraMap z
        let Cc := constants K'
        let _ : Differential Cc := ⟨0⟩
        have hCc0 : ∀ c : Cc, c′ = 0 := fun _ ↦ rfl
        have _ : DifferentialAlgebra Cc K' := ⟨fun c ↦ c.2⟩
        have _ : CharZero Cc := ⟨fun m n hm ↦ by
          have := congrArg (fun z : Cc ↦ (z : K')) hm; simpa using this⟩
        have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
        have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
        have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
          simp [fIae, CPoly.toPoly]
          push_cast at hκn
          linear_combination hκn
        set ι : NFC.NF fIae →+* E := nfHom fIae (ρ UT.kap) hroot
        have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := nfHom_gen fIae _ hroot
        have hιc : ∀ r, (ι r)′ = 0 := nfHom_deriv fIae _ hroot hκ'
        let ιC : NFC.NF fIae →+* Cc :=
          { toFun := fun r ↦ ⟨ψ (ι r), by rw [mem_constants, hψd, hιc, map_zero]⟩
            map_one' := Subtype.ext (by simp)
            map_mul' := fun _ _ ↦ Subtype.ext (by simp)
            map_zero' := Subtype.ext (by simp)
            map_add' := fun _ _ ↦ Subtype.ext (by simp) }
        set xK := ψ x
        set ρK : UE → K' := fun n ↦ ψ (ρ n)
        have hxK : xK′ = 1 := by rw [hψd, hx, map_one]
        have htrx : Transcendental Cc xK :=
          transcendental_of_deriv_ne_zero hCc0 (by rw [hxK]; exact one_ne_zero)
        have hwx : xK′ = aeval xK (1 : Cc[X]) := by rw [hxK, map_one]
        let _ := algebraAdjoinSimple (F := Cc) xK
        let _ : Differential Cc[X] := polynomialOfDeriv (1 : Cc[X])
        let _ : Differential Cc⟮xK⟯ :=
          differentialOfDerivClosed (derivClosed_adjoin_simple xK 1 hwx)
        have _ : IsFractionRing Cc[X] Cc⟮xK⟯ := isFractionRing_adjoin_simple xK htrx
        have _ : DifferentialAlgebra Cc[X] Cc⟮xK⟯ :=
          differentialAlgebra_adjoin_simple xK 1 hwx
        have _ : DifferentialAlgebra Cc⟮xK⟯ K' :=
          differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple xK 1 hwx)
        have _ : CharZero Cc⟮xK⟯ :=
          charZero_of_injective_algebraMap (algebraMap Cc Cc⟮xK⟯).injective
        have hDx : ∀ P : Cc[X], P′ = derivative P := fun P ↦
          implicitDeriv_one_of_trivial hCc0 P
        set M₁ := M₁In (K₁ := Cc⟮xK⟯) ιC hCc0 hDx
        obtain ⟨hTdE, hT0E⟩ := hR.2.1 a₁ hTm
        have ha₁v : UE.val x ρ a₁ = eval₂ ι x (toPoly p₁) :=
          polyK_val x ρ fIae UT.kap ι hιg a₁ p₁ hp₁
        have hp₁d : (UE.val x ρ a₁)′ = ι c₁ := by
          rw [ha₁v, deriv_eval₂_const ι hιc x hx, ← toPoly_trim, hp₁tr]
          simp [CPoly.toPoly]
        have hTK0 : ρK rT ≠ 0 := (map_ne_zero ψ).mpr hT0E
        set η₁ : Cc⟮xK⟯ := algebraMap Cc Cc⟮xK⟯ (ιC c₁)
        have hTK' : (ρK rT)′ = algebraMap Cc⟮xK⟯ K' η₁ * ρK rT := by
          change (ψ (ρ rT))′ = _
          rw [hψd, hTdE, hp₁d, map_mul]
          rfl
        have hc₁0 : c₁ ≠ 0 := by
          simp only [lauArgChk, Bool.and_eq_true, decide_eq_true_eq] at harg
          exact harg.1.1.1.1.1
        have htrT : Transcendental Cc⟮xK⟯ (ρK rT) := by
          refine transcendental_exponential η₁ hTK0 hTK' fun n hn b hb ↦ ?_
          apply Subtype.ext
          have hbK : ((b : Cc⟮xK⟯) : K')′ =
              ((n : K') * ψ (ι c₁)) * ((b : Cc⟮xK⟯) : K') := by
            have h1 := congrArg (algebraMap Cc⟮xK⟯ K') hb
            rw [← deriv_algebraMap, map_mul, map_mul, map_natCast] at h1
            exact h1
          have hμPX : (n : K') * ψ (ι c₁) ∈ Differential.XP.PX xK :=
            mul_mem (natCast_mem _ n)
              (Subring.subset_closure (Set.mem_insert_of_mem _
                (show (ψ (ι c₁))′ = 0 by rw [hψd, hιc, map_zero])))
          have hμ0 : (n : K') * ψ (ι c₁) ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr hn) ((_root_.map_ne_zero (ψ.comp ι)).mpr hc₁0)
          exact Differential.XP.hom_base' xK hxK _ hμPX hμ0 b.val b.2 hbK
        obtain ⟨hθdE, hθ0E⟩ := hR.2.1 a₂ hθm
        refine lauStepT_sound (ops₁g (NFC.NF fIae)) M₁
          (fun z hz ↦ ⟨algebraMap Cc Cc⟮xK⟯ ⟨z, hz⟩, rfl⟩)
          x ρ hx hκ' ι hιg hιc ((algebraMap Cc Cc⟮xK⟯).comp ιC) (fun _ ↦ rfl)
          (fun r ↦ ([r], [1]))
          (fun r ↦ by
            rw [sem_M₁In]
            apply Subtype.ext
            simp [CPoly.ev, CPoly.toPoly, algebraMap_adjoinSimple])
          ([0, 1], [1])
          (by
            rw [sem_M₁In]
            change ((algebraMap Cc[X] Cc⟮xK⟯ ((toPoly ([0, 1] : CPoly (NFC.NF fIae))).map ιC) /
              algebraMap Cc[X] Cc⟮xK⟯ ((toPoly ([1] : CPoly (NFC.NF fIae))).map ιC) :
                Cc⟮xK⟯) : K') = xK
            rw [IntermediateField.coe_div, algebraMap_adjoinSimple, algebraMap_adjoinSimple]
            simp [CPoly.toPoly])
          none (fun _ _ h0 ↦ by cases h0)
          a₁ a₂ c₁ (by rw [hTdE, hp₁d]) hT0E htrT A₂ hA₂ gk harg hθdE hθ0E e ans h
          (constField_mem_of_nodes hC x ρ e hG)
          (fun n hn ↦ by
            rcases (by simpa using hsub n hn : n = UT.kap ∨ n = rT ∨ n = rθ) with
              rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl)))
          s cc u v hd hv heq
    rw [hmain.1]
    simp [hmain.2]
  · cases h

set_option maxHeartbeats 3200000 in
-- constructs the 2-level base K₂ = Cc⟮x⟯⟮v⟯ and delegates level T to lauStepT_sound
theorem lauTryPair_some_spec (a₁ a₂ : UE) (isAt : Bool) (u₀ e : UE) (ans : Bool)
    (h : lauTryPair a₁ a₂ (some (isAt, u₀)) e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold lauTryPair at h
  dsimp only at h
  set rT := UE.exp a₁
  set rθ := UE.exp a₂
  by_cases hf : Kron.irredQ fIae = true; swap
  · rw [dif_neg hf] at h; cases h
  rw [dif_pos hf] at h
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨p₁, hp₁, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i c₀ c₁ hp₁tr
    obtain ⟨A₂, hA₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨gk, -, h⟩ := Option.bind_eq_some_iff.mp h
    by_cases harg : lauArgChk c₁ A₂.1 A₂.2 gk.1 gk.2 = true; swap
    · rw [if_neg harg] at h; cases h
    rw [if_pos harg] at h
    have hmain : ans = false ∧ ¬HasElementaryIntegral (UE.val x ρ e) := by
        set pN := primNodeU isAt u₀
        split_ifs at h with hN
        obtain ⟨ED, -, h⟩ := Option.bind_eq_some_iff.mp h
        set Iη := CPoly.integrateRational ED.1 ED.2
        split_ifs at h with hchkP
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchkP
        obtain ⟨⟨⟨hpc, hEd⟩, hrc⟩, hr0⟩ := hchkP
        obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
        have hκm : UT.kap ∈ e.nodes := hmem _ (by simp)
        have hpNm : pN ∈ e.nodes := hmem _ (by simp)
        have hTm : rT ∈ e.nodes := hmem _ (by simp)
        have hθm : rθ ∈ e.nodes := hmem _ (by simp)
        refine ⟨lauCheckWith_ans fIae _ _ _ _ _ _ _ _ _ _ _ h, fun hEl ↦ ?_⟩
        obtain ⟨K', _, _, _, _, _, s, cc, u, v, hd, hv, heq⟩ :=
          (hasElementaryIntegral_iff_liouvilleIn _).mp hEl
        set ψ := algebraMap E K'
        have _ : CharZero K' := charZero_of_injective_algebraMap ψ.injective
        have hψd : ∀ z : E, (ψ z)′ = ψ z′ := fun z ↦ deriv_algebraMap z
        let Cc := constants K'
        let _ : Differential Cc := ⟨0⟩
        have hCc0 : ∀ c : Cc, c′ = 0 := fun _ ↦ rfl
        have _ : DifferentialAlgebra Cc K' := ⟨fun c ↦ c.2⟩
        have _ : CharZero Cc := ⟨fun m n hm ↦ by
          have := congrArg (fun z : Cc ↦ (z : K')) hm; simpa using this⟩
        have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
        have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
        have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
          simp [fIae, CPoly.toPoly]
          push_cast at hκn
          linear_combination hκn
        set ι : NFC.NF fIae →+* E := nfHom fIae (ρ UT.kap) hroot
        have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := nfHom_gen fIae _ hroot
        have hιc : ∀ r, (ι r)′ = 0 := nfHom_deriv fIae _ hroot hκ'
        let ιC : NFC.NF fIae →+* Cc :=
          { toFun := fun r ↦ ⟨ψ (ι r), by rw [mem_constants, hψd, hιc, map_zero]⟩
            map_one' := Subtype.ext (by simp)
            map_mul' := fun _ _ ↦ Subtype.ext (by simp)
            map_zero' := Subtype.ext (by simp)
            map_add' := fun _ _ ↦ Subtype.ext (by simp) }
        set xK := ψ x
        set ρK : UE → K' := fun n ↦ ψ (ρ n)
        have hxK : xK′ = 1 := by rw [hψd, hx, map_one]
        have htrx : Transcendental Cc xK :=
          transcendental_of_deriv_ne_zero hCc0 (by rw [hxK]; exact one_ne_zero)
        have hwx : xK′ = aeval xK (1 : Cc[X]) := by rw [hxK, map_one]
        let _ := algebraAdjoinSimple (F := Cc) xK
        let _ : Differential Cc[X] := polynomialOfDeriv (1 : Cc[X])
        let _ : Differential Cc⟮xK⟯ :=
          differentialOfDerivClosed (derivClosed_adjoin_simple xK 1 hwx)
        have _ : IsFractionRing Cc[X] Cc⟮xK⟯ := isFractionRing_adjoin_simple xK htrx
        have _ : DifferentialAlgebra Cc[X] Cc⟮xK⟯ :=
          differentialAlgebra_adjoin_simple xK 1 hwx
        have _ : DifferentialAlgebra Cc⟮xK⟯ K' :=
          differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple xK 1 hwx)
        have _ : CharZero Cc⟮xK⟯ :=
          charZero_of_injective_algebraMap (algebraMap Cc Cc⟮xK⟯).injective
        have hDx : ∀ P : Cc[X], P′ = derivative P := fun P ↦
          implicitDeriv_one_of_trivial hCc0 P
        set M₁ := M₁In (K₁ := Cc⟮xK⟯) ιC hCc0 hDx
        -- Primitive `vK = ρK pN`
        have hpNE : (ρ pN)′ = _root_.Biquad.P x ED.1 / _root_.Biquad.P x ED.2 := by
          cases isAt <;> exact prim_deriv _ u₀ ED.1 ED.2 hpc hC x ρ hx e hR hpNm
        have hvKd : (ρK pN)′ = _root_.Biquad.P xK ED.1 / _root_.Biquad.P xK ED.2 := by
          change (ψ (ρ pN))′ = _
          rw [hψd, hpNE, map_div₀, Differential.XB.map_P_rat, Differential.XB.map_P_rat]
        have htrv : Transcendental Cc⟮xK⟯ (ρK pN) :=
          Differential.XB.transcendental_primBase xK hxK (ρK pN) ED.1 ED.2 Iη hEd hrc hr0 hvKd
        set En := castNF fIae ED.1
        set Ed := castNF fIae ED.2
        have hcast_poly : ∀ q : CPoly ℚ,
            ((algebraMap Cc[X] Cc⟮xK⟯ ((toPoly (castNF fIae q)).map ιC) : Cc⟮xK⟯) : K') =
              _root_.Biquad.P xK q := fun q ↦ by
          rw [algebraMap_adjoinSimple, aeval_def, eval₂_map]
          have hcomp : (algebraMap Cc K').comp ιC = ψ.comp ι := rfl
          rw [hcomp, eval₂_castNF]
        set ηv : Cc⟮xK⟯ := CPoly.ev Cc⟮xK⟯ ιC (En, Ed)
        have hηvK : (ηv : K') = _root_.Biquad.P xK ED.1 / _root_.Biquad.P xK ED.2 := by
          change ((algebraMap Cc[X] Cc⟮xK⟯ ((toPoly En).map ιC) /
            algebraMap Cc[X] Cc⟮xK⟯ ((toPoly Ed).map ιC) : Cc⟮xK⟯) : K') = _
          rw [IntermediateField.coe_div, hcast_poly ED.1, hcast_poly ED.2]
        have hwv : (ρK pN)′ = aeval (ρK pN) (C ηv : (Cc⟮xK⟯)[X]) := by
          rw [aeval_C]
          change (ρK pN)′ = (ηv : K')
          rw [hηvK, hvKd]
        set K₂ := (Cc⟮xK⟯)⟮ρK pN⟯
        let _ := algebraAdjoinSimple (F := Cc⟮xK⟯) (ρK pN)
        let _ : Differential (Cc⟮xK⟯)[X] := polynomialOfDeriv (C ηv)
        let _ : Differential K₂ :=
          differentialOfDerivClosed (derivClosed_adjoin_simple (ρK pN) (C ηv) hwv)
        have _ : IsFractionRing (Cc⟮xK⟯)[X] K₂ := isFractionRing_adjoin_simple (ρK pN) htrv
        have _ : DifferentialAlgebra (Cc⟮xK⟯)[X] K₂ :=
          differentialAlgebra_adjoin_simple (ρK pN) (C ηv) hwv
        have _ : DifferentialAlgebra K₂ K' :=
          differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple (ρK pN) (C ηv) hwv)
        have _ : CharZero K₂ :=
          charZero_of_injective_algebraMap (algebraMap Cc⟮xK⟯ K₂).injective
        have hW2P : GPoly.toPoly M₁ (lauW2P fIae En Ed) = C ηv := by
          simp only [lauW2P, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero]
          rw [sem_M₁In]
        set M₂P : CField (GFrac (GFrac (NFC.NF fIae))) K₂ (lauOpsP fIae En Ed) :=
          M₁.monomialIn (lauW2P fIae En Ed) K₂ fun P ↦ by rw [hW2P]; rfl
        -- `T = ρK rT` over `K₂`
        obtain ⟨hTdE, hT0E⟩ := hR.2.1 a₁ hTm
        have ha₁v : UE.val x ρ a₁ = eval₂ ι x (toPoly p₁) :=
          polyK_val x ρ fIae UT.kap ι hιg a₁ p₁ hp₁
        have hp₁d : (UE.val x ρ a₁)′ = ι c₁ := by
          rw [ha₁v, deriv_eval₂_const ι hιc x hx, ← toPoly_trim, hp₁tr]
          simp [CPoly.toPoly]
        have hTK0 : ρK rT ≠ 0 := (map_ne_zero ψ).mpr hT0E
        set η₁ : K₂ := algebraMap Cc⟮xK⟯ K₂ (algebraMap Cc Cc⟮xK⟯ (ιC c₁))
        have hTK' : (ρK rT)′ = algebraMap K₂ K' η₁ * ρK rT := by
          change (ψ (ρ rT))′ = _
          rw [hψd, hTdE, hp₁d, map_mul]
          rfl
        have hc₁0 : c₁ ≠ 0 := by
          simp only [lauArgChk, Bool.and_eq_true, decide_eq_true_eq] at harg
          exact harg.1.1.1.1.1
        have htrT : Transcendental K₂ (ρK rT) := by
          refine transcendental_exponential η₁ hTK0 hTK' fun n hn b hb ↦ ?_
          apply Subtype.ext
          have hbK : ((b : K₂) : K')′ =
              ((n : K') * ψ (ι c₁)) * ((b : K₂) : K') := by
            have h1 := congrArg (algebraMap K₂ K') hb
            rw [← deriv_algebraMap, map_mul, map_mul, map_natCast] at h1
            exact h1
          have hμPX : (n : K') * ψ (ι c₁) ∈ Differential.XP.PX xK :=
            mul_mem (natCast_mem _ n)
              (Subring.subset_closure (Set.mem_insert_of_mem _
                (show (ψ (ι c₁))′ = 0 by rw [hψd, hιc, map_zero])))
          have hμ0 : (n : K') * ψ (ι c₁) ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr hn) ((_root_.map_ne_zero (ψ.comp ι)).mpr hc₁0)
          have hbFl : (b : K') ∈ Differential.Fl xK [ρK pN] := by
            have h1 : (b : K') ∈ K₂.restrictScalars Cc := b.2
            rw [restrictScalars_adjoin_eq_sup] at h1
            exact h1
          exact Differential.XB.hom_primBase xK hxK (ρK pN) ED.1 ED.2 Iη hEd hrc hr0 hvKd
            _ hμPX hμ0 b.val hbFl hbK
        obtain ⟨hθdE, hθ0E⟩ := hR.2.1 a₂ hθm
        refine lauStepT_sound (lauOpsP fIae En Ed) M₂P
          (fun z hz ↦ ⟨algebraMap Cc⟮xK⟯ K₂ (algebraMap Cc Cc⟮xK⟯ ⟨z, hz⟩), rfl⟩)
          x ρ hx hκ' ι hιg hιc
          ((algebraMap Cc⟮xK⟯ K₂).comp ((algebraMap Cc Cc⟮xK⟯).comp ιC))
          (fun _ ↦ rfl)
          (fun r ↦ liftC (ops₁g (NFC.NF fIae)) ([r], [1]))
          (fun r ↦ by
            rw [sem_liftC_monomialIn, sem_M₁In]
            apply Subtype.ext
            rw [algebraMap_adjoinSimple, aeval_C]
            change ((CPoly.ev Cc⟮xK⟯ ιC ([r], [1]) : Cc⟮xK⟯) : K') = _
            simp [CPoly.ev, CPoly.toPoly, algebraMap_adjoinSimple])
          (liftC (ops₁g (NFC.NF fIae)) ([0, 1], [1]))
          (by
            rw [sem_liftC_monomialIn, sem_M₁In]
            refine (algebraMap_adjoinSimple (ρK pN) _).trans
              ((aeval_C (ρK pN) _).trans ?_)
            change ((algebraMap Cc[X] Cc⟮xK⟯ ((toPoly ([0, 1] : CPoly (NFC.NF fIae))).map ιC) /
              algebraMap Cc[X] Cc⟮xK⟯ ((toPoly ([1] : CPoly (NFC.NF fIae))).map ιC) :
                Cc⟮xK⟯) : K') = xK
            rw [IntermediateField.coe_div, algebraMap_adjoinSimple, algebraMap_adjoinSimple]
            simp [CPoly.toPoly])
          (some (pN, tC (ops₁g (NFC.NF fIae))))
          (fun pN' vC' hs ↦ by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
            rw [sem_tC_monomialIn]
            exact (algebraMap_adjoinSimple (ρK pN) X).trans (aeval_X (ρK pN)))
          a₁ a₂ c₁ (by rw [hTdE, hp₁d]) hT0E htrT A₂ hA₂ gk harg hθdE hθ0E e ans h
          (constField_mem_of_nodes hC x ρ e hG)
          (fun n hn ↦ by
            rcases (by simpa using hsub n hn : n = UT.kap ∨ n = pN ∨ n = rT ∨ n = rθ) with
              rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr
                ⟨⟨ρK pN, mem_adjoin_simple_self Cc⟮xK⟯ (ρK pN)⟩, rfl⟩))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl)))
          s cc u v hd hv heq
    rw [hmain.1]
    simp [hmain.2]
  · cases h

theorem lauTryPair_spec (a₁ a₂ : UE) (prim? : Option (Bool × UE)) (e : UE) (ans : Bool)
    (h : lauTryPair a₁ a₂ prim? e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  cases prim? with
  | none => exact lauTryPair_none_spec a₁ a₂ e ans h hC hconst x ρ hx hR hG
  | some pu => exact lauTryPair_some_spec a₁ a₂ pu.1 pu.2 e ans h hC hconst x ρ hx hR hG

theorem lauLogDecide0_spec (e : UE) (ans : Bool) (h : lauLogDecide0 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold lauLogDecide0 at h
  obtain ⟨p?, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i a₁ a₂ _
    rcases res_orElse_some _ _ _ h with h1 | h2
    · exact lauTryPair_spec a₁ a₂ p? e ans h1 hC hconst x ρ hx hR hG
    · exact lauTryPair_spec a₂ a₁ p? e ans h2 hC hconst x ρ hx hR hG
  · cases h

theorem lauLogDecide0_ok : UOK lauLogDecide0 := fun e ans h _ _ ↦ lauLogDecide0_spec e ans h

theorem lauLogDecide_ok : UOK lauLogDecide := padKRun_ok lauLogDecide0 lauLogDecide0_ok (-1)

theorem lauLogDecide_spec (e : UE) (ans : Bool) (h : lauLogDecide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  lauLogDecide_ok e ans h Kc E hC hconst x ρ hx hR hG

end Soundness

end Uni
