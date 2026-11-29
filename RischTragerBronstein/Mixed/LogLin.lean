import RischTragerBronstein.Mixed.LogLinTower
import RischTragerBronstein.Mixed.UnifiedLogRatio

/-!
# Exponentials of several bases under `LogLin` (no transcendence hypothesis)

**`LogLin ρ e`**: for logarithm nodes `log cᵢ` of `e` (`cᵢ` positive rationals) and integers `kᵢ`,
`∑ kᵢ ρ(log cᵢ) = 0` implies `∏ cᵢ^kᵢ = 1`. For the real logarithms this is **unconditionally
true** and elementary: `∑ kᵢ log cᵢ = log ∏ cᵢ^kᵢ`, and `log` is injective on the positive reals.
It says nothing about the algebraic nature of the logarithms: `ρ(log 2) = 1`,
`ρ(log 3) = √2`, or `ρ(log 3) = ρ(log 2)²` are allowed.

It is weaker than `LogRel` (Hermite–Lindemann, `LogRel.logLin`) and than what `LogRelGS`
(Gelfond–Schneider) gives on two bases.

**`logLinDecide`** (`logLinDecide_spec`, under `Realizes ∧ LogLin`): two exponentials
`A = c^q₁`, `B = d^q₂` (`q₁`, `q₂` linear, `c`, `d` coprime integers `≥ 2`) and an integrand
`κ Pⁱ Qʲ / (κ₁ Q + κ₂ Pᵏ)` (`{P, Q} = {A, B}`, monomials written with `*`, rational constants).
The residue at the simple pole `Q = −(κ₂/κ₁) Pᵏ` is a constant times `P^(i+kj−k)`:
* `i + kj ≠ k`: **no elementary integral** (`Tower.not_hasElementaryIntegral_linRes`: the residue
  test in the canonical tower over the — non-computable — field of constants), e.g.
  `1/(2ˣ + 3ˣ)`, `2ˣ/(3ˣ + 1)`;
* `i + kj = k`: the integrand is `κ' Wʲ/(W + β)`, `W = Q/Pᵏ`: an **elementary integral**
  (`hasElementaryIntegral_linRes`, explicit), e.g. `3ˣ/(2ˣ + 3ˣ)`.
Only the `ℚ`-linear independence of `q₁′ log c` and `q₂′ log d` is used (`logLin_two`).

**Where a transcendence hypothesis is genuinely needed.** `LogLin` cannot decide everything
that `LogRel`/`LogRelGS` decide: with `ρ(log 6) = 1` (allowed by `LogLin`) the integrand
`6ˣ (1/x − 1/x²)` is `(eˣ/x)′`, while for the real `log 6` (transcendental by Lindemann) it has
no elementary integral; similarly integrands rational in `2ˣ`, `3ˣ` whose Hermite reduction has
a pole of order `≥ 2` can become elementary when `log 2 / log 3` satisfies an algebraic
relation (for `t = 2ˣ`, `s = 3ˣ`, `X = t∂ₜ`, `Y = s∂ₛ`: `(Y² − 2X²)(1/(t + s))` is
`((Y − √2 X)(1/(t + s)))′ / log 3` when `log 2/log 3 = √2`), which Gelfond–Schneider excludes.
**Schanuel's conjecture** (no known theorem) would be needed only for answers depending on the
algebraic independence of `log 2`, `log 3`; none of the inputs handled here needs it, nor any
transcendence statement.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- **`LogLin`**: no integer relation between the logarithms of positive rationals other than
those coming from `∏ cᵢ^kᵢ = 1` — unconditionally true of the real logarithms (`log` is
injective on positive reals and `∑ kᵢ log cᵢ = log ∏ cᵢ^kᵢ`). -/
def LogLin {E : Type*} [Field E] [CharZero E] (ρ : UE → E) (e : UE) : Prop :=
  ∀ l : List (ℚ × ℤ), (∀ p ∈ l, UE.log (.cst p.1) ∈ e.nodes ∧ 0 < p.1) →
    (l.map fun p ↦ (p.2 : E) * ρ (.log (.cst p.1))).sum = 0 →
    (l.map fun p ↦ p.1 ^ p.2).prod = 1

section Hyp

variable {E : Type*} [Field E] [CharZero E]

/-- `LogRel` (Hermite–Lindemann) implies `LogLin`. -/
theorem LogRel.logLin {ρ : UE → E} {e : UE} (h : LogRel ρ e) : LogLin ρ e := by
  intro l hl hs
  by_contra hne
  have := h l hl hne X X_ne_zero
  rw [eval₂_X] at this
  exact this hs

/-- **Two bases**: `u log c + v log d = 0` (rational `u`, `v`) forces `u = v = 0` when `c`, `d`
are multiplicatively independent. -/
theorem logLin_two {ρ : UE → E} {e : UE} (hL : LogLin ρ e) {c d : ℚ}
    (hc : UE.log (.cst c) ∈ e.nodes) (hd : UE.log (.cst d) ∈ e.nodes) (hc0 : 0 < c) (hd0 : 0 < d)
    (hind : ∀ p q : ℤ, c ^ p = d ^ q → p = 0 ∧ q = 0) (u v : ℚ)
    (h : (u : E) * ρ (.log (.cst c)) + (v : E) * ρ (.log (.cst d)) = 0) : u = 0 ∧ v = 0 := by
  set p : ℤ := u.num * v.den with hp
  set q : ℤ := v.num * u.den with hq
  have hu : (u : E) = (u.num : E) / (u.den : E) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hv : (v : E) = (v.num : E) / (v.den : E) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hud : (u.den : E) ≠ 0 := by exact_mod_cast u.den_nz
  have hvd : (v.den : E) ≠ 0 := by exact_mod_cast v.den_nz
  have hs : (p : E) * ρ (.log (.cst c)) + (q : E) * ρ (.log (.cst d)) = 0 := by
    have e1 : (p : E) * ρ (.log (.cst c)) + (q : E) * ρ (.log (.cst d)) =
        ((u.den : E) * v.den) * ((u : E) * ρ (.log (.cst c)) + (v : E) * ρ (.log (.cst d))) := by
      rw [hu, hv, hp, hq]
      push_cast
      field_simp
    rw [e1, h, mul_zero]
  have key := hL [(c, p), (d, q)] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨hc, hc0⟩
    · exact ⟨hd, hd0⟩) (by simpa using hs)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at key
  have e2 : c ^ p = d ^ (-q) := by
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left key
  obtain ⟨h1, h2⟩ := hind p (-q) e2
  have h2' : q = 0 := by omega
  rw [hp] at h1
  rw [hq] at h2'
  have hun : u.num = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h (by exact_mod_cast v.den_nz)
  have hvn : v.num = 0 := by
    rcases mul_eq_zero.mp h2' with h | h
    · exact h
    · exact absurd h (by exact_mod_cast u.den_nz)
  exact ⟨Rat.num_eq_zero.mp hun, Rat.num_eq_zero.mp hvn⟩

end Hyp

/-! ### Syntax: `κ Pⁱ Qʲ / (κ₁ Q + κ₂ Pᵏ)` -/

/-- A monomial `κ Aⁱ Bʲ`. -/
def llMono (A B : UE) : UE → Option (ℚ × ℕ × ℕ)
  | .cst q => some (q, 0, 0)
  | .neg a => (llMono A B a).map fun m ↦ (-m.1, m.2.1, m.2.2)
  | .mul a b => (llMono A B a).bind fun m ↦ (llMono A B b).map fun m' ↦
      (m.1 * m'.1, m.2.1 + m'.2.1, m.2.2 + m'.2.2)
  | .exp a => if UE.exp a = A then some (1, 1, 0) else if UE.exp a = B then some (1, 0, 1)
      else none
  | _ => none

/-- The argument of an inverse. -/
def llInv : UE → Option UE
  | .inv s => some s
  | _ => none

lemma llInv_eq {b s : UE} (h : llInv b = some s) : b = .inv s := by
  cases b <;> simp_all [llInv]

/-- A monomial over a denominator. -/
def llFrac (A B : UE) : UE → Option ((ℚ × ℕ × ℕ) × UE)
  | .inv s => some ((1, 0, 0), s)
  | .mul a b =>
    match llInv b with
    | some s => (llMono A B a).map fun m ↦ (m, s)
    | none =>
      match llInv a with
      | some s => (llMono A B b).map fun m ↦ (m, s)
      | none => none
  | .neg a => (llFrac A B a).map fun p ↦ ((-p.1.1, p.1.2), p.2)
  | _ => none

/-- A denominator `κ₁ B + κ₂ Aᵏ`: `(κ₁, κ₂/κ₁, k)`. -/
def logLinDen (A B : UE) : UE → Option (ℚ × ℚ × ℕ)
  | .add M₁ M₂ =>
    match llMono A B M₁, llMono A B M₂ with
    | some (κ₁, 0, 1), some (κ₂, k, 0) =>
      if κ₁ ≠ 0 ∧ κ₂ ≠ 0 then some (κ₁, κ₂ / κ₁, k) else none
    | some (κ₂, k, 0), some (κ₁, 0, 1) =>
      if κ₁ ≠ 0 ∧ κ₂ ≠ 0 then some (κ₁, κ₂ / κ₁, k) else none
    | _, _ => none
  | _ => none

/-- **The pole `B = −β Aᵏ`** (`B` the top exponential): no elementary integral when the residue
`γ A^(i+kj−k)` is not constant. -/
def logLinTop (A B : UE) (e : UE) : Option Bool :=
  match llFrac A B e with
  | some ((κ, i, j), s) =>
    match logLinDen A B s with
    | some (_, _, k) => if κ ≠ 0 ∧ (i : ℤ) + k * j ≠ k then some false else some true
    | none => none
  | none => none

/-- **Two bases `c`, `d` (coprime integers `≥ 2`), linear exponents**: both orders. -/
def logLinRun (q₁ : UE) (c : ℚ) (q₂ : UE) (d : ℚ) (e : UE) : Option Bool :=
  match polyOf q₁, polyOf q₂ with
  | some p₁, some p₂ =>
    match CPoly.trim (CPoly.deriv p₁), CPoly.trim (CPoly.deriv p₂) with
    | [_], [_] =>
      if mulIndepChk c d && nodesIn e [.log (.cst c), .exp (.mul q₁ (.log (.cst c))),
          .log (.cst d), .exp (.mul q₂ (.log (.cst d)))] then
        (logLinTop (.exp (.mul q₁ (.log (.cst c)))) (.exp (.mul q₂ (.log (.cst d)))) e).orElse
          fun _ ↦ logLinTop (.exp (.mul q₂ (.log (.cst d)))) (.exp (.mul q₁ (.log (.cst c)))) e
      else none
    | _, _ => none
  | _, _ => none

/-- **Two exponentials of logarithms of rationals, a simple pole (under `LogLin`).** -/
def logLinDecide (e : UE) : Option Bool :=
  match expArgsU e with
  | [a₁, a₂] =>
    match expLogArg a₁, expLogArg a₂ with
    | some (q₁, c₁), some (q₂, c₂) => logLinRun q₁ c₁ q₂ c₂ e
    | _, _ => none
  | _ => none

/-! ### Values -/

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (A B : UE)

lemma val_monoAB : ∀ (e : UE) (m : ℚ × ℕ × ℕ), llMono A B e = some m →
    val x ρ e = (m.1 : E) * ρ A ^ m.2.1 * ρ B ^ m.2.2
  | .cst q, m, h => by
    simp only [llMono, Option.some.injEq] at h
    subst h
    simp [UE.val]
  | .neg a, m, h => by
    simp only [llMono] at h
    obtain ⟨m₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, val_monoAB a m₀ h₀]
    push_cast
    ring
  | .mul a b, m, h => by
    simp only [llMono] at h
    obtain ⟨m₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, val_monoAB a m₁ h₁, val_monoAB b m₂ h₂]
    push_cast
    ring
  | .exp a, m, h => by
    simp only [llMono] at h
    split_ifs at h with h1 h2
    · cases h
      simp [UE.val, h1]
    · cases h
      simp [UE.val, h2]
  | .x, m, h => by simp [llMono] at h
  | .add _ _, m, h => by simp [llMono] at h
  | .inv _, m, h => by simp [llMono] at h
  | .root _ _, m, h => by simp [llMono] at h
  | .log _, m, h => by simp [llMono] at h
  | .atan _, m, h => by simp [llMono] at h

lemma val_fracAB : ∀ (e : UE) (m : ℚ × ℕ × ℕ) (s : UE), llFrac A B e = some (m, s) →
    val x ρ e = (m.1 : E) * ρ A ^ m.2.1 * ρ B ^ m.2.2 / val x ρ s := by
  intro e
  induction e with
  | inv s ih =>
    intro m s' h
    simp only [llFrac, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [UE.val]
  | neg a ih =>
    intro m s h
    simp only [llFrac] at h
    obtain ⟨p, hp, hp'⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hp'
    obtain ⟨rfl, rfl⟩ := hp'
    rw [UE.val, ih p.1 p.2 hp]
    push_cast
    ring
  | mul a b iha ihb =>
    intro m s h
    simp only [llFrac] at h
    split at h
    · rename_i s₀ hb
      obtain ⟨m₀, h₀, hm⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      rw [llInv_eq hb]
      simp only [UE.val, val_monoAB x ρ A B _ _ h₀, div_eq_mul_inv]
    · split at h
      · rename_i s₀ ha
        obtain ⟨m₀, h₀, hm⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        rw [llInv_eq ha]
        simp only [UE.val, val_monoAB x ρ A B _ _ h₀, div_eq_mul_inv]
        ring
      · cases h
  | x => intro m s h; simp [llFrac] at h
  | cst _ => intro m s h; simp [llFrac] at h
  | add _ _ _ _ => intro m s h; simp [llFrac] at h
  | root _ _ _ => intro m s h; simp [llFrac] at h
  | exp _ _ => intro m s h; simp [llFrac] at h
  | log _ _ => intro m s h; simp [llFrac] at h
  | atan _ _ => intro m s h; simp [llFrac] at h

lemma val_linDen (s : UE) (κ₁ β : ℚ) (k : ℕ) (h : logLinDen A B s = some (κ₁, β, k)) :
    κ₁ ≠ 0 ∧ β ≠ 0 ∧ val x ρ s = (κ₁ : E) * (ρ B + (β : E) * ρ A ^ k) := by
  unfold logLinDen at h
  split at h
  · rename_i M₁ M₂
    split at h
    · rename_i κ₁' κ₂ k' h₁ h₂
      split_ifs at h with hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨hk.1, div_ne_zero hk.2 hk.1, ?_⟩
      rw [UE.val, val_monoAB x ρ A B _ _ h₁, val_monoAB x ρ A B _ _ h₂]
      have : (κ₁' : E) ≠ 0 := by exact_mod_cast hk.1
      push_cast
      field_simp
    · rename_i κ₂ k' κ₁' h₁ h₂
      split_ifs at h with hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨hk.1, div_ne_zero hk.2 hk.1, ?_⟩
      rw [UE.val, val_monoAB x ρ A B _ _ h₁, val_monoAB x ρ A B _ _ h₂]
      have : (κ₁' : E) ≠ 0 := by exact_mod_cast hk.1
      push_cast
      field_simp
      ring
    · cases h
  · cases h

end Val

/-! ### The elementary case: a constant residue -/

section Elem

variable {L : Type*} [Field L] [Differential L] [CharZero L]

/-- `∫ Wʲ/(W + β)` is elementary for an exponential `W′ = μ W` with a constant `μ ≠ 0`
(polynomial division; `∫ 1/(W + β) = (x − log(W + β)/μ)/β`). -/
theorem hasElementaryIntegral_pow_div (x W μ β : L) (hx : x′ = 1) (hW : W′ = μ * W)
    (hW0 : W ≠ 0) (hμ' : μ′ = 0) (hβ' : β′ = 0) (hβ : β ≠ 0)
    (hμn : ∀ n : ℕ, n ≠ 0 → (n : L) * μ ≠ 0) :
    ∀ j : ℕ, HasElementaryIntegral (W ^ j / (W + β)) := by
  have hμ : μ ≠ 0 := by have := hμn 1 one_ne_zero; simpa using this
  have hWβ : W + β ≠ 0 := by
    intro h0
    have h1 : W′ = 0 := by
      rw [show W = -β by linear_combination h0, map_neg, hβ', neg_zero]
    rw [hW] at h1
    exact mul_ne_zero hμ hW0 h1
  have hinvc : ∀ c : L, c′ = 0 → (c⁻¹)′ = 0 := fun c hc ↦ by
    rw [Derivation.leibniz_inv, hc, smul_zero]
  have hpow : ∀ n : ℕ, HasElementaryIntegral (W ^ n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := hasElementaryIntegral_of_deriv x
      rwa [hx, ← pow_zero W] at this
    · have hc : ((n : L) * μ)′ = 0 := by
        rw [Derivation.leibniz, hμ', Derivation.map_natCast]; simp
      have := hasElementaryIntegral_of_deriv (((n : L) * μ)⁻¹ * W ^ n)
      rw [Derivation.leibniz, hinvc _ hc, Tower.deriv_pow_exp W μ hW n, smul_zero, add_zero,
        smul_eq_mul] at this
      convert this using 1
      have hn' : (n : L) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp [hμn n hn.ne', hn', hμ]
  intro j
  induction j with
  | zero =>
    have h1 := hasElementaryIntegral_of_deriv (β⁻¹ * x)
    have h2 := (hasElementaryIntegral_logDeriv (W + β) hWβ).const_mul (β * μ)⁻¹
      (hinvc _ (by rw [Derivation.leibniz, hμ', hβ']; simp))
    have := h1.sub h2
    convert this using 1
    rw [Derivation.leibniz, hinvc _ hβ', hx]
    simp only [logDeriv]
    rw [map_add, hW, hβ']
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
    field_simp
    ring
  | succ j ih =>
    have := (hpow j).sub (ih.const_mul β hβ')
    convert this using 1
    field_simp
    ring

/-- **The constant residue**: `κ t₁ⁱ t₂ʲ / (t₂ + β t₁ᵏ)` with `i + kj = k` is `κ Wʲ/(W + β)`,
`W = t₂/t₁ᵏ`, and has an elementary integral. -/
theorem hasElementaryIntegral_linRes (x t₁ t₂ l₁ l₂ : L) (hl₁ : l₁′ = 0) (hl₂ : l₂′ = 0)
    (hind : ∀ u v : ℚ, (u : L) * l₁ + (v : L) * l₂ = 0 → u = 0 ∧ v = 0)
    (hx : x′ = 1) (ht₁ : t₁′ = l₁ * t₁) (h₁ : t₁ ≠ 0) (ht₂ : t₂′ = l₂ * t₂) (h₂ : t₂ ≠ 0)
    (κ β : ℚ) (hβ : β ≠ 0) (i j k : ℕ) (hik : i + k * j = k) :
    HasElementaryIntegral ((κ : L) * t₁ ^ i * t₂ ^ j / (t₂ + (β : L) * t₁ ^ k)) := by
  set W : L := t₂ / t₁ ^ k with hWd
  set μ : L := l₂ - k * l₁ with hμd
  have hk0 : t₁ ^ k ≠ 0 := pow_ne_zero _ h₁
  have hW0 : W ≠ 0 := div_ne_zero h₂ hk0
  have hW : W′ = μ * W := by
    rw [hWd, Derivation.leibniz_div, ht₂, Tower.deriv_pow_exp t₁ l₁ ht₁ k]
    simp only [smul_eq_mul, hμd]
    field_simp
  have hμ' : μ′ = 0 := by
    rw [hμd, map_sub, hl₂, Derivation.leibniz, hl₁, Derivation.map_natCast]; simp
  have hμn : ∀ n : ℕ, n ≠ 0 → (n : L) * μ ≠ 0 := fun n hn h0 ↦ by
    have := (hind (-(n * k : ℚ)) n (by push_cast; rw [hμd] at h0; linear_combination h0)).2
    exact hn (by exact_mod_cast this)
  have hβ' : ((β : ℚ) : L)′ = 0 := Tower.deriv_ratCast_T β
  have key := (hasElementaryIntegral_pow_div x W μ (β : L) hx hW hW0 hμ' hβ'
    (by exact_mod_cast hβ) hμn j).const_mul (κ : L) (Tower.deriv_ratCast_T κ)
  have hWβ : W + (β : L) ≠ 0 := by
    intro h0
    have h1 : W′ = 0 := by
      rw [show W = -(β : L) by linear_combination h0, map_neg, hβ', neg_zero]
    rw [hW] at h1
    exact mul_ne_zero (by have := hμn 1 one_ne_zero; simpa using this) hW0 h1
  have hden : t₂ + (β : L) * t₁ ^ k ≠ 0 := by
    intro h0
    apply hWβ
    rw [hWd, div_add' _ _ _ hk0, h0, zero_div]
  convert key using 1
  rw [hWd, div_pow, ← pow_mul]
  have e1 : t₁ ^ k = t₁ ^ i * t₁ ^ (k * j) := by rw [← pow_add, hik]
  field_simp
  rw [e1]
  ring

end Elem

/-! ### Correctness -/

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential E]
  [Differential Kc] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`logLinTop` is correct**: `P`, `Q` exponentials with constant, `ℚ`-independent logarithmic
derivatives, the field generated by `x`, `P`, `Q` and constants. -/
theorem logLinTop_spec (P Q e : UE) (ans : Bool) (h : logLinTop P Q e = some ans)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (lP lQ : E) (hlP : lP′ = 0) (hlQ : lQ′ = 0)
    (hind : ∀ u v : ℚ, (u : E) * lP + (v : E) * lQ = 0 → u = 0 ∧ v = 0)
    (hP : (ρ P)′ = lP * ρ P) (hP0 : ρ P ≠ 0) (hQ : (ρ Q)′ = lQ * ρ Q) (hQ0 : ρ Q ≠ 0)
    (gen : ∀ z : E, z ∈ Subfield.closure (({x, ρ P, ρ Q} : Set E) ∪ {c : E | c′ = 0})) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold logLinTop at h
  split at h
  · rename_i κ i j s hfr
    split at h
    · rename_i κ₁ β k hden
      obtain ⟨hκ₁, hβ, hs⟩ := val_linDen x ρ P Q s κ₁ β k hden
      have hv : val x ρ e = ((κ / κ₁ : ℚ) : E) * ρ P ^ i * ρ Q ^ j /
          (ρ Q + (β : E) * ρ P ^ k) := by
        rw [val_fracAB x ρ P Q e (κ, i, j) s hfr, hs]
        have : (κ₁ : E) ≠ 0 := by exact_mod_cast hκ₁
        push_cast
        field_simp
      rw [hv]
      split_ifs at h with hc
      · cases h
        simp only [Bool.false_eq_true, false_iff]
        exact Tower.not_hasElementaryIntegral_linRes x (ρ P) (ρ Q) lP lQ hlP hlQ hind hx hP hP0
          hQ hQ0 gen _ β (div_ne_zero hc.1 hκ₁) hβ i j k hc.2
      · cases h
        simp only [true_iff]
        by_cases hκ : κ = 0
        · rw [hκ, zero_div, Rat.cast_zero, zero_mul, zero_mul, zero_div]
          have := hasElementaryIntegral_of_deriv (0 : E)
          rwa [map_zero] at this
        · have hik : i + k * j = k := by
            have : (i : ℤ) + k * j = k := by
              by_contra h'
              exact hc ⟨hκ, h'⟩
            exact_mod_cast this
          exact hasElementaryIntegral_linRes x (ρ P) (ρ Q) lP lQ hlP hlQ hind hx hP hP0 hQ hQ0
            _ β hβ i j k hik
    · cases h
  · cases h

set_option maxHeartbeats 1600000 in
/-- **`logLinRun` is correct under `LogLin`.** -/
theorem logLinRun_spec (q₁ : UE) (c : ℚ) (q₂ : UE) (d : ℚ) (e : UE) (ans : Bool)
    (h : logLinRun q₁ c q₂ d e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hL : LogLin ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold logLinRun at h
  split at h
  · rename_i p₁ p₂ hp₁ hp₂
    split at h
    · rename_i m₁ m₂ hm₁ hm₂
      split_ifs at h with hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨hI, hN⟩ := hchk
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
      have hchk' := hI
      simp only [mulIndepChk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk'
      have hc0 : (0 : ℚ) < c := Rat.num_pos.mp (by omega)
      have hd0 : (0 : ℚ) < d := Rat.num_pos.mp (by omega)
      have hτA := hR.2.1 _ hmA
      have hτB := hR.2.1 _ hmB
      have hq₁' : (val x ρ q₁)′ = (m₁ : E) := by
        rw [deriv_polyOf x hx ρ q₁ p₁ hp₁, hm₁, aeval_short x _ (by simp)]; rfl
      have hq₂' : (val x ρ q₂)′ = (m₂ : E) := by
        rw [deriv_polyOf x hx ρ q₂ p₂ hp₂, hm₂, aeval_short x _ (by simp)]; rfl
      have hm₁0 : m₁ ≠ 0 := by
        intro h0
        have := CPoly.trim_trim (CPoly.deriv p₁)
        rw [hm₁, h0] at this
        simp [CPoly.trim] at this
      have hm₂0 : m₂ ≠ 0 := by
        intro h0
        have := CPoly.trim_trim (CPoly.deriv p₂)
        rw [hm₂, h0] at this
        simp [CPoly.trim] at this
      have hA' : (ρ A)′ = ((m₁ : E) * Lc) * ρ A := by
        rw [hτA.1]
        simp only [UE.val]
        rw [Derivation.leibniz, hlc', hq₁']
        simp only [smul_zero, zero_add, smul_eq_mul, hLc]
        ring
      have hB' : (ρ B)′ = ((m₂ : E) * Ld) * ρ B := by
        rw [hτB.1]
        simp only [UE.val]
        rw [Derivation.leibniz, hld', hq₂']
        simp only [smul_zero, zero_add, smul_eq_mul, hLd]
        ring
      have hl₁ : ((m₁ : E) * Lc)′ = 0 := by
        rw [Derivation.leibniz, hlc', Tower.deriv_ratCast_T]; simp
      have hl₂ : ((m₂ : E) * Ld)′ = 0 := by
        rw [Derivation.leibniz, hld', Tower.deriv_ratCast_T]; simp
      have hind : ∀ u v : ℚ, (u : E) * ((m₁ : E) * Lc) + (v : E) * ((m₂ : E) * Ld) = 0 →
          u = 0 ∧ v = 0 := fun u v huv ↦ by
        have := logLin_two hL hmc hmd hc0 hd0 (mulIndep_of_chk hI) (u * m₁) (v * m₂) (by
          push_cast; linear_combination huv)
        exact ⟨(mul_eq_zero.mp this.1).resolve_right hm₁0,
          (mul_eq_zero.mp this.2).resolve_right hm₂0⟩
      have hind' : ∀ u v : ℚ, (u : E) * ((m₂ : E) * Ld) + (v : E) * ((m₁ : E) * Lc) = 0 →
          u = 0 ∧ v = 0 := fun u v huv ↦ (hind v u (by linear_combination huv)).symm
      -- generation
      have gen : ∀ z : E, z ∈ Subfield.closure (({x, ρ A, ρ B} : Set E) ∪ {c : E | c′ = 0}) := by
        intro z
        have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
            insert x (ρ '' {s | s ∈ e.nodes})) := hG z
        refine Subfield.closure_le.mpr ?_ hz
        rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
        · exact Subfield.subset_closure (Or.inr (by
            simp only [Set.mem_setOf_eq]; rw [deriv_algebraMap, hC, map_zero]))
        · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
        · have hs' := hsub s hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
          rcases hs' with rfl | rfl | rfl | rfl
          · exact Subfield.subset_closure (Or.inr hlc')
          · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
          · exact Subfield.subset_closure (Or.inr hld')
          · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inr rfl)))
      have gen' : ∀ z : E, z ∈ Subfield.closure (({x, ρ B, ρ A} : Set E) ∪ {c : E | c′ = 0}) := by
        intro z
        have e1 : ({x, ρ B, ρ A} : Set E) = {x, ρ A, ρ B} := by
          ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [e1]
        exact gen z
      rcases h1 : logLinTop A B e with _ | b
      · rw [h1] at h
        exact logLinTop_spec B A e ans h x ρ hx _ _ hl₂ hl₁ hind' hB' hτB.2 hA' hτA.2 gen'
      · rw [h1] at h
        cases h
        exact logLinTop_spec A B e _ h1 x ρ hx _ _ hl₁ hl₂ hind hA' hτA.2 hB' hτB.2 gen
    · cases h
  · cases h

/-- **`logLinDecide` is correct under `LogLin`** (no transcendence hypothesis). -/
theorem logLinDecide_spec (e : UE) (ans : Bool) (h : logLinDecide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hL : LogLin ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold logLinDecide at h
  split at h
  · split at h
    · exact logLinRun_spec _ _ _ _ e ans h hC x ρ hx hR hL hG
    · cases h
  · cases h

end Spec

end Uni
