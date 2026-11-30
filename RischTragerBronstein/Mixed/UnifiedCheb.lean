import RischTragerBronstein.Mixed.UnifiedMobRad

/-!
# Chebyshev binomials `c x^M y^R`, `y^q = a + b xⁿ`: the variable `u = xⁿ`

An integrand `c x^M y^R` (`M, R ∈ ℤ`) with one radical `y = root(a₀, q)`, `a₀ = a + b xⁿ`
(`n ≥ 2`, `a, b ≠ 0`): with `u = xⁿ` and the derivation `D = d/dx / (n xⁿ⁻¹)` (`D u = 1`), the
integrand becomes `(c/n) x^K y^R`, `K = M + 1 − n`, which lies in the field generated over
`ℚ(u)` by one or two radicals with rational branch points (`0`, `−a/b`, `∞`), and `x` is a root
of `u` over that field (`subG_spec`: the decision there is the decision in the whole field;
`hasElementaryIntegral_rescale_iff`: the derivation rescaled). With `K/n = α`, `R/q = β`
(Chebyshev's exponents):

* `α ∈ ℤ`: one radical `w = y = root(a + b u, q)`, the integrand `(c/n) u^α (a + bu)^L w^j`;
* `α + β ∈ ℤ`: one radical `w = y/x^(n/q) = root((a + b u)/u, q)`;
* otherwise two radicals `v = x^(n/d₁) = root(u, d₁)`, `w = y = root(a + bu, q)`, and the
  integrand `(c/n) u^L₁ (a + bu)^L₂ vⁱ wʲ`; the integer shifts of `L₁`, `L₂` do not change the
  elementary integrability (`cheb_shift`: `(u^(s+1) (a+bu)^(t+1) vⁱ wʲ)′` is a combination of the
  two neighbours with nonzero coefficients, the exponents not being integers), so `vⁱ wʲ` with
  `0 < i < d₁`, `0 < j < q` is decided instead.

In the first two cases the radical is a radical of a Möbius transformation of `u`
(`uDecideMob`: rational after the substitution, elementary); in the third `chainU` decides
`vⁱ wʲ` (two radicals of degree-one radicands, of coprime orders). The plan is computed by
`chebPlan` (no part of the theorem); `chebOK` checks the identities the proof uses.
`chebG_spec`: for any decision function `D` correct in the shape of `uDecideS_spec`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Biquad

/-! ### The monomial reading -/

/-- `e = c · x^M · y^R`, `y` the node `r` (products, inverses, negations of `x`, constants and
`r`). -/
def chebMono (r : UE) : UE → Option (ℚ × ℤ × ℤ)
  | .x => some (1, 1, 0)
  | .cst q => some (q, 0, 0)
  | .add _ _ => none
  | .mul a b =>
    match chebMono r a, chebMono r b with
    | some (c₁, m₁, k₁), some (c₂, m₂, k₂) => some (c₁ * c₂, m₁ + m₂, k₁ + k₂)
    | _, _ => none
  | .neg a =>
    match chebMono r a with
    | some (c, m, k) => some (-c, m, k)
    | none => none
  | .inv a =>
    match chebMono r a with
    | some (c, m, k) => some (c⁻¹, -m, -k)
    | none => none
  | .root n a => if UE.root n a = r then some (1, 0, 1) else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

lemma chebMono_val {E : Type*} [Field E] [CharZero E] (r : UE) (x : E) (ρ : UE → E) (hx : x ≠ 0)
    (hy : ρ r ≠ 0) : ∀ (e : UE) (c : ℚ) (m k : ℤ), chebMono r e = some (c, m, k) →
    UE.val x ρ e = (c : E) * x ^ m * ρ r ^ k
  | .x, c, m, k, h => by
    simp only [chebMono, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [UE.val]
  | .cst q, c, m, k, h => by
    simp only [chebMono, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [UE.val]
  | .add _ _, c, m, k, h => by simp [chebMono] at h
  | .mul a b, c, m, k, h => by
    rcases ha : chebMono r a with _ | ⟨c₁, m₁, k₁⟩ <;>
      rcases hb : chebMono r b with _ | ⟨c₂, m₂, k₂⟩ <;> simp [chebMono, ha, hb] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [UE.val, chebMono_val r x ρ hx hy a _ _ _ ha, chebMono_val r x ρ hx hy b _ _ _ hb,
      zpow_add₀ hx, zpow_add₀ hy, Rat.cast_mul]
    ring
  | .neg a, c, m, k, h => by
    rcases ha : chebMono r a with _ | ⟨c₁, m₁, k₁⟩ <;> simp [chebMono, ha] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [UE.val, chebMono_val r x ρ hx hy a _ _ _ ha]
    push_cast
    ring
  | .inv a, c, m, k, h => by
    rcases ha : chebMono r a with _ | ⟨c₁, m₁, k₁⟩ <;> simp [chebMono, ha] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [UE.val, chebMono_val r x ρ hx hy a _ _ _ ha, mul_inv, mul_inv, zpow_neg, zpow_neg,
      Rat.cast_inv]
  | .root n a, c, m, k, h => by
    by_cases hr : UE.root n a = r
    · simp only [chebMono, if_pos hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [UE.val, hr]
    · simp [chebMono, hr] at h
  | .exp _, c, m, k, h => by simp [chebMono] at h
  | .log _, c, m, k, h => by simp [chebMono] at h
  | .atan _, c, m, k, h => by simp [chebMono] at h

/-! ### The binomial radicand -/

universe v

/-- The binomial `a + b xⁿ` of a radicand (`n ≥ 2`, `a, b ≠ 0`; a constant denominator
divided out): `(a, b, n)`. -/
def binOf (a₀ : UE) : Option (ℚ × ℚ × ℕ) :=
  match ratOf a₀ with
  | some ND =>
    let N := trim ND.1
    let D := trim ND.2
    let n := N.length - 1
    let a := N.headD 0
    let b := N.getLastD 0
    let d := D.headD 0
    if D = [d] ∧ d ≠ 0 ∧ 2 ≤ n ∧ a ≠ 0 ∧ b ≠ 0 ∧ isZero ND.1 = false ∧
        N = a :: (List.replicate (n - 1) 0 ++ [b]) then
      some (a / d, b / d, n)
    else none
  | none => none

lemma cheb_P_cons_C {E : Type*} [Field E] [CharZero E] (x : E) (c : ℚ) (l : CPoly ℚ) :
    P x (c :: l) = (c : E) + x * P x l := by
  simp [P, toPoly_cons]

lemma cheb_P_binom {E : Type*} [Field E] [CharZero E] (x : E) (a b : ℚ) (n : ℕ) (hn : 1 ≤ n) :
    P x (a :: (List.replicate (n - 1) 0 ++ [b])) = (a : E) + b * x ^ n := by
  rw [cheb_P_cons_C, P_append, P_replicate_zero, P_cst, List.length_replicate]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, zero_add, pow_succ]
  ring

lemma binOf_val {Kc E : Type v} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x : E) (hx : x′ = 1) (ρ : UE → E) (a₀ : UE) (a b : ℚ) (n : ℕ)
    (h : binOf a₀ = some (a, b, n)) :
    UE.val x ρ a₀ = (a : E) + b * x ^ n ∧ UE.val x ρ a₀ ≠ 0 ∧ 2 ≤ n ∧ a ≠ 0 ∧ b ≠ 0 := by
  have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦
    Curves.MT.Front.P_ne_zero hC x hx q hq
  unfold binOf at h
  rcases hND : ratOf a₀ with _ | ND
  · rw [hND] at h; cases h
  rw [hND] at h
  dsimp only at h
  split_ifs at h with hc
  obtain ⟨hD, hd, hn, ha, hb, hz, hN⟩ := hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hv := ratOf_val x ρ hP a₀ ND hND
  have hD0 := hP _ (ratOf_den a₀ ND hND)
  have hN0 := hP _ hz
  have h1 : P x ND.1 = (((trim ND.1).headD 0 : ℚ) : E) +
      (((trim ND.1).getLastD 0 : ℚ) : E) * x ^ ((trim ND.1).length - 1) := by
    have e1 : P x ND.1 = P x (trim ND.1) := by simp only [P, toPoly_trim]
    rw [e1]
    conv_lhs => rw [hN]
    exact cheb_P_binom x _ _ ((trim ND.1).length - 1) (by omega)
  have h2 : P x ND.2 = (((trim ND.2).headD 0 : ℚ) : E) := by
    have e2 : P x ND.2 = P x (trim ND.2) := by simp only [P, toPoly_trim]
    rw [e2]
    conv_lhs => rw [hD]
    exact P_cst x _
  have hdE : (((trim ND.2).headD 0 : ℚ) : E) ≠ 0 := by exact_mod_cast hd
  refine ⟨?_, ?_, hn, ?_, ?_⟩
  · rw [hv, h1, h2]
    push_cast
    field_simp
  · rw [hv]
    exact div_ne_zero hN0 hD0
  · exact div_ne_zero ha hd
  · exact div_ne_zero hb hd

/-! ### Integer powers as expressions -/

/-- `tᶻ`, `z ∈ ℤ`. -/
def zpU (t : UE) (z : ℤ) : UE := if 0 ≤ z then pw t z.toNat else .inv (pw t (-z).toNat)

lemma zpU_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (t : UE) (z : ℤ) :
    UE.val x ρ (zpU t z) = UE.val x ρ t ^ z := by
  unfold zpU
  split_ifs with hz
  · rw [val_pw, ← zpow_natCast, Int.toNat_of_nonneg hz]
  · rw [UE.val, val_pw, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg, neg_neg]

lemma cheb_pw_nodes_sub (t : UE) : ∀ k : ℕ, ∀ s ∈ (pw t k).nodes, s ∈ t.nodes
  | 0 => by simp [pw, UE.nodes]
  | k + 1 => by
    intro s hs
    simp only [pw, UE.nodes, List.mem_append] at hs
    rcases hs with hs | hs
    · exact cheb_pw_nodes_sub t k s hs
    · exact hs

lemma cheb_zpU_nodes_sub (t : UE) (z : ℤ) : ∀ s ∈ (zpU t z).nodes, s ∈ t.nodes := by
  unfold zpU
  split_ifs
  · exact cheb_pw_nodes_sub t _
  · intro s hs
    simp only [UE.nodes] at hs
    exact cheb_pw_nodes_sub t _ s hs

/-- The radicand `u^A · B^C` (the three shapes of the reading written directly). -/
def radU (B : UE) (A C : ℤ) : UE :=
  if A = 1 ∧ C = 0 then .x
  else if A = 0 ∧ C = 1 then B
  else if A = -1 ∧ C = 1 then .mul B (.inv .x)
  else .mul (zpU .x A) (zpU B C)

lemma radU_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (B : UE) (A C : ℤ) :
    UE.val x ρ (radU B A C) = x ^ A * UE.val x ρ B ^ C := by
  unfold radU
  split_ifs with h1 h2 h3
  · obtain ⟨rfl, rfl⟩ := h1; simp [UE.val]
  · obtain ⟨rfl, rfl⟩ := h2; simp
  · obtain ⟨rfl, rfl⟩ := h3; simp [UE.val, mul_comm]
  · simp only [UE.val, zpU_val]

/-! ### The plan -/

/-- The data of the reading: the radical `r = root(a₀, q)`, `a₀ = a + b xⁿ`, the integrand
`c x^M y^R`; the node `W = root(u^A (a + bu)^C, d)` with the value `x^g y`, the power `j`;
when `two`, the node `V = root(u, d₁)` with the value `x^g₁`, the power `i`; the powers
`L₁`, `L₂` of `u` and `a + bu`. -/
structure ChebPlan where
  q : ℕ
  a₀ : UE
  a : ℚ
  b : ℚ
  n : ℕ
  c : ℚ
  M : ℤ
  R : ℤ
  two : Bool
  d : ℕ
  A : ℤ
  C : ℤ
  g : ℤ
  j : ℕ
  d₁ : ℕ
  g₁ : ℕ
  i : ℕ
  L₁ : ℤ
  L₂ : ℤ

namespace ChebPlan

/-- `a + b u`. -/
def B (p : ChebPlan) : UE := .add (.cst p.a) (.mul (.cst p.b) .x)

/-- The node `root(u^A (a + bu)^C, d)`. -/
def W (p : ChebPlan) : UE := .root p.d (radU p.B p.A p.C)

/-- The node `root(u, d₁)`. -/
def V (p : ChebPlan) : UE := .root p.d₁ .x

/-- The radical of the integrand. -/
def r (p : ChebPlan) : UE := .root p.q p.a₀

/-- The expression in `u` handed to the decision: `(c/n) u^L₁ (a + bu)^L₂ Wʲ` with one node,
`Vⁱ Wʲ` with two. -/
def target (p : ChebPlan) : UE :=
  bif p.two then .mul (pw p.V p.i) (pw p.W p.j)
  else .mul (.cst (p.c / p.n)) (.mul (zpU .x p.L₁) (.mul (zpU p.B p.L₂) (pw p.W p.j)))

end ChebPlan

/-- **The plan** (no part of the theorem: `chebOK` checks it). -/
def chebPlan (e : UE) : Option ChebPlan :=
  match e.nodes.eraseDups with
  | [.root q a₀] =>
    match binOf a₀, chebMono (.root q a₀) e with
    | some (a, b, n), some (c, M, R) =>
      let K : ℤ := M + 1 - n
      let nZ : ℤ := n
      let qZ : ℤ := q
      let j : ℕ := (R % qZ).toNat
      let L₂ : ℤ := (R - j) / qZ
      if K % nZ = 0 then
        some ⟨q, a₀, a, b, n, c, M, R, false, q, 0, 1, 0, j, 1, 0, 0, K / nZ, L₂⟩
      else if (K * qZ + R * nZ) % (nZ * qZ) = 0 ∧ n % q = 0 then
        let g : ℤ := -((n / q : ℕ) : ℤ)
        some ⟨q, a₀, a, b, n, c, M, R, false, q, -1, 1, g, j, 1, 0, 0, (K - g * j) / nZ, L₂⟩
      else
        let g₀ : ℕ := Nat.gcd K.natAbs n
        let d₁ : ℕ := n / g₀
        let i : ℕ := ((K / (g₀ : ℤ)) % (d₁ : ℤ)).toNat
        if Nat.gcd d₁ q = 1 then
          some ⟨q, a₀, a, b, n, c, M, R, true, q, 0, 1, 0, j, d₁, g₀, i,
            (K - (g₀ : ℤ) * i) / nZ, L₂⟩
        else none
    | _, _ => none
  | _ => none

/-- The checks common to the shapes. -/
def chebOK1 (e : UE) (p : ChebPlan) : Bool :=
  decide (p.r ∈ e.nodes) && e.nodes.all (fun s ↦ decide (s = p.r)) &&
  decide (chebMono p.r e = some (p.c, p.M, p.R)) && decide (binOf p.a₀ = some (p.a, p.b, p.n)) &&
  decide (0 < p.q) && decide (0 < p.d) && decide (p.c ≠ 0) &&
  decide ((p.n : ℤ) * p.L₁ + p.g * p.j + (p.g₁ : ℤ) * p.i = p.M + 1 - p.n) &&
  decide ((p.q : ℤ) * p.L₂ + p.j = p.R) &&
  decide (p.g * p.d = p.n * p.A) && decide ((p.d : ℤ) = p.q * p.C) &&
  decide (p.W ∈ p.target.nodes) &&
  p.target.nodes.all (fun s ↦ decide (s = p.W) || (p.two && decide (s = p.V))) &&
  decide (p.W ≠ p.V) && rootsPos p.target

/-- The checks of the shape with two nodes (`V = root(u, d₁)`, `W = root(a + bu, q)`, the
exponents `i/d₁`, `j/q`, `i/d₁ + j/q` not integers), or `i = 0` with one node. -/
def chebOK2 (p : ChebPlan) : Bool :=
  bif p.two then
    decide (0 < p.d₁) && decide (p.d₁ * p.g₁ = p.n) && decide (p.A = 0) && decide (p.C = 1) &&
    decide (p.g = 0) && decide (p.d = p.q) && decide (((p.i : ℚ) / p.d₁).den ≠ 1) &&
    decide (((p.j : ℚ) / p.q).den ≠ 1) && decide (((p.i : ℚ) / p.d₁ + (p.j : ℚ) / p.q).den ≠ 1)
  else decide (p.i = 0)

/-- **The decision in `u = xⁿ`** of a Chebyshev binomial, by a decision function `D`. -/
def chebG (D : UE → Option Bool) (e : UE) : Option Bool :=
  match chebPlan e with
  | some p => if chebOK1 e p && chebOK2 p then D p.target else none
  | none => none

/-! ### The shift of the exponents -/

section Shift

variable {F : Type*} [Field F] [CharZero F] [Differential F]

lemma cheb_deriv_ratCast_F (q : ℚ) : ((q : F))′ = 0 := by
  have hd : ((q.den : ℤ) : F) ≠ 0 := by exact_mod_cast q.den_nz
  have e : (q : F) * ((q.den : ℤ) : F) = ((q.num : ℤ) : F) := by
    rw [← Rat.cast_intCast, ← Rat.cast_intCast, ← Rat.cast_mul]
    exact_mod_cast Rat.mul_den_eq_num q
  have := congrArg (fun z : F ↦ z′) e
  simp only [Derivation.leibniz, Derivation.map_intCast, smul_eq_mul, mul_zero, zero_add] at this
  exact (mul_eq_zero.mp this).resolve_left hd

lemma cheb_logDeriv_zpow_F (a : F) (ha : a ≠ 0) (n : ℤ) : logDeriv (a ^ n) = n * logDeriv a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, logDeriv_pow]; simp
  · rw [zpow_neg, zpow_natCast, ← one_div, logDeriv_div _ _ one_ne_zero (pow_ne_zero _ ha),
      logDeriv_one, logDeriv_pow]
    simp

lemma cheb_not_int_of_den {r : ℚ} (h : r.den ≠ 1) (k : ℤ) : (k : ℚ) ≠ r := by
  rintro rfl
  simp at h

lemma cheb_hei_iff_of_eq_smul_add {f g h : F} (p : ℚ) (hp : p ≠ 0) (hf : f = (p : F) * g + h′) :
    HasElementaryIntegral f ↔ HasElementaryIntegral g := by
  have hp' : (p : F) ≠ 0 := by exact_mod_cast hp
  constructor
  · intro hi
    have h1 := (hi.sub (hasElementaryIntegral_of_deriv h)).const_mul ((p⁻¹ : ℚ) : F)
      (cheb_deriv_ratCast_F _)
    have heq : g = ((p⁻¹ : ℚ) : F) * (f - h′) := by
      rw [hf]; push_cast; field_simp; ring
    rw [heq]
    exact h1
  · intro hi
    rw [hf]
    exact (hi.const_mul _ (cheb_deriv_ratCast_F p)).add (hasElementaryIntegral_of_deriv h)

lemma cheb_hei_const_mul_iff (r : ℚ) (hr : r ≠ 0) (f : F) :
    HasElementaryIntegral ((r : F) * f) ↔ HasElementaryIntegral f :=
  cheb_hei_iff_of_eq_smul_add (h := (0 : F)) r hr (by simp)

/-- **The shifts of Chebyshev's exponents**: with `u′ = 1`, `v₁^d₁ = u`, `v₂^d₂ = a + bu`
(`a, b ≠ 0`) and `i/d₁`, `j/d₂`, `i/d₁ + j/d₂` not integers, `u^s (a + bu)^t v₁ⁱ v₂ʲ` has an
elementary integral iff `v₁ⁱ v₂ʲ` has. -/
theorem cheb_shift (u v₁ v₂ : F) (a b : ℚ) (d₁ d₂ i j : ℕ) (hu : u′ = 1) (hu0 : u ≠ 0)
    (hB0 : (a : F) + b * u ≠ 0) (h₁ : v₁ ^ d₁ = u) (h₂ : v₂ ^ d₂ = (a : F) + b * u)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (ha : a ≠ 0) (hb : b ≠ 0)
    (hα : ∀ k : ℤ, (k : ℚ) ≠ i / d₁) (hβ : ∀ k : ℤ, (k : ℚ) ≠ j / d₂)
    (hαβ : ∀ k : ℤ, (k : ℚ) ≠ i / d₁ + j / d₂) (s t : ℤ) :
    HasElementaryIntegral (u ^ s * ((a : F) + b * u) ^ t * (v₁ ^ i * v₂ ^ j)) ↔
      HasElementaryIntegral (v₁ ^ i * v₂ ^ j) := by
  obtain ⟨B, hBdef⟩ : ∃ B : F, B = (a : F) + b * u := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : F, g = v₁ ^ i * v₂ ^ j := ⟨_, rfl⟩
  rw [← hBdef] at hB0 h₂ ⊢
  rw [← hgdef]
  have hv₁ : v₁ ≠ 0 := by
    rintro rfl; rw [zero_pow hd₁.ne'] at h₁; exact hu0 h₁.symm
  have hv₂ : v₂ ≠ 0 := by
    rintro rfl; rw [zero_pow hd₂.ne'] at h₂; exact hB0 h₂.symm
  have hg0 : g ≠ 0 := by rw [hgdef]; exact mul_ne_zero (pow_ne_zero _ hv₁) (pow_ne_zero _ hv₂)
  have hB' : B′ = (b : F) := by
    rw [hBdef, map_add, cheb_deriv_ratCast_F, zero_add, Derivation.leibniz, cheb_deriv_ratCast_F, hu]
    simp
  have hlu : logDeriv u = 1 / u := by simp [logDeriv, hu]
  have hlB : logDeriv B = b / B := by simp [logDeriv, hB']
  have hd₁F : (d₁ : F) ≠ 0 := by exact_mod_cast hd₁.ne'
  have hd₂F : (d₂ : F) ≠ 0 := by exact_mod_cast hd₂.ne'
  have hl₁ : logDeriv v₁ = 1 / ((d₁ : F) * u) := by
    have e := congrArg logDeriv h₁
    rw [logDeriv_pow, hlu] at e
    field_simp at e ⊢
    linear_combination e
  have hl₂ : logDeriv v₂ = b / ((d₂ : F) * B) := by
    have e := congrArg logDeriv h₂
    rw [logDeriv_pow, hlB] at e
    field_simp at e ⊢
    linear_combination e
  have hlg : logDeriv g = (i : F) / ((d₁ : F) * u) + (j : F) * b / ((d₂ : F) * B) := by
    rw [hgdef, logDeriv_mul _ _ (pow_ne_zero _ hv₁) (pow_ne_zero _ hv₂), logDeriv_pow,
      logDeriv_pow, hl₁, hl₂]
    ring
  -- `f s t = u^s B^t g`
  have hf0 : ∀ s t : ℤ, u ^ s * B ^ t * g ≠ 0 := fun s t ↦
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hu0) (zpow_ne_zero _ hB0)) hg0
  have hlf : ∀ s t : ℤ, logDeriv (u ^ s * B ^ t * g) = s / u + t * b / B + logDeriv g := by
    intro s t
    rw [logDeriv_mul _ _ (mul_ne_zero (zpow_ne_zero _ hu0) (zpow_ne_zero _ hB0)) hg0,
      logDeriv_mul _ _ (zpow_ne_zero _ hu0) (zpow_ne_zero _ hB0), cheb_logDeriv_zpow_F _ hu0,
      cheb_logDeriv_zpow_F _ hB0, hlu, hlB]
    ring
  have hder : ∀ s t : ℤ, (u ^ (s + 1) * B ^ (t + 1) * g)′ =
      ((((s : ℚ) + 1 + i / d₁) * a : ℚ) : F) * (u ^ s * B ^ t * g) +
        ((((s : ℚ) + t + 2 + i / d₁ + j / d₂) * b : ℚ) : F) * (u ^ s * u * B ^ t * g) := by
    intro s t
    have h0 := hf0 (s + 1) (t + 1)
    have e1 : (u ^ (s + 1) * B ^ (t + 1) * g)′ =
        (u ^ (s + 1) * B ^ (t + 1) * g) * logDeriv (u ^ (s + 1) * B ^ (t + 1) * g) := by
      unfold logDeriv
      field_simp
    rw [e1, hlf, hlg, zpow_add_one₀ hu0, zpow_add_one₀ hB0]
    push_cast
    field_simp
    rw [hBdef]
    ring
  have hstep_s : ∀ s t : ℤ, HasElementaryIntegral (u ^ s * B ^ t * g) ↔
      HasElementaryIntegral (u ^ (s + 1) * B ^ t * g) := by
    intro s t
    obtain ⟨p, hpd⟩ : ∃ p : ℚ, p = ((s : ℚ) + 1 + i / d₁) * a := ⟨_, rfl⟩
    obtain ⟨P, hPd⟩ : ∃ P : ℚ, P = ((s : ℚ) + t + 2 + i / d₁ + j / d₂) * b := ⟨_, rfl⟩
    have hp : p ≠ 0 := by
      rw [hpd]
      refine mul_ne_zero (fun h0 ↦ hα (-(s + 1)) ?_) ha
      push_cast; linarith
    have hP : P ≠ 0 := by
      rw [hPd]
      refine mul_ne_zero (fun h0 ↦ hαβ (-(s + t + 2)) ?_) hb
      push_cast; linarith
    have hd := hder s t
    rw [← hpd, ← hPd] at hd
    have k1 : ((p⁻¹ : ℚ) : F) * (p : F) = 1 := by
      rw [← Rat.cast_mul, inv_mul_cancel₀ hp, Rat.cast_one]
    have k2 : ((-(P / p) : ℚ) : F) + ((p⁻¹ : ℚ) : F) * (P : F) = 0 := by
      rw [← Rat.cast_mul, ← Rat.cast_add, show -(P / p) + p⁻¹ * P = 0 by field_simp; ring,
        Rat.cast_zero]
    refine cheb_hei_iff_of_eq_smul_add (f := u ^ s * B ^ t * g) (g := u ^ (s + 1) * B ^ t * g)
      (h := ((p⁻¹ : ℚ) : F) * (u ^ (s + 1) * B ^ (t + 1) * g)) (-(P / p))
      (neg_ne_zero.mpr (div_ne_zero hP hp)) ?_
    rw [Derivation.leibniz, cheb_deriv_ratCast_F, smul_zero, add_zero, smul_eq_mul, hd,
      zpow_add_one₀ hu0]
    linear_combination (-(u ^ s * B ^ t * g)) * k1 - (u ^ s * u * B ^ t * g) * k2
  have hstep_t : ∀ s t : ℤ, HasElementaryIntegral (u ^ s * B ^ t * g) ↔
      HasElementaryIntegral (u ^ s * B ^ (t + 1) * g) := by
    intro s t
    obtain ⟨p, hpd⟩ : ∃ p : ℚ, p = ((s : ℚ) + 1 + i / d₁) * a := ⟨_, rfl⟩
    obtain ⟨P, hPd⟩ : ∃ P : ℚ, P = ((s : ℚ) + t + 2 + i / d₁ + j / d₂) * b := ⟨_, rfl⟩
    obtain ⟨Q, hQd⟩ : ∃ Q : ℚ, Q = ((t : ℚ) + 1 + j / d₂) * a * b := ⟨_, rfl⟩
    have hP : P ≠ 0 := by
      rw [hPd]
      refine mul_ne_zero (fun h0 ↦ hαβ (-(s + t + 2)) ?_) hb
      push_cast; linarith
    have hQ : Q ≠ 0 := by
      rw [hQd]
      refine mul_ne_zero (mul_ne_zero (fun h0 ↦ hβ (-(t + 1)) ?_) ha) hb
      push_cast; linarith
    have hd := hder s t
    rw [← hpd, ← hPd] at hd
    have k3 : ((Q / P : ℚ) : F) + ((b / P : ℚ) : F) * (p : F) = (a : F) := by
      have e : Q + b * p = a * P := by rw [hQd, hPd, hpd]; ring
      rw [← Rat.cast_mul, ← Rat.cast_add]
      congr 1
      rw [div_mul_eq_mul_div, ← add_div, e, mul_div_assoc, div_self hP, mul_one]
    have k4 : ((b / P : ℚ) : F) * (P : F) = (b : F) := by
      rw [← Rat.cast_mul, div_mul_cancel₀ _ hP]
    refine (cheb_hei_iff_of_eq_smul_add (f := u ^ s * B ^ (t + 1) * g) (g := u ^ s * B ^ t * g)
      (h := ((b / P : ℚ) : F) * (u ^ (s + 1) * B ^ (t + 1) * g)) (Q / P)
      (div_ne_zero hQ hP) ?_).symm
    rw [Derivation.leibniz, cheb_deriv_ratCast_F, smul_zero, add_zero, smul_eq_mul, hd,
      zpow_add_one₀ hB0]
    linear_combination (u ^ s * B ^ t * g) * hBdef - (u ^ s * B ^ t * g) * k3 -
      (u ^ s * B ^ t * g * u) * k4
  have hs : ∀ t s : ℤ, HasElementaryIntegral (u ^ s * B ^ t * g) ↔
      HasElementaryIntegral (u ^ (0 : ℤ) * B ^ t * g) := by
    intro t s
    refine Int.induction_on s Iff.rfl (fun k ih ↦ (hstep_s k t).symm.trans ih) (fun k ih ↦ ?_)
    have h1 := hstep_s (-(k : ℤ) - 1) t
    rw [show -(k : ℤ) - 1 + 1 = -k by ring] at h1
    exact h1.trans ih
  have ht : ∀ t : ℤ, HasElementaryIntegral (u ^ (0 : ℤ) * B ^ t * g) ↔
      HasElementaryIntegral (u ^ (0 : ℤ) * B ^ (0 : ℤ) * g) := by
    intro t
    refine Int.induction_on t Iff.rfl (fun k ih ↦ (hstep_t 0 k).symm.trans ih) (fun k ih ↦ ?_)
    have h1 := hstep_t 0 (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -k by ring] at h1
    exact h1.trans ih
  have h00 : u ^ (0 : ℤ) * B ^ (0 : ℤ) * g = g := by simp
  exact (hs t s).trans ((ht t).trans (by rw [h00]))

end Shift

/-! ### The identity of the values -/

lemma cheb_id {E : Type*} [Field E] [CharZero E] (x y : E) (hx : x ≠ 0) (hy : y ≠ 0)
    (n q g₁ i j : ℕ) (c : ℚ) (M R L₁ L₂ g : ℤ) (hn : 0 < n)
    (hX : (n : ℤ) * L₁ + g * j + (g₁ : ℤ) * i = M + 1 - n) (hY : (q : ℤ) * L₂ + j = R) :
    ((n : E) * x ^ (n - 1))⁻¹ * ((c : E) * x ^ M * y ^ R) =
      ((c / n : ℚ) : E) * ((x ^ n) ^ L₁ * ((y ^ q) ^ L₂ * ((x ^ g₁) ^ i * (x ^ g * y) ^ j))) := by
  have hnE : (n : E) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : ((x ^ n) ^ L₁ : E) = x ^ ((n : ℤ) * L₁) := by rw [← zpow_natCast, ← zpow_mul]
  have e2 : ((y ^ q) ^ L₂ : E) = y ^ ((q : ℤ) * L₂) := by rw [← zpow_natCast, ← zpow_mul]
  have e3 : ((x ^ g₁) ^ i : E) = x ^ ((g₁ : ℤ) * i) := by
    rw [← pow_mul, ← zpow_natCast, Nat.cast_mul]
  have e4 : ((x ^ g * y) ^ j : E) = x ^ (g * j) * y ^ (j : ℤ) := by
    rw [mul_pow, ← zpow_natCast (x ^ g) j, ← zpow_mul, zpow_natCast]
  have e5 : (x ^ (n - 1) : E) = x ^ ((n : ℤ) - 1) := by
    rw [← zpow_natCast]; congr 1; omega
  rw [e1, e2, e3, e4, e5]
  have hM : M = (n : ℤ) * L₁ + g * j + (g₁ : ℤ) * i + ((n : ℤ) - 1) := by omega
  have key : x ^ M = x ^ ((n : ℤ) * L₁) * x ^ ((g₁ : ℤ) * i) * x ^ (g * j) * x ^ ((n : ℤ) - 1) := by
    rw [← zpow_add₀ hx, ← zpow_add₀ hx, ← zpow_add₀ hx, hM]; congr 1; ring
  have keyy : y ^ R = y ^ ((q : ℤ) * L₂) * y ^ (j : ℤ) := by
    rw [← zpow_add₀ hy, ← hY]
  rw [key, keyy]
  have h5 : (x ^ ((n : ℤ) - 1) : E) ≠ 0 := zpow_ne_zero _ hx
  push_cast
  field_simp

/-! ### Correctness -/

set_option maxHeartbeats 6400000 in
-- the reading, the rescaled derivation, the subfield, the shift
/-- **`chebG` is correct** for a decision function `D` correct in the shape of
`uDecideS_spec`. -/
theorem chebG_spec (D : UE → Option Bool) (hD : UOK D)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : chebG D e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold chebG at h
  rcases hp : chebPlan e with _ | p
  · rw [hp] at h; cases h
  rw [hp] at h
  dsimp only at h
  split_ifs at h with hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hok1, hok2⟩ := hok
  simp only [chebOK1, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    at hok1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrmem, hrall⟩, hmono⟩, hbin⟩, hq⟩, hd⟩, hc⟩, hX⟩, hY⟩, hgd⟩, hdq⟩,
    hWmem⟩, hnodes⟩, hWV⟩, hpos⟩ := hok1
  -- the original field
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [Derivation.map_zero] at hx; exact zero_ne_one hx
  obtain ⟨hBv, hB0, hn2, ha, hb⟩ := binOf_val hC x hx ρ p.a₀ p.a p.b p.n hbin
  have hn : 0 < p.n := by omega
  obtain ⟨y, hyd⟩ : ∃ y : E, y = ρ p.r := ⟨_, rfl⟩
  have hyq : y ^ p.q = (p.a : E) + p.b * x ^ p.n := by
    rw [hyd, ← hBv]; exact hR.1 p.q p.a₀ hrmem
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow hq.ne'] at hyq; rw [← hBv] at hyq; exact hB0 hyq.symm
  have he : UE.val x ρ e = (p.c : E) * x ^ p.M * y ^ p.R := by
    rw [hyd]; exact chebMono_val p.r x ρ hx0 (hyd ▸ hy0) e _ _ _ hmono
  -- the rescaled derivation `D = (n xⁿ⁻¹)⁻¹ d/dx`
  obtain ⟨c₀, hc₀d⟩ : ∃ c₀ : E, c₀ = ((p.n : E) * x ^ (p.n - 1))⁻¹ := ⟨_, rfl⟩
  have hnE : (p.n : E) ≠ 0 := by exact_mod_cast hn.ne'
  have hc0 : c₀ ≠ 0 := by
    rw [hc₀d]; exact inv_ne_zero (mul_ne_zero hnE (pow_ne_zero _ hx0))
  have hd' : ∀ z : E, (rescale dE c₀).deriv z = c₀ * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c₀) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c₀) (fun a ↦ by
      change c₀ * dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′)
      rw [show dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE c₀).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ hconst z ((mul_eq_zero.mp (by rw [← hd']; exact hz)).resolve_left hc0)
  obtain ⟨u, hud⟩ : ∃ u : E, u = x ^ p.n := ⟨_, rfl⟩
  have hu1 : (rescale dE c₀).deriv u = 1 := by
    rw [hd', hud, Derivation.leibniz_pow, hx, hc₀d, nsmul_eq_mul, smul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (mul_ne_zero hnE (pow_ne_zero _ hx0))
  have hu0 : u ≠ 0 := by rw [hud]; exact pow_ne_zero _ hx0
  -- the values of the new nodes
  obtain ⟨vW, hvW⟩ : ∃ v : E, v = x ^ p.g * y := ⟨_, rfl⟩
  obtain ⟨vV, hvV⟩ : ∃ v : E, v = x ^ p.g₁ := ⟨_, rfl⟩
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E,
      ρ' = fun t ↦ if t = p.W then vW else if t = p.V then vV else 0 := ⟨_, rfl⟩
  have hρW : ρ' p.W = vW := by rw [hρ']; simp
  have hρV : ρ' p.V = vV := by rw [hρ']; simp [Ne.symm hWV]
  have hvalW : UE.val u ρ' p.W = vW := by rw [← hρW]; rfl
  have hvalV : UE.val u ρ' p.V = vV := by rw [← hρV]; rfl
  have hBval : ∀ ρ'' : UE → E, UE.val u ρ'' p.B = (p.a : E) + p.b * u := fun ρ'' ↦ by
    simp [ChebPlan.B, UE.val]
  have hBy : (p.a : E) + p.b * u = y ^ p.q := by rw [hud, hyq]
  have hWd : vW ^ p.d = UE.val u ρ' (radU p.B p.A p.C) := by
    rw [radU_val, hBval, hBy, hvW, hud, mul_pow, ← zpow_natCast (x ^ p.g) p.d, ← zpow_mul,
      ← zpow_natCast x p.n, ← zpow_mul, ← zpow_natCast y p.q, ← zpow_mul,
      ← zpow_natCast y p.d, hgd, hdq]
  have hR' : @Realizes E _ _ (rescale dE c₀) u ρ' p.target := by
    refine ⟨fun k a hn' ↦ ?_, fun a hn' ↦ ?_, fun a hn' ↦ ?_, fun a hn' ↦ ?_,
      fun q hn' _ ↦ ?_⟩
    · rcases hnodes _ hn' with h' | ⟨htwo, h'⟩
      · rw [h', hρW]
        simp only [ChebPlan.W, UE.root.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact hWd
      · rw [h', hρV]
        simp only [ChebPlan.V, UE.root.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        simp only [chebOK2, htwo, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq] at hok2
        rw [hvV, UE.val, hud, ← pow_mul, mul_comm, hok2.1.1.1.1.1.1.1.2]
    all_goals
      exfalso
      rcases hnodes _ hn' with h' | ⟨_, h'⟩ <;> simp [ChebPlan.W, ChebPlan.V] at h'
  -- the field: `x` is a root of `u` over the field of the reading
  have hgen : ∀ z : E, z ∈ adjoin Kc (insert x (insert u (ρ' '' {s | s ∈ p.target.nodes}))) := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    set Mf := adjoin Kc (insert x (insert u (ρ' '' {s | s ∈ p.target.nodes})))
    have hxM : x ∈ Mf := subset_adjoin Kc _ (Set.mem_insert _ _)
    have hWM : vW ∈ Mf := by
      rw [← hρW]
      exact subset_adjoin Kc _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        ⟨p.W, hWmem, rfl⟩))
    rintro v (rfl | ⟨t, ht, rfl⟩)
    · exact hxM
    · rw [hrall t ht, ← hyd]
      have : y = vW * x ^ (-p.g) := by
        rw [hvW, zpow_neg, mul_comm (x ^ p.g) y, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hx0),
          mul_one]
      rw [this]
      exact mul_mem hWM (zpow_mem hxM _)
  have key := @subG_spec Kc E _ _ _ _ (rescale dE c₀) hDA _ _ p.target ans (hD p.target ans h)
    hpos hC hconst' u
    ρ' hu1 hR' x u (subset_adjoin Kc _ (Set.mem_insert _ _))
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨p.n, hn, hud.symm⟩)))) hgen
  -- the value: `c₀ · e` (with the shift when there are two nodes)
  have hid := cheb_id x y hx0 hy0 p.n p.q p.g₁ p.i p.j p.c p.M p.R p.L₁ p.L₂ p.g hn hX hY
  rw [← hc₀d, ← he] at hid
  rw [← hasElementaryIntegral_rescale_iff dE c₀ _ hc0, key, hid]
  cases htwo : p.two
  · -- one node
    simp only [chebOK2, htwo, Bool.cond_false, decide_eq_true_eq] at hok2
    have hval : UE.val u ρ' p.target = ((p.c / p.n : ℚ) : E) *
        ((x ^ p.n) ^ p.L₁ * ((y ^ p.q) ^ p.L₂ * ((x ^ p.g₁) ^ p.i * (x ^ p.g * y) ^ p.j))) := by
      rw [ChebPlan.target, htwo, Bool.cond_false]
      simp only [UE.val, zpU_val, val_pw, hBval, hvalW, hok2, pow_zero, one_mul]
      rw [hBy, hud, hvW]
    rw [hval]
  · -- two nodes: the shift
    simp only [chebOK2, htwo, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq] at hok2
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd₁, hdg⟩, hA⟩, hC1⟩, hg0⟩, hdq'⟩, hi⟩, hj⟩, hij⟩ := hok2
    have hval : UE.val u ρ' p.target = vV ^ p.i * vW ^ p.j := by
      rw [ChebPlan.target, htwo, Bool.cond_true]
      simp only [UE.val, val_pw, hvalW, hvalV]
    rw [hval]
    have hvW' : vW = y := by rw [hvW, hg0, zpow_zero, one_mul]
    have hcn : ((p.c / p.n : ℚ)) ≠ 0 := div_ne_zero hc (by exact_mod_cast hn.ne')
    have hV1 : vV ^ p.d₁ = u := by rw [hvV, hud, ← pow_mul, mul_comm, hdg]
    have hW1 : vW ^ p.q = (p.a : E) + p.b * u := by rw [hvW', hBy]
    have hshift := @cheb_shift E _ _ (rescale dE c₀) u vV vW p.a p.b p.d₁ p.q p.i p.j hu1 hu0
      (by rw [hBy]; exact pow_ne_zero _ hy0) hV1 hW1 hd₁ hq ha hb (cheb_not_int_of_den hi)
      (cheb_not_int_of_den hj) (cheb_not_int_of_den hij) p.L₁ p.L₂
    rw [← hshift, ← hud, ← hvV, ← hvW, ← hBy, @cheb_hei_const_mul_iff E _ _ (rescale dE c₀) _ hcn, mul_assoc]

/-! ### With the deciders -/

/-- The decision of the reading: a Möbius radical as the variable with one node (`uDecideMob`),
`chainU` with two. -/
def chebD (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e₀ : UE) : Option Bool :=
  if e₀.nodes.eraseDups.length ≤ 1 then uDecideMob search cert e₀ else chainU search cert e₀

lemma chebD_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (chebD search cert) := by
  intro e₀ ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold chebD at h
  split_ifs at h
  · exact uDecideMob_spec search cert e₀ ans h hC hc x ρ hx hR hG
  · exact chainU_ok search cert e₀ ans h K' F' hC hc x ρ hx hR hG

/-- **The decision of a Chebyshev binomial in `u = xⁿ`**. -/
def chebDecide (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  chebG (chebD search cert) e

/-- **`chebDecide` is correct**, for every search and every certificate function. -/
theorem chebDecide_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : chebDecide search cert e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  chebG_spec _ (chebD_ok search cert) e ans h hC hconst x ρ hx hR hG

/-! ### A purely algebraic integrand with one radical of a Möbius transformation -/

/-- **When to read in the radical of a Möbius transformation first** (the tool's order, no part
of a theorem): all the nodes are radicals, and one of them, of a non-constant function, is a
radical of a Möbius transformation of `x` (`uDecideMob`: the integrand is rational in it). -/
def mobAlgEarly (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  ns.all (fun n ↦ match n with
    | .root _ _ => true
    | _ => false) &&
  match ns.filter rootNC with
  | [.root _ a] =>
    match mobCoef a with
    | some (α, β, γ, δ) => decide (α * δ - β * γ ≠ 0)
    | none => false
  | _ => false

end Uni
