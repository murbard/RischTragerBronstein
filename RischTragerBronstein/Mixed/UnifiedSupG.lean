import RischTragerBronstein.Mixed.KumFastG
import RischTragerBronstein.Mixed.UnifiedCheb
import RischTragerBronstein.Mixed.ConstFactor

/-!
# One radical of a polynomial with `gcd(n, deg p) > 1`: the residue-free class

`uDecideSG`: an expression in `x` and one radical `y = root(a, n)` of a squarefree polynomial `a`,
read on the curve `yⁿ = a(x)` (`Prep.rad`) and decided by `kumFastG` (`certRNG`): the
residue-free class `A/D + ∑ B_c y^{j_c}/a^{k_c}` with `n ∤ j_c deg a`, any `gcd(n, deg a)`
(`super_decides_pow_gen`). **`uDecideSG_spec`**: correct in the shape of `uDecideS_spec`.

`uDecideCG`: a Chebyshev monomial `c x^M y^R`, `y^q = a + b xⁿ`, with a pole at `x = 0`
(`M < 0`, `M ≠ −1` along the way): `(x^{M+1} y^R)′ = (M+1) x^M y^R + (R n b/q) x^{M+n} y^{R−q}`
(`cheb_step`) moves the pole away, `c x^M y^R ≡ c′ x^{M+n} y^{R−q}` modulo derivatives
(`chebRed_spec`), until `M ≥ 0`; then `uDecideSG`. **`uDecideCG_spec`**.

`cfDecideG`: constant nodes (`(−1)^{1/4}`, `√2`, `exp(1)`) taken out as a factor (`cfRun`,
`ConstFactor.lean`), then `uDecideSG`, `uDecideCG` on the rest (**`cfDecideG_spec`**).

Examples: `∫ (2 + x⁴)^{−1/6}`, `∫ x⁻⁴ (−2 + 2x⁴)^{11/6}`, `∫ x⁻² (−2 + 2x⁶)^{−3/4}` are not
elementary (`n = 6, 6, 4` with `deg = 4, 4, 6`: the non-coprime Chebyshev cases).
-/

set_option linter.unusedSectionVars false

open Polynomial Differential IntermediateField

namespace Uni

open UE CPoly Curves.MT.Front

/-- **The residue-free decision on `yⁿ = a(x)`, any `gcd(n, deg a)`.** -/
def uDecideSG (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run certRNG e
  | _ => none

universe u

/-- **`uDecideSG` is correct.** -/
theorem uDecideSG_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideSG e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSG at h
  split at h
  · exact Prep.run_spec certRNG rawSoundN_certG _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-! ### The pole of a Chebyshev monomial at `x = 0` -/

section Step

variable {F : Type*} [Field F] [CharZero F] [Differential F]

/-- **One step**: `(x^{M+1} y^R)′ = (M+1) x^M y^R + (R n b/q) x^{M+n} y^{R−q}` on
`y^q = a + b xⁿ`. -/
lemma cheb_step (x y : F) (hx : x′ = 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (a b : ℚ) (n q : ℕ)
    (hq : 0 < q) (hn : 1 ≤ n) (hy : y ^ q = (a : F) + b * x ^ n) (M R : ℤ) :
    (x ^ (M + 1) * y ^ R)′ = ((M + 1 : ℤ) : F) * (x ^ M * y ^ R) +
      ((R * n * b / q : ℚ) : F) * (x ^ (M + n) * y ^ (R - q)) := by
  have hq0 : y ^ q ≠ 0 := pow_ne_zero _ hy0
  have hqF : (q : F) ≠ 0 := by exact_mod_cast hq.ne'
  have hB' : ((a : F) + b * x ^ n)′ = (n : F) * b * x ^ (n - 1) := by
    rw [map_add, cheb_deriv_ratCast_F, zero_add, Derivation.leibniz, cheb_deriv_ratCast_F,
      Derivation.leibniz_pow, hx]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero]
    ring
  have hly : logDeriv y = (n : F) * b * x ^ (n - 1) / ((q : F) * y ^ q) := by
    have e := congrArg logDeriv hy
    rw [logDeriv_pow] at e
    simp only [Differential.logDeriv] at e ⊢
    rw [hB', ← hy] at e
    field_simp at e ⊢
    linear_combination e
  have hlx : logDeriv x = 1 / x := by simp [logDeriv, hx]
  have hg0 : x ^ (M + 1) * y ^ R ≠ 0 := mul_ne_zero (zpow_ne_zero _ hx0) (zpow_ne_zero _ hy0)
  have hlg : logDeriv (x ^ (M + 1) * y ^ R) =
      ((M + 1 : ℤ) : F) / x + (R : F) * ((n : F) * b * x ^ (n - 1) / ((q : F) * y ^ q)) := by
    rw [logDeriv_mul _ _ (zpow_ne_zero _ hx0) (zpow_ne_zero _ hy0),
      cheb_logDeriv_zpow_F _ hx0, cheb_logDeriv_zpow_F _ hy0, hlx, hly]
    ring
  have hd : (x ^ (M + 1) * y ^ R)′ = logDeriv (x ^ (M + 1) * y ^ R) * (x ^ (M + 1) * y ^ R) := by
    rw [Differential.logDeriv]; field_simp
  rw [hd, hlg]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show M + 1 = M + (1 : ℕ) by push_cast; ring, zpow_add₀ hx0, zpow_add₀ hx0,
    zpow_sub₀ hy0, zpow_natCast, zpow_natCast, zpow_natCast, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

end Step

/-- **The reduction of the pole at `0`**: `c x^M y^R ↦ c′ x^{M'} y^{R'}` with `M' ≥ 0`. -/
def chebRed (a b : ℚ) (n q : ℕ) : ℕ → ℚ → ℤ → ℤ → Option (ℚ × ℤ × ℤ)
  | 0, _, _, _ => none
  | fuel + 1, c, M, R =>
    if 0 ≤ M then some (c, M, R)
    else if M = -1 then none
    else chebRed a b n q fuel (-(c * (R * n * b / q)) / (M + 1)) (M + n) (R - q)

lemma chebRed_spec {F : Type*} [Field F] [CharZero F] [Differential F]
    (x y : F) (hx : x′ = 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (a b : ℚ) (n q : ℕ)
    (hq : 0 < q) (hn : 1 ≤ n) (hy : y ^ q = (a : F) + b * x ^ n) :
    ∀ (fuel : ℕ) (c : ℚ) (M R : ℤ) (c' : ℚ) (M' R' : ℤ),
      chebRed a b n q fuel c M R = some (c', M', R') →
      (HasElementaryIntegral ((c : F) * x ^ M * y ^ R) ↔
        HasElementaryIntegral ((c' : F) * x ^ M' * y ^ R'))
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, c, M, R, c', M', R', h => by
    rw [chebRed] at h
    split_ifs at h with h0 h1
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact Iff.rfl
    · rw [← chebRed_spec x y hx hx0 hy0 a b n q hq hn hy fuel _ _ _ c' M' R' h]
      have hM1 : ((M + 1 : ℤ) : F) ≠ 0 := by exact_mod_cast (show M + 1 ≠ 0 by omega)
      have hM1Q : ((M + 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (show M + 1 ≠ 0 by omega)
      have hs := cheb_step x y hx hx0 hy0 a b n q hq hn hy M R
      refine cheb_hei_iff_of_eq_smul_add (h := ((c / (M + 1) : ℚ) : F) * (x ^ (M + 1) * y ^ R))
        1 one_ne_zero ?_
      rw [Derivation.leibniz, cheb_deriv_ratCast_F, smul_zero, add_zero, smul_eq_mul, hs]
      have hM1' : (M : F) + 1 ≠ 0 := by push_cast at hM1; exact hM1
      push_cast
      field_simp
      ring

/-- The monomial `c x^M y^R` as an expression. -/
def chebMonoE (r : UE) (c : ℚ) (M R : ℤ) : UE := .mul (.cst c) (.mul (zpU .x M) (zpU r R))

lemma chebMonoE_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (r : UE) (c : ℚ) (M R : ℤ) :
    UE.val x ρ (chebMonoE r c M R) = (c : E) * x ^ M * UE.val x ρ r ^ R := by
  simp only [chebMonoE, UE.val, zpU_val]
  ring

/-- **A Chebyshev monomial with a pole at `0`**, reduced, then `uDecideSG`. -/
def uDecideCG (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root q a₀] =>
    match binOf a₀, chebMono (.root q a₀) e with
    | some (a, b, n), some (c, M, R) =>
      if 0 < q ∧ M < 0 then
        (chebRed a b n q 64 c M R).bind fun (c', M', R') ↦
          let e' := chebMonoE (.root q a₀) c' M' R'
          if e'.nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
              e.nodes.all (fun s ↦ decide (s ∈ e'.nodes)) then uDecideSG e'
          else none
      else none
    | _, _ => none
  | _ => none

/-- **`uDecideCG` is correct.** -/
theorem uDecideCG_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideCG e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideCG at h
  split at h
  next q a₀ hns =>
    rcases hb : binOf a₀ with _ | ⟨a, b, n⟩ <;> rcases hm : chebMono (.root q a₀) e with _ | ⟨c, M, R⟩ <;>
      simp only [hb, hm] at h
    · cases h
    · cases h
    · cases h
    split_ifs at h with hqM
    obtain ⟨⟨c', M', R'⟩, hred, h⟩ := Option.bind_eq_some_iff.mp h
    simp only at h
    split_ifs at h with hnd
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnd
    obtain ⟨hsub, hsup⟩ := hnd
    have hmem : UE.root q a₀ ∈ e.nodes := by
      have : UE.root q a₀ ∈ e.nodes.eraseDups := by rw [hns]; exact List.mem_singleton_self _
      exact List.mem_eraseDups.mp this
    have hx0 : x ≠ 0 := by
      rintro rfl; rw [Derivation.map_zero] at hx; exact zero_ne_one hx
    obtain ⟨hBv, hB0, hn2, _, _⟩ := binOf_val hC x hx ρ a₀ a b n hb
    have hyq : ρ (.root q a₀) ^ q = (a : E) + b * x ^ n := by
      rw [← hBv]; exact hR.1 q a₀ hmem
    have hy0 : ρ (.root q a₀) ≠ 0 := by
      intro h0; rw [h0, zero_pow hqM.1.ne'] at hyq; rw [← hBv] at hyq; exact hB0 hyq.symm
    have he : UE.val x ρ e = (c : E) * x ^ M * ρ (.root q a₀) ^ R :=
      chebMono_val (.root q a₀) x ρ hx0 hy0 e c M R hm
    have hiff := chebRed_spec x (ρ (.root q a₀)) hx hx0 hy0 a b n q hqM.1 (by omega) hyq 64 c M R
      c' M' R' hred
    have hR' : Realizes x ρ (chebMonoE (.root q a₀) c' M' R') := realizes_mono hsub hR
    have hG' : Gen Kc x ρ (chebMonoE (.root q a₀) c' M' R') := fun z ↦
      gen_mono hG _ hsup (insert x (ρ '' {t | t ∈ (chebMonoE (.root q a₀) c' M' R').nodes}))
        (Set.mem_insert _ _) (fun s hs ↦ Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩) z
    rw [uDecideSG_spec _ ans h hC hconst x ρ hx hR' hG', he, hiff, chebMonoE_val]
    rfl
  next => cases h

/-! ### With constant nodes -/

/-- The decisions of this file, in turn. -/
def supGChain (e : UE) : Option Bool := (uDecideSG e).orElse fun _ ↦ uDecideCG e

lemma supGChain_ok : UOK supGChain := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold supGChain at h
  rcases orElse_some_T h with h | h
  · exact uDecideSG_spec e ans h hC hc x ρ hx hR hG
  · exact uDecideCG_spec e ans h hC hc x ρ hx hR hG

/-- **Constant nodes taken out as a factor**, then `uDecideSG`, `uDecideCG`. -/
def cfDecideG (e : UE) : Option Bool :=
  if cfHas e then cfRun supGChain (cfPlan e) e else none

/-- **`cfDecideG` is correct.** -/
theorem cfDecideG_spec : UOK cfDecideG := by
  intro e ans h
  unfold cfDecideG at h
  split_ifs at h
  exact cfRun_ok _ supGChain_ok (cfPlan e) e ans h

/-- **When to try `uDecideSG` first** (the tool's order, no part of a theorem): one radical of a
polynomial of degree not prime to its order (the case that `kumFast` leaves). -/
def supGEarly (e : UE) : Bool :=
  match e.nodes.eraseDups with
  | [.root n a] =>
    match polyOf a with
    | some p => !Nat.Coprime n ((trim p).length - 1)
    | none => false
  | _ => false

/-- Negated rational constants folded, `neg (cst c) ↦ cst (−c)`, everywhere (the tool's
rewriting of `(−1)^(1/4)` into a constant node `root 4 (cst (−1))`, checked numerically by the
tool; no part of a theorem). -/
def negFold : UE → UE
  | .x => .x
  | .cst c => .cst c
  | .add a b => .add (negFold a) (negFold b)
  | .mul a b => .mul (negFold a) (negFold b)
  | .neg a =>
    match negFold a with
    | .cst c => .cst (-c)
    | a' => .neg a'
  | .inv a => .inv (negFold a)
  | .root n a => .root n (negFold a)
  | .exp a => .exp (negFold a)
  | .log a => .log (negFold a)
  | .atan a => .atan (negFold a)

end Uni
