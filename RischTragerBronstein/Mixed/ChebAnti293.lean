import RischTragerBronstein.Mixed.UnifiedCheb
import RischTragerBronstein.Mixed.MobAnti293
import RischTragerBronstein.Mixed.ExpLaurent

/-!
# (a293) The antiderivative behind the route of the Chebyshev binomials

`Uni.chebDecide` (`Mixed/UnifiedCheb.lean`) reads `e = c x^M y^R`, `y^q = a + b xⁿ`, in
`u = xⁿ` with the derivation `(n xⁿ⁻¹)⁻¹ d/dx`; in the two integrable cases of Chebyshev with one
radical (`p.two = false`: `(M + 1)/n` an integer, or `(M + 1)/n + R/q` an integer) the reading
`p.target` is an expression in `u` and one radical `W` of a Möbius transformation of `u`, whose
value is `w = x^g · y`, and `uDecideMob` answers "elementary" for it without an antiderivative.

Here the two readings are composed: `Uni.Mob293.mobRat_reading` for the rescaled derivation
gives `c₀ ⟦e⟧ = (A/D)(w) c₀ w′`, hence

* `chebRatCert e`: the plan of the route (`chebPlan`, checked by `chebOK1`, `chebOK2`, one
  node) with the numerator and the denominator of the reading in `w` (`Mob293.mobRatCert`);
* **`chebRat_reading`**: in every differential field of characteristic zero with `x′ = 1` and
  values realizing the nodes of `e`, with `w = x^g · ρ(root(a₀, q))`: `⟦e⟧ = (A/D)(w) w′`,
  `w′ ≠ 0`;
* **`chebRat_anti`**: with `I = integrateRational A D`:
  `⟦e⟧ = (gn(w)/gd(w) + Q(w))′ + (r(w)/s(w)) w′`, `s(w) ≠ 0`, `s` squarefree, `deg r < deg s`;
  **`chebRat_anti_red`**: the same with polynomials accepted by `Mob293.redOK` (what the tool
  prints); **`chebRat_elementary`**.

The proof is the first half of `chebG_spec` (the values of the reading) and no more: nothing is
searched, nothing is differentiated and compared.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Biquad

namespace Cheb293

attribute [local instance] Differential.constDiff Differential.constDA Differential.constCharZero

/-- **The certificate**: the plan of `chebG` with one node, and the reading in the radical
`W` of the plan as a numerator and a denominator. -/
def chebRatCert (e : UE) : Option (ChebPlan × CPoly ℚ × CPoly ℚ) :=
  match chebPlan e with
  | some p =>
    if chebOK1 e p && chebOK2 p && !p.two then
      (Mob293.mobRatCert p.d (radU p.B p.A p.C) p.target).map fun AD ↦ (p, AD.1, AD.2)
    else none
  | none => none

set_option maxHeartbeats 6400000 in
-- the first half of `chebG_spec`, then `Mob293.mobRat_reading` for the rescaled derivation
theorem chebRat_core (e : UE) (p : ChebPlan) (A D : CPoly ℚ) (hok1 : chebOK1 e p = true)
    (hok2 : chebOK2 p = true) (htwo : p.two = false)
    (hm : Mob293.mobRatCert p.d (radU p.B p.A p.C) p.target = some (A, D))
    {E : Type*} [Field E] [CharZero E] [dE : Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e = P (x ^ p.g * ρ p.r) A / P (x ^ p.g * ρ p.r) D * (x ^ p.g * ρ p.r)′ ∧
      (x ^ p.g * ρ p.r)′ ≠ 0 ∧ isZero D = false := by
  classical
  simp only [chebOK1, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    at hok1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrmem, hrall⟩, hmono⟩, hbin⟩, hq⟩, hd⟩, hc⟩, hX⟩, hY⟩, hgd⟩, hdq⟩,
    hWmem⟩, hnodes⟩, hWV⟩, hpos⟩ := hok1
  -- the original field
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [Derivation.map_zero] at hx; exact zero_ne_one hx
  obtain ⟨hBv, hB0, hn2, ha, hb⟩ := binOf_val (Kc := constants E) (fun _ ↦ rfl) x hx ρ p.a₀
    p.a p.b p.n hbin
  have hn : 0 < p.n := by omega
  obtain ⟨y, hyd⟩ : ∃ y : E, y = ρ p.r := ⟨_, rfl⟩
  rw [← hyd]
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
  obtain ⟨u, hud⟩ : ∃ u : E, u = x ^ p.n := ⟨_, rfl⟩
  have hu1 : (rescale dE c₀).deriv u = 1 := by
    rw [hd', hud, Derivation.leibniz_pow, hx, hc₀d, nsmul_eq_mul, smul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (mul_ne_zero hnE (pow_ne_zero _ hx0))
  -- the value of the new node
  obtain ⟨vW, hvW⟩ : ∃ v : E, v = x ^ p.g * y := ⟨_, rfl⟩
  rw [← hvW]
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = fun t ↦ if t = p.W then vW else 0 := ⟨_, rfl⟩
  have hρW : ρ' p.W = vW := by rw [hρ']; simp
  have hvalW : UE.val u ρ' p.W = vW := by rw [← hρW]; rfl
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
    · rcases hnodes _ hn' with h' | ⟨htwo', h'⟩
      · rw [h', hρW]
        simp only [ChebPlan.W, UE.root.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact hWd
      · rw [htwo] at htwo'
        cases htwo'
    all_goals
      exfalso
      rcases hnodes _ hn' with h' | ⟨_, h'⟩ <;> simp [ChebPlan.W, ChebPlan.V] at h'
  -- the value: `c₀ · e`
  have hid := cheb_id x y hx0 hy0 p.n p.q p.g₁ p.i p.j p.c p.M p.R p.L₁ p.L₂ p.g hn hX hY
  rw [← hc₀d, ← he] at hid
  simp only [chebOK2, htwo, Bool.cond_false, decide_eq_true_eq] at hok2
  have hval : UE.val u ρ' p.target = ((p.c / p.n : ℚ) : E) *
      ((x ^ p.n) ^ p.L₁ * ((y ^ p.q) ^ p.L₂ * ((x ^ p.g₁) ^ p.i * (x ^ p.g * y) ^ p.j))) := by
    rw [ChebPlan.target, htwo, Bool.cond_false]
    simp only [UE.val, zpU_val, val_pw, hBval, hvalW, hok2, pow_zero, one_mul]
    rw [hBy, hud, hvW]
  -- the reading for the rescaled derivation
  obtain ⟨hI, hw1, hDz⟩ := @Mob293.mobRat_reading p.d (radU p.B p.A p.C) p.target A D hm E _ _
    (rescale dE c₀) u ρ' hu1 hR'
  have hW' : ρ' (UE.root p.d (radU p.B p.A p.C)) = vW := hρW
  rw [hW'] at hI hw1
  rw [hval, ← hid, hd'] at hI
  rw [hd'] at hw1
  refine ⟨mul_left_cancel₀ hc0 (hI.trans ?_), fun h0 ↦ hw1 (by rw [h0, mul_zero]), hDz⟩
  ring

/-- **The reading of the route, in the field itself**: `⟦e⟧ = (A/D)(w) w′`, `w′ ≠ 0`, with
`w = x^g · ρ(root(a₀, q))` (`g`, `a₀`, `q` of the plan). -/
theorem chebRat_reading (e : UE) (p : ChebPlan) (A D : CPoly ℚ)
    (h : chebRatCert e = some (p, A, D))
    {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e = P (x ^ p.g * ρ p.r) A / P (x ^ p.g * ρ p.r) D * (x ^ p.g * ρ p.r)′ ∧
      (x ^ p.g * ρ p.r)′ ≠ 0 ∧ isZero D = false := by
  unfold chebRatCert at h
  rcases hp : chebPlan e with _ | p'
  · rw [hp] at h; cases h
  rw [hp] at h
  dsimp only at h
  split_ifs at h with hok
  obtain ⟨AD, hAD, hpe⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at hpe
  obtain ⟨rfl, rfl, rfl⟩ := hpe
  rw [Bool.and_eq_true, Bool.and_eq_true] at hok
  obtain ⟨⟨hok1, hok2⟩, htwo⟩ := hok
  exact chebRat_core e _ _ _ hok1 hok2 (by simpa using htwo) hAD x ρ hx hR

/-- **The antiderivative of a Chebyshev binomial with one radical in `u = xⁿ`**: in every
differential field of characteristic zero with `x′ = 1` in which `ρ` realizes the nodes of `e`,
with `w = x^g · ρ(root(a₀, q))` (`g`, `a₀`, `q` of the plan) and `I = integrateRational A D`,
`⟦e⟧ = (gn(w)/gd(w) + Q(w))′ + (r(w)/s(w)) w′`. -/
theorem chebRat_anti (e : UE) (p : ChebPlan) (A D : CPoly ℚ)
    (h : chebRatCert e = some (p, A, D))
    {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e =
        (aeval (x ^ p.g * ρ p.r) (toPoly (integrateRational A D).gn) /
            aeval (x ^ p.g * ρ p.r) (toPoly (integrateRational A D).gd) +
          aeval (x ^ p.g * ρ p.r) (toPoly (integrateRational A D).Q))′ +
        aeval (x ^ p.g * ρ p.r) (toPoly (integrateRational A D).r) /
          aeval (x ^ p.g * ρ p.r) (toPoly (integrateRational A D).s) * (x ^ p.g * ρ p.r)′ ∧
      aeval (x ^ p.g * ρ p.r) (toPoly (integrateRational A D).s) ≠ 0 ∧
      Squarefree (toPoly (integrateRational A D).s) ∧
      (toPoly (integrateRational A D).r).degree < (toPoly (integrateRational A D).s).degree := by
  obtain ⟨hf, hw1, hDz⟩ := chebRat_reading e p A D h x ρ hx hR
  exact Mob293.ratVar_anti _ _ hw1 A D hDz hf

/-- **The same with accepted polynomials** (`Mob293.redOK`: what the tool prints). -/
theorem chebRat_anti_red (e : UE) (p : ChebPlan) (A D : CPoly ℚ)
    (h : chebRatCert e = some (p, A, D)) (gn' gd' r' s' : CPoly ℚ)
    (hred : Mob293.redOK A D gn' gd' r' s' = true)
    {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e =
        (aeval (x ^ p.g * ρ p.r) (toPoly gn') / aeval (x ^ p.g * ρ p.r) (toPoly gd') +
          aeval (x ^ p.g * ρ p.r) (toPoly (integrateRational A D).Q))′ +
        aeval (x ^ p.g * ρ p.r) (toPoly r') / aeval (x ^ p.g * ρ p.r) (toPoly s') *
          (x ^ p.g * ρ p.r)′ ∧
      aeval (x ^ p.g * ρ p.r) (toPoly s') ≠ 0 ∧ Squarefree (toPoly s') ∧
      (toPoly r').degree < (toPoly s').degree := by
  obtain ⟨hf, hw1, hDz⟩ := chebRat_reading e p A D h x ρ hx hR
  exact Mob293.ratVar_anti_red _ _ hw1 A D hDz hf gn' gd' r' s' hred

/-- **Elementary**, by that antiderivative. -/
theorem chebRat_elementary (e : UE) (p : ChebPlan) (A D : CPoly ℚ)
    (h : chebRatCert e = some (p, A, D))
    {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) : HasElementaryIntegral (UE.val x ρ e) := by
  obtain ⟨hid, hs, hsq, hdeg⟩ := chebRat_anti e p A D h x ρ hx hR
  rw [hid]
  refine HasElementaryIntegral.add (hasElementaryIntegral_of_deriv _) ?_
  have hrs := hasElementaryIntegral_rootSum _ _ hsq hdeg (x ^ p.g * ρ p.r) hs
  rwa [mul_comm] at hrs

end Cheb293

end Uni
