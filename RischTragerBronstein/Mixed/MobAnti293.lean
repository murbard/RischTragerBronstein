import RischTragerBronstein.Mixed.UnifiedMobRad
import RischTragerBronstein.Mixed.RatSubAnti239

/-!
# (a293) The antiderivative behind the route "a radical of a Möbius transformation as the variable"

`Uni.uDecideMob` (`Mixed/UnifiedMobRad.lean`) reads an expression in `x` and
`w = root((αx + β)/(γx + δ), k)` in the variable `w` (`mobSig`: `x ↦ X(w)`, the radical `↦ w`) and
decides `c · e(X(w), w)`, `c = dx/dw`, for the rescaled derivation; its answer is a decision only.
When the radical is the only node, the reading is a rational function `A(w)/D(w)` of `w` over `ℚ`
and the proof of "elementary" is constructive: `e = (A/D)(w) · w′` in the field itself, so the
integral of `A/D` by the library's rational integrator (`integrateRational`: Hermite's reduction,
`rationalCheck_integrateRational`), read at `w`, is an antiderivative of `e`.

* `aeval_ne_of_deriv`: in a differential field of characteristic zero an element with nonzero
  derivative is a root of no nonzero rational polynomial;
* **`ratVar_anti`**: if `f = (A/D)(u) u′` with `u′ ≠ 0`, then with `I = integrateRational A D`,
  `f = (gn(u)/gd(u) + Q(u))′ + (r(u)/s(u)) u′`, `s` squarefree, `deg r < deg s`, `s(u) ≠ 0`
  (the last term is the derivative of `∑_{s(a)=0} r(a)/s′(a) log(u − a)`);
* `crossOK`, `redOK A D gn' gd' r' s'`, **`ratVar_anti_red`**: the same identity for other
  polynomials `gn'/gd' = gn/gd`, `r'/s' = r/s` (checked by cross-multiplication of the lists of
  coefficients), `s'` squarefree, `deg r' < deg s'` (checked): what a printer may show instead
  of the output of `integrateRational` (fractions in lowest terms), with a theorem;
* `mobRatCert k a₀ e`: the reading of `uDecideMobG` for the radical `root(a₀, k)`, as a
  numerator and a denominator (`ratOf`), when the radical is the only node of `e`;
* **`mobRat_reading`**: in every differential field of characteristic zero with `x′ = 1` and
  values realizing the nodes of `e`, with `w` the value of the radical: `⟦e⟧ = (A/D)(w) w′`,
  `w′ ≠ 0`; **`mobRat_anti`**, **`mobRat_anti_red`**: the identities of `ratVar_anti`,
  `ratVar_anti_red` for `⟦e⟧`; **`mobRat_elementary`**: `⟦e⟧` has an elementary integral.

Nothing is searched and nothing is differentiated and compared: the identity is the reading of
the route (`mobSig_val`, `mob_alg`) and the theorem of the rational integrator.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Biquad

namespace Mob293

/-- An element with nonzero derivative is a root of no nonzero rational polynomial. -/
lemma aeval_ne_of_deriv {E : Type*} [Field E] [CharZero E] [Differential E] (u : E)
    (hu : u′ ≠ 0) (Q : ℚ[X]) (hQ : Q ≠ 0) : aeval u Q ≠ 0 := by
  intro h0
  have halg : IsAlgebraic ℚ u := ⟨Q, hQ, h0⟩
  have hint : IsIntegral ℚ u := halg.isIntegral
  have hsep : (minpoly ℚ u).Separable := (minpoly.irreducible hint).separable
  have h1 : (aeval u (minpoly ℚ u))′ = 0 := by rw [minpoly.aeval]; exact map_zero _
  rw [Curves.MT.Front.deriv_aeval_chain] at h1
  exact hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ u) ((mul_eq_zero.mp h1).resolve_right hu)

/-- The same for the lists of coefficients. -/
lemma P_ne_of_deriv {E : Type*} [Field E] [CharZero E] [Differential E] (u : E)
    (hu : u′ ≠ 0) (q : CPoly ℚ) (hq : isZero q = false) : P u q ≠ 0 := by
  refine aeval_ne_of_deriv u hu _ fun h0 ↦ ?_
  rw [(isZero_iff q).mpr h0] at hq
  cases hq

/-- **The antiderivative of `(A/D)(u) u′`**: the rational function integrated by the library's
rational integrator, read at `u`. -/
theorem ratVar_anti {E : Type*} [Field E] [CharZero E] [Differential E] (u f : E) (hu : u′ ≠ 0)
    (A D : CPoly ℚ) (hDz : isZero D = false) (hf : f = P u A / P u D * u′) :
    f = (aeval u (toPoly (integrateRational A D).gn) /
            aeval u (toPoly (integrateRational A D).gd) +
          aeval u (toPoly (integrateRational A D).Q))′ +
        aeval u (toPoly (integrateRational A D).r) /
          aeval u (toPoly (integrateRational A D).s) * u′ ∧
      aeval u (toPoly (integrateRational A D).s) ≠ 0 ∧
      Squarefree (toPoly (integrateRational A D).s) ∧
      (toPoly (integrateRational A D).r).degree < (toPoly (integrateRational A D).s).degree := by
  have hD : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hDz; cases hDz
  have hne : ∀ Q : ℚ[X], Q ≠ 0 → aeval u Q ≠ 0 := aeval_ne_of_deriv u hu
  have hrc := rationalCheck_integrateRational A D hD
  rw [rationalCheck, Bool.and_eq_true, decide_eq_true_eq] at hrc
  obtain ⟨hH, hlen⟩ := hrc
  rw [CPoly.hermiteCheck_iff] at hH
  obtain ⟨-, hgd, hs0, hid, hsqc⟩ := hH
  simp only [toPoly_add, toPoly_mul, toPoly_deriv] at hid
  have hid' := congrArg (aeval u) hid
  simp only [map_mul, map_add, map_sub] at hid'
  have hd0 := hne _ hD
  have hg0 := hne _ hgd
  have hss := hne _ hs0
  refine ⟨?_, hss, squarefreeCheck_sound hsqc, degree_lt_of_trim_length_lt hlen⟩
  have hq : aeval u (toPoly A) / aeval u (toPoly D) =
      (aeval u (derivative (toPoly (integrateRational A D).gn)) *
          aeval u (toPoly (integrateRational A D).gd) -
        aeval u (toPoly (integrateRational A D).gn) *
          aeval u (derivative (toPoly (integrateRational A D).gd))) /
        (aeval u (toPoly (integrateRational A D).gd) *
          aeval u (toPoly (integrateRational A D).gd)) +
      aeval u (derivative (toPoly (integrateRational A D).Q)) +
      aeval u (toPoly (integrateRational A D).r) /
        aeval u (toPoly (integrateRational A D).s) := by
    field_simp
    linear_combination hid'
  subst hf
  change aeval u (toPoly A) / aeval u (toPoly D) * u′ = _
  rw [hq, map_add, Derivation.leibniz_div, Curves.MT.Front.deriv_aeval_chain,
    Curves.MT.Front.deriv_aeval_chain, Curves.MT.Front.deriv_aeval_chain]
  simp only [smul_eq_mul]
  field_simp

/-- The denominator of the rational part of `integrateRational A D` is not zero. -/
lemma intRat_gd_ne (A D : CPoly ℚ) (hDz : isZero D = false) :
    toPoly (integrateRational A D).gd ≠ 0 := by
  have hD : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hDz; cases hDz
  have hrc := rationalCheck_integrateRational A D hD
  rw [rationalCheck, Bool.and_eq_true, decide_eq_true_eq] at hrc
  obtain ⟨hH, -⟩ := hrc
  rw [CPoly.hermiteCheck_iff] at hH
  exact hH.2.1

/-- **`r/s = r'/s'`, checked by cross-multiplication** of the lists of coefficients; `s'` is not
the zero polynomial. -/
def crossOK (r s r' s' : CPoly ℚ) : Bool :=
  decide (trim (CPoly.mul r s') = trim (CPoly.mul r' s)) && !isZero s'

lemma crossOK_den {r s r' s' : CPoly ℚ} (h : crossOK r s r' s' = true) : isZero s' = false := by
  simp only [crossOK, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

lemma crossOK_val {r s r' s' : CPoly ℚ} (h : crossOK r s r' s' = true)
    {E : Type*} [Field E] [CharZero E] (u : E) (hs : aeval u (toPoly s) ≠ 0)
    (hs' : aeval u (toPoly s') ≠ 0) :
    aeval u (toPoly r) / aeval u (toPoly s) = aeval u (toPoly r') / aeval u (toPoly s') := by
  simp only [crossOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := congrArg toPoly h.1
  rw [toPoly_trim, toPoly_trim, toPoly_mul, toPoly_mul] at h1
  have h2 := congrArg (aeval u) h1
  simp only [map_mul] at h2
  rw [div_eq_div_iff hs hs']
  exact h2

/-- **The polynomials that may be shown in place of those of `integrateRational A D`**:
`gn'/gd'` equal to the rational part, `r'/s'` to the logarithmic part (cross-multiplication),
`s'` squarefree, `deg r' < deg s'`. -/
def redOK (A D gn' gd' r' s' : CPoly ℚ) : Bool :=
  crossOK (integrateRational A D).gn (integrateRational A D).gd gn' gd' &&
    crossOK (integrateRational A D).r (integrateRational A D).s r' s' &&
    squarefreeCheck s' && decide ((trim r').length < (trim s').length)

/-- **The antiderivative of `(A/D)(u) u′` with accepted polynomials** (`redOK`):
`f = (gn'(u)/gd'(u) + Q(u))′ + (r'(u)/s'(u)) u′`, `s'(u) ≠ 0`, `s'` squarefree,
`deg r' < deg s'`. -/
theorem ratVar_anti_red {E : Type*} [Field E] [CharZero E] [Differential E] (u f : E)
    (hu : u′ ≠ 0) (A D : CPoly ℚ) (hDz : isZero D = false) (hf : f = P u A / P u D * u′)
    (gn' gd' r' s' : CPoly ℚ) (h : redOK A D gn' gd' r' s' = true) :
    f = (aeval u (toPoly gn') / aeval u (toPoly gd') +
          aeval u (toPoly (integrateRational A D).Q))′ +
        aeval u (toPoly r') / aeval u (toPoly s') * u′ ∧
      aeval u (toPoly s') ≠ 0 ∧ Squarefree (toPoly s') ∧
      (toPoly r').degree < (toPoly s').degree := by
  simp only [redOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, hsq⟩, hlen⟩ := h
  obtain ⟨hid, hs, -, -⟩ := ratVar_anti u f hu A D hDz hf
  have hnz : ∀ q : CPoly ℚ, isZero q = false → aeval u (toPoly q) ≠ 0 := fun q hq ↦
    P_ne_of_deriv u hu q hq
  have e1 := crossOK_val h1 u (aeval_ne_of_deriv u hu _ (intRat_gd_ne A D hDz))
    (hnz gd' (crossOK_den h1))
  have e2 := crossOK_val h2 u hs (hnz s' (crossOK_den h2))
  refine ⟨?_, hnz s' (crossOK_den h2), squarefreeCheck_sound hsq,
    degree_lt_of_trim_length_lt hlen⟩
  rw [← e1, ← e2]
  exact hid

/-- **The reading of `uDecideMobG` as a rational function of the radical** `w = root(a₀, k)`,
`a₀ = (αx + β)/(γx + δ)`, `αδ − βγ ≠ 0`: the numerator and the denominator of
`(dx/dw) · e(X(w), w)`, when the radical is a node of `e` and its only node. -/
def mobRatCert (k : ℕ) (a₀ e : UE) : Option (CPoly ℚ × CPoly ℚ) :=
  match mobCoef a₀ with
  | some (α, β, γ, δ) =>
    if α * δ - β * γ ≠ 0 ∧ 0 < k ∧ UE.root k a₀ ∈ e.nodes ∧
        ∀ n ∈ e.nodes, n = UE.root k a₀ then
      ratOf (.mul (mobF α β γ δ k) (mobSig k a₀ (mobX α β γ δ k) e))
    else none
  | none => none

/-- **The reading of the route, in the field itself**: in every differential field of
characteristic zero with `x′ = 1` in which `ρ` realizes the nodes of `e`, with
`w = ρ (root(a₀, k))`: `⟦e⟧ = (A/D)(w) w′`, and `w′ ≠ 0`. -/
theorem mobRat_reading (k : ℕ) (a₀ e : UE) (A D : CPoly ℚ)
    (h : mobRatCert k a₀ e = some (A, D))
    {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e = P (ρ (.root k a₀)) A / P (ρ (.root k a₀)) D * (ρ (.root k a₀))′ ∧
      (ρ (.root k a₀))′ ≠ 0 ∧ isZero D = false := by
  classical
  unfold mobRatCert at h
  rcases hco : mobCoef a₀ with _ | ⟨α, β, γ, δ⟩
  · rw [hco] at h; cases h
  rw [hco] at h
  dsimp only at h
  split_ifs at h with hchk
  obtain ⟨hΔ, hk, hroot, hall⟩ := hchk
  set Xe := mobX α β γ δ k with hXe
  -- the radicand
  unfold mobCoef at hco
  rcases hND : ratOf a₀ with _ | ND
  · rw [hND] at hco; cases hco
  rw [hND] at hco
  dsimp only at hco
  split_ifs at hco with hlen
  obtain ⟨rfl, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by
    simp only [Option.some.injEq, Prod.mk.injEq] at hco
    exact ⟨hco.1, hco.2.1, hco.2.2.1, hco.2.2.2⟩
  have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 :=
    P_ne_of_deriv x (by rw [hx]; exact one_ne_zero)
  have hA0 : UE.val x ρ a₀ = P x ND.1 / P x ND.2 := ratOf_val x ρ hP a₀ ND hND
  have hD0 : P x ND.2 ≠ 0 := hP _ (ratOf_den a₀ ND hND)
  have hN : P x ND.1 = P x (trim ND.1) := by simp [P, toPoly_trim]
  have hDn : P x ND.2 = P x (trim ND.2) := by simp [P, toPoly_trim]
  rw [hN, P_len2 x _ hlen.1] at hA0
  rw [hDn, P_len2 x _ hlen.2] at hD0 hA0
  -- the value of the radical
  obtain ⟨w, hwd⟩ : ∃ w : E, w = ρ (.root k a₀) := ⟨_, rfl⟩
  rw [← hwd]
  have hwk : w ^ k = UE.val x ρ a₀ := by rw [hwd]; exact hR.1 k a₀ hroot
  rw [hA0] at hwk
  have hw : w ^ k * ((((trim ND.2).getD 1 0 : ℚ) : E) * x + (((trim ND.2).getD 0 0 : ℚ) : E)) =
      (((trim ND.1).getD 1 0 : ℚ) : E) * x + (((trim ND.1).getD 0 0 : ℚ) : E) := by
    rw [hwk, show (((trim ND.2).getD 1 0 : ℚ) : E) * x + (((trim ND.2).getD 0 0 : ℚ) : E) =
      (((trim ND.2).getD 0 0 : ℚ) : E) + (((trim ND.2).getD 1 0 : ℚ) : E) * x by ring,
      div_mul_cancel₀ _ hD0]
    ring
  obtain ⟨hA, hxw, hc0, hcw⟩ := mob_alg k hk _ _ _ _ hΔ x w hx hw
  set α := (trim ND.1).getD 1 0
  set β := (trim ND.1).getD 0 0
  set γ := (trim ND.2).getD 1 0
  set δ := (trim ND.2).getD 0 0
  obtain ⟨c, hc⟩ : ∃ c : E,
      c = (k : E) * ((α * δ - β * γ : ℚ) : E) * w ^ (k - 1) / ((α : E) - γ * w ^ k) ^ 2 :=
    ⟨_, rfl⟩
  rw [← hc] at hc0 hcw
  have hw1 : w′ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hcw
    exact zero_ne_one hcw
  have hXv : UE.val w ρ Xe = x := by
    rw [hxw, hXe]
    simp only [mobX, mobA, UE.val, val_pw]
    push_cast
    rw [div_eq_mul_inv]
    ring
  have hve : UE.val w ρ (mobSig k a₀ Xe e) = UE.val x ρ e :=
    mobSig_val k a₀ Xe x w ρ ρ hXv hwd.symm e fun n hn hne ↦ absurd (hall n hn) hne
  have hPw : ∀ q : CPoly ℚ, isZero q = false → P w q ≠ 0 := P_ne_of_deriv w hw1
  have hrat := ratOf_val w ρ hPw _ (A, D) h
  have hDz : isZero D = false := ratOf_den _ (A, D) h
  have hval : UE.val w ρ (.mul (mobF α β γ δ k) (mobSig k a₀ Xe e)) = c * UE.val x ρ e := by
    simp only [UE.val, mobF, mobA, val_pw, hve, hc]
    push_cast
    ring
  have hf : UE.val x ρ e = P w A / P w D * w′ := by
    have h2 : P w A / P w D = c * UE.val x ρ e := by rw [← hval]; exact hrat.symm
    rw [h2]
    linear_combination (-(UE.val x ρ e)) * hcw
  exact ⟨hf, hw1, hDz⟩

/-- **The antiderivative of an expression in `x` and one radical of a Möbius transformation of
`x`**: with `w = ρ (root(a₀, k))` and `I = integrateRational A D`,
`⟦e⟧ = (gn(w)/gd(w) + Q(w))′ + (r(w)/s(w)) w′`. -/
theorem mobRat_anti (k : ℕ) (a₀ e : UE) (A D : CPoly ℚ)
    (h : mobRatCert k a₀ e = some (A, D))
    {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e =
        (aeval (ρ (.root k a₀)) (toPoly (integrateRational A D).gn) /
            aeval (ρ (.root k a₀)) (toPoly (integrateRational A D).gd) +
          aeval (ρ (.root k a₀)) (toPoly (integrateRational A D).Q))′ +
        aeval (ρ (.root k a₀)) (toPoly (integrateRational A D).r) /
          aeval (ρ (.root k a₀)) (toPoly (integrateRational A D).s) * (ρ (.root k a₀))′ ∧
      aeval (ρ (.root k a₀)) (toPoly (integrateRational A D).s) ≠ 0 ∧
      Squarefree (toPoly (integrateRational A D).s) ∧
      (toPoly (integrateRational A D).r).degree < (toPoly (integrateRational A D).s).degree := by
  obtain ⟨hf, hw1, hDz⟩ := mobRat_reading k a₀ e A D h x ρ hx hR
  exact ratVar_anti _ _ hw1 A D hDz hf

/-- **The same with accepted polynomials** (`redOK`: what the tool prints). -/
theorem mobRat_anti_red (k : ℕ) (a₀ e : UE) (A D : CPoly ℚ)
    (h : mobRatCert k a₀ e = some (A, D)) (gn' gd' r' s' : CPoly ℚ)
    (hred : redOK A D gn' gd' r' s' = true)
    {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e =
        (aeval (ρ (.root k a₀)) (toPoly gn') / aeval (ρ (.root k a₀)) (toPoly gd') +
          aeval (ρ (.root k a₀)) (toPoly (integrateRational A D).Q))′ +
        aeval (ρ (.root k a₀)) (toPoly r') / aeval (ρ (.root k a₀)) (toPoly s') *
          (ρ (.root k a₀))′ ∧
      aeval (ρ (.root k a₀)) (toPoly s') ≠ 0 ∧ Squarefree (toPoly s') ∧
      (toPoly r').degree < (toPoly s').degree := by
  obtain ⟨hf, hw1, hDz⟩ := mobRat_reading k a₀ e A D h x ρ hx hR
  exact ratVar_anti_red _ _ hw1 A D hDz hf gn' gd' r' s' hred

/-- **Elementary**, by that antiderivative (`hasElementaryIntegral_rootSum` for the sum over
the roots of `s`). -/
theorem mobRat_elementary (k : ℕ) (a₀ e : UE) (A D : CPoly ℚ)
    (h : mobRatCert k a₀ e = some (A, D))
    {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) : HasElementaryIntegral (UE.val x ρ e) := by
  obtain ⟨hid, hs, hsq, hdeg⟩ := mobRat_anti k a₀ e A D h x ρ hx hR
  rw [hid]
  refine HasElementaryIntegral.add (hasElementaryIntegral_of_deriv _) ?_
  have hrs := hasElementaryIntegral_rootSum _ _ hsq hdeg (ρ (.root k a₀)) hs
  rwa [mul_comm] at hrs

end Mob293

end Uni
