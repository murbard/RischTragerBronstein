import RischTragerBronstein.Mixed.ChebAnti293
import RischTragerBronstein.Mixed.ReadAnti294
import RischTragerBronstein.Rational.LogPartRT

/-!
# (a297, round 19) The antiderivative of `R(w) w′` as expression trees, for any element `w`

A293 (`Mixed/MobAnti293.lean`) integrates an expression read as `(A/D)(w) w′`, `w` the radical of
a Möbius transformation of `x`, by the rational integrator of the library, and leaves the
logarithmic part as the term `(r/s)(w) w′`. Here the same for **any** expression `w` over the
nodes of the integrand, with the logarithms written out when the residues are rational, and with
the antiderivative as a value `Uni.RA232.Anti = (G, [(cᵢ, Dᵢ)])` of expression trees, so that
`Uni.R294.anti_real` states it for the function typed.

* `logs_anti` — in a differential field of characteristic zero, `u′ ≠ 0`, `s` squarefree,
  `deg r < deg s`, `s(u) ≠ 0`, and a log-part certificate with rational residues `cⱼ`
  (`CPoly.logPartCheck`, every `Q` the polynomial `z − cⱼ`):
  `(r/s)(u) u′ = ∑ cⱼ Sⱼ(u)′/Sⱼ(u)`, `Sⱼ(u) ≠ 0`. It is `CPoly.logPartCheck_sound` for the
  derivation rescaled by `1/u′` (for which `u′ = 1`).
* `ratGen_anti` — `f = q (A/D)(u) u′` gives `f = (q (gn(u)/gd(u) + Q(u)))′ + ∑ q cⱼ Sⱼ(u)′/Sⱼ(u)`
  with `(gn, gd, Q, r, s) = CPoly.integrateRational A D` (`Mob293.ratVar_anti`: Hermite's
  reduction, a theorem about the integrator; nothing is differentiated and compared).
* `subX w F` — the tree `F` (no node) with `w` for the variable; `val_subX`.
* `RatRd e w q A D` — **the reading**: in every differential field of characteristic zero with
  `x′ = 1` realizing the nodes of `e`, `⟦e⟧ = q (A/D)(⟦w⟧) ⟦w⟧′` and `⟦w⟧′ ≠ 0`.
  Proved for the two routes of a293 (`mob_rd`, `cheb_rd`: no check at all), and by the checked
  certificate `genChk e w Rx` (`genChk_rd`): the tree `Rx` (no node) is read as `A/D` by
  `Uni.UE.ratOf`, the derivative of `w` is not zero in normal form (`wNZ`), and
  `e / Rx(w) = (q w)′` by the check `REL.exactKQ` of the relation routes (`exactKQ_eq`). That
  last step verifies a change of variable — the derivative of `w`, not of an antiderivative.
* `antiChk A D Lc Fg Fs` — the Boolean check of the trees **shown**: `Fg` (no node) is read by
  `Uni.UE.ratOf` as a fraction equal to `gn/gd + Q` (cross multiplication of coefficient lists),
  the `Fs` as the `Sⱼ`, and the certificate `Lc` is accepted.
* **`ratAnti_ok`** — `RatRd e w q A D` and `antiChk A D Lc Fg Fs` give
  `Uni.R294.AntiOK e (ratAnti w q Lc Fg Fs)`: `⟦e⟧ = G′ + ∑ c D′/D` for
  `G = q · Fg(w)`, `Dⱼ = Fsⱼ(w)`, `c = q cⱼ`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Biquad

namespace A297

/-! ### The logarithmic part with rational residues -/

/-- The value at `c` of a list of coefficients (Horner). -/
def hornerQ (c : ℚ) : CPoly ℚ → ℚ
  | [] => 0
  | a :: p => a + c * hornerQ c p

/-- `S(c, x)`: the coefficients in `x` of the logand at the residue `c`. -/
def sP (c : ℚ) (S : List (CPoly ℚ)) : CPoly ℚ := S.map (hornerQ c)

/-- The certificate of the library for the rational residues `Lc`: the `Q` of the residue `c`
is `z − c`. -/
def toLg (Lc : List (ℚ × List (CPoly ℚ))) : List (LogTerm ℚ) :=
  Lc.map fun p ↦ ⟨[-p.1, 1], p.2⟩

section Abs

variable {E : Type*} [Field E] [CharZero E]

lemma aeval_hornerQ (c : ℚ) : ∀ a : CPoly ℚ, aeval (c : E) (toPoly a) = ((hornerQ c a : ℚ) : E)
  | [] => by simp [hornerQ]
  | a :: p => by
    rw [toPoly_cons, map_add, map_mul, aeval_C, aeval_X, aeval_hornerQ c p, hornerQ, eq_ratCast]
    push_cast
    rfl

lemma eval_ev2 (c : ℚ) (u : E) : ∀ S : List (CPoly ℚ),
    eval u (LP.ev2 (c : E) S) = aeval u (toPoly (sP c S))
  | [] => by simp [sP]
  | a :: p => by
    have ih := eval_ev2 c u p
    rw [LP.ev2_cons, eval_add, eval_C, eval_mul, eval_X, ih, aeval_hornerQ]
    simp only [sP, List.map_cons, toPoly_cons, map_add, map_mul, aeval_C, aeval_X, eq_ratCast]

lemma toPoly_lin (c : ℚ) : toPoly ([-c, 1] : CPoly ℚ) = X - C c := by
  simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, map_neg, map_one, mul_one]
  ring

lemma map_lin (c : ℚ) :
    (toPoly ([-c, 1] : CPoly ℚ)).map (algebraMap ℚ E) = X - C (c : E) := by
  rw [toPoly_lin, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eq_ratCast]

lemma roots_lin [DecidableEq E] (c : ℚ) :
    ((toPoly ([-c, 1] : CPoly ℚ)).map (algebraMap ℚ E)).roots.toFinset = {(c : E)} := by
  rw [map_lin, roots_X_sub_C, Multiset.toFinset_singleton]

lemma splits_lin (c : ℚ) : ((toPoly ([-c, 1] : CPoly ℚ)).map (algebraMap ℚ E)).Splits := by
  rw [map_lin]
  exact Splits.X_sub_C _

/-- **The logarithmic part with rational residues, in the variable `u`**:
`(r/s)(u) u′ = ∑ cⱼ Sⱼ(u)′/Sⱼ(u)`, every `Sⱼ(u)` non-zero. -/
theorem logs_anti [dE : Differential E] (u : E) (hu : u′ ≠ 0) (r s : CPoly ℚ)
    (Lc : List (ℚ × List (CPoly ℚ))) (h : logPartCheck r s (toLg Lc) = true)
    (hsq : Squarefree (toPoly s)) (hdeg : (toPoly r).degree < (toPoly s).degree)
    (hs : aeval u (toPoly s) ≠ 0) :
    aeval u (toPoly r) / aeval u (toPoly s) * u′ =
        (Lc.map fun p ↦ (p.1 : E) * (aeval u (toPoly (sP p.1 p.2)))′ *
          (aeval u (toPoly (sP p.1 p.2)))⁻¹).sum ∧
      ∀ p ∈ Lc, aeval u (toPoly (sP p.1 p.2)) ≠ 0 := by
  classical
  have hx : (rescale dE (u′)⁻¹).deriv u = 1 := by
    rw [rescale_deriv]
    exact inv_mul_cancel₀ hu
  have hR : ∀ a : ℚ, (rescale dE (u′)⁻¹).deriv (algebraMap ℚ E a) = 0 := fun a ↦ by
    rw [rescale_deriv, eq_ratCast, Differential.deriv_ratCast_L, mul_zero]
  have hsplit : ∀ T ∈ toLg Lc, ((toPoly T.Q).map (algebraMap ℚ E)).Splits := fun T hT ↦ by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hT
    exact splits_lin p.1
  obtain ⟨h1, h2⟩ := @logPartCheck_sound ℚ _ _ _ E _ _ (rescale dE (u′)⁻¹) _ r s (toLg Lc) h
    hsq hdeg hR u hx hsplit hs
  have hne : ∀ p ∈ Lc, aeval u (toPoly (sP p.1 p.2)) ≠ 0 := fun p hp ↦ by
    have := (h1 ⟨[-p.1, 1], p.2⟩ (List.mem_map.mpr ⟨p, hp, rfl⟩) (p.1 : E)
      (by rw [roots_lin]; exact Finset.mem_singleton_self _)).2
    rwa [eval_ev2] at this
  refine ⟨?_, hne⟩
  rw [h2, toLg, List.map_map, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp, roots_lin, Finset.sum_singleton, eval_ev2]
  change (p.1 : E) * ((u′)⁻¹ * (aeval u (toPoly (sP p.1 p.2)))′ / _) * u′ = _
  field_simp

/-- **The antiderivative of `q (A/D)(u) u′`**, the logarithms written out: the rational
integrator of the library read at `u` (`Mob293.ratVar_anti`) and `logs_anti`. When the
logarithmic part `r` is zero no certificate is needed (`Lc = []`). -/
theorem ratGen_anti [Differential E] (u f : E) (hu : u′ ≠ 0) (A D : CPoly ℚ)
    (hDz : isZero D = false) (q : ℚ) (hf : f = (q : E) * (P u A / P u D * u′))
    (Lc : List (ℚ × List (CPoly ℚ)))
    (hL : ((isZero (integrateRational A D).r && Lc.isEmpty) ||
      logPartCheck (integrateRational A D).r (integrateRational A D).s (toLg Lc)) = true) :
    f = ((q : E) * (aeval u (toPoly (integrateRational A D).gn) /
            aeval u (toPoly (integrateRational A D).gd) +
          aeval u (toPoly (integrateRational A D).Q)))′ +
        (Lc.map fun p ↦ ((q * p.1 : ℚ) : E) * (aeval u (toPoly (sP p.1 p.2)))′ *
          (aeval u (toPoly (sP p.1 p.2)))⁻¹).sum ∧
      ∀ p ∈ Lc, aeval u (toPoly (sP p.1 p.2)) ≠ 0 := by
  obtain ⟨hid, hs, hsq, hdeg⟩ := Mob293.ratVar_anti u _ hu A D hDz rfl
  have hlog : aeval u (toPoly (integrateRational A D).r) /
        aeval u (toPoly (integrateRational A D).s) * u′ =
        (Lc.map fun p ↦ (p.1 : E) * (aeval u (toPoly (sP p.1 p.2)))′ *
          (aeval u (toPoly (sP p.1 p.2)))⁻¹).sum ∧
      ∀ p ∈ Lc, aeval u (toPoly (sP p.1 p.2)) ≠ 0 := by
    rcases Bool.or_eq_true _ _ ▸ hL with h0 | h1
    · rw [Bool.and_eq_true] at h0
      obtain ⟨hr, hLc⟩ := h0
      rw [(isZero_iff _).mp hr, List.isEmpty_iff.mp hLc]
      simp
    · exact logs_anti u hu _ _ Lc h1 hsq hdeg hs
  refine ⟨?_, hlog.2⟩
  rw [hf, hid, hlog.1, Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero,
    smul_eq_mul, mul_add, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro p _
  push_cast
  ring

end Abs

/-! ### A tree without node read at `w` -/

/-- `F` with `w` for the variable (`F` is meant without node: a node is left as it is). -/
def subX (w : UE) : UE → UE
  | .x => w
  | .cst q => .cst q
  | .add a b => .add (subX w a) (subX w b)
  | .mul a b => .mul (subX w a) (subX w b)
  | .neg a => .neg (subX w a)
  | .inv a => .inv (subX w a)
  | e => e

lemma ratOf_nodes : ∀ (F : UE) (p : CPoly ℚ × CPoly ℚ), ratOf F = some p → F.nodes = []
  | .x, _, _ => rfl
  | .cst _, _, _ => rfl
  | .add a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, -⟩ := Option.bind_eq_some_iff.mp h
    simp [UE.nodes, ratOf_nodes a p₁ h₁, ratOf_nodes b p₂ h₂]
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, -⟩ := Option.bind_eq_some_iff.mp h
    simp [UE.nodes, ratOf_nodes a p₁ h₁, ratOf_nodes b p₂ h₂]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, -⟩ := Option.bind_eq_some_iff.mp h
    simp [UE.nodes, ratOf_nodes a p₁ h₁]
  | .inv a, p, h => by
    obtain ⟨p₁, h₁, -⟩ := Option.bind_eq_some_iff.mp h
    simp [UE.nodes, ratOf_nodes a p₁ h₁]
  | .root _ _, _, h => by simp [ratOf] at h
  | .exp _, _, h => by simp [ratOf] at h
  | .log _, _, h => by simp [ratOf] at h
  | .atan _, _, h => by simp [ratOf] at h

lemma subX_nodes (w : UE) : ∀ F : UE, F.nodes = [] → ∀ n ∈ (subX w F).nodes, n ∈ w.nodes
  | .x, _, n, hn => hn
  | .cst _, _, n, hn => by simp [subX, UE.nodes] at hn
  | .add a b, h, n, hn => by
    simp only [UE.nodes, List.append_eq_nil_iff] at h
    simp only [subX, UE.nodes, List.mem_append] at hn
    exact hn.elim (subX_nodes w a h.1 n) (subX_nodes w b h.2 n)
  | .mul a b, h, n, hn => by
    simp only [UE.nodes, List.append_eq_nil_iff] at h
    simp only [subX, UE.nodes, List.mem_append] at hn
    exact hn.elim (subX_nodes w a h.1 n) (subX_nodes w b h.2 n)
  | .neg a, h, n, hn => subX_nodes w a h n hn
  | .inv a, h, n, hn => subX_nodes w a h n hn
  | .root _ _, h, _, _ => by simp [UE.nodes] at h
  | .exp _, h, _, _ => by simp [UE.nodes] at h
  | .log _, h, _, _ => by simp [UE.nodes] at h
  | .atan _, h, _, _ => by simp [UE.nodes] at h

lemma val_subX {E : Type*} [Field E] (x : E) (ρ : UE → E) (w : UE) :
    ∀ F : UE, F.nodes = [] → UE.val x ρ (subX w F) = UE.val (UE.val x ρ w) ρ F
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, h => by
    simp only [UE.nodes, List.append_eq_nil_iff] at h
    simp only [subX, UE.val, val_subX x ρ w a h.1, val_subX x ρ w b h.2]
  | .mul a b, h => by
    simp only [UE.nodes, List.append_eq_nil_iff] at h
    simp only [subX, UE.val, val_subX x ρ w a h.1, val_subX x ρ w b h.2]
  | .neg a, h => by
    simp only [UE.nodes] at h
    simp only [subX, UE.val, val_subX x ρ w a h]
  | .inv a, h => by
    simp only [UE.nodes] at h
    simp only [subX, UE.val, val_subX x ρ w a h]
  | .root _ _, h => by simp [UE.nodes] at h
  | .exp _, h => by simp [UE.nodes] at h
  | .log _, h => by simp [UE.nodes] at h
  | .atan _, h => by simp [UE.nodes] at h

/-- The value of a tree read by `Uni.UE.ratOf`, at `w`. -/
lemma val_subX_rat {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (w F : UE) (p : CPoly ℚ × CPoly ℚ) (h : ratOf F = some p) (hw : (UE.val x ρ w)′ ≠ 0) :
    UE.val x ρ (subX w F) = P (UE.val x ρ w) p.1 / P (UE.val x ρ w) p.2 := by
  rw [val_subX x ρ w F (ratOf_nodes F p h)]
  exact ratOf_val _ ρ (Mob293.P_ne_of_deriv _ hw) F p h

/-! ### The reading `⟦e⟧ = q (A/D)(⟦w⟧) ⟦w⟧′` -/

/-- **The reading**: in every differential field of characteristic zero with `x′ = 1` realizing
the nodes of `e`, `⟦e⟧ = q (A/D)(⟦w⟧) ⟦w⟧′`, and `⟦w⟧′ ≠ 0`. -/
def RatRd (e w : UE) (q : ℚ) (A D : CPoly ℚ) : Prop :=
  ∀ {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E),
    x′ = 1 → Realizes x ρ e →
      UE.val x ρ e = (q : E) * (P (UE.val x ρ w) A / P (UE.val x ρ w) D * (UE.val x ρ w)′) ∧
        (UE.val x ρ w)′ ≠ 0

/-- The route of a293 for one radical of a Möbius transformation of `x`: no check. -/
theorem mob_rd (k : ℕ) (a₀ e : UE) (A D : CPoly ℚ) (h : Mob293.mobRatCert k a₀ e = some (A, D)) :
    RatRd e (.root k a₀) 1 A D := fun x ρ hx hR ↦ by
  obtain ⟨hf, hw, -⟩ := Mob293.mobRat_reading k a₀ e A D h x ρ hx hR
  exact ⟨by rw [Rat.cast_one, one_mul]; exact hf, hw⟩

/-- The tree of `x^g · r` (the element `w` of the Chebyshev route of a293). -/
def chebW (p : ChebPlan) : UE := .mul (zpU .x p.g) p.r

/-- The Chebyshev route of a293: no check. -/
theorem cheb_rd (e : UE) (p : ChebPlan) (A D : CPoly ℚ)
    (h : Cheb293.chebRatCert e = some (p, A, D)) : RatRd e (chebW p) 1 A D := fun x ρ hx hR ↦ by
  obtain ⟨hf, hw, -⟩ := Cheb293.chebRat_reading e p A D h x ρ hx hR
  have hv : UE.val x ρ (chebW p) = x ^ p.g * ρ p.r := by
    simp only [chebW, UE.val, zpU_val]
    rfl
  rw [hv]
  exact ⟨by rw [Rat.cast_one, one_mul]; exact hf, hw⟩

/-! ### The reading by a checked certificate -/

section Chk

open LD AX RTX REL

/-- **The derivative of `w` is not zero**, in the normal form of the derivative (`AX.dnf`) over
the nodes of `e`: its numerator is known non-zero (`RTX.nzE`, `AX.nzT`). -/
def wNZ (e w : UE) : Bool :=
  w.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    match dnf (UE.x :: e.nodes) (fun j ↦ (flK e 8).getD j false) (clE e)
        (fun P ↦ nzE e (fun j ↦ (flK e 8).getD j false) P ||
          nzT e (fun j ↦ (flK e 8).getD j false) 8 P)
        (smE e (fun j ↦ (flK e 8).getD j false)) w with
    | some rs =>
      nzE e (fun j ↦ (flK e 8).getD j false) rs.2.1 ||
        nzT e (fun j ↦ (flK e 8).getD j false) 8 rs.2.1
    | none => false

lemma wNZ_nodes {e w : UE} (h : wNZ e w = true) : ∀ n ∈ w.nodes, n ∈ e.nodes := by
  unfold wNZ at h
  rw [Bool.and_eq_true] at h
  simpa [List.all_eq_true] using h.1

lemma wNZ_ne {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e w : UE) (hR : Realizes x ρ e) (hx : x′ = 1) (h : wNZ e w = true) :
    (UE.val x ρ w)′ ≠ 0 := by
  have hF := wNZ_nodes h
  unfold wNZ at h
  rw [Bool.and_eq_true] at h
  replace h := h.2
  have hfl := flK_ok x ρ e hR hx 8
  have hcl := pev_clE x ρ e hR hx
  have hX : ∀ P, (nzE e (fun j ↦ (flK e 8).getD j false) P ||
      nzT e (fun j ↦ (flK e 8).getD j false) 8 P) = true →
      pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := fun P hP ↦ by
    rcases Bool.or_eq_true _ _ ▸ hP with hP | hP
    · exact nzE_ne x ρ e hR hx _ hfl P hP
    · exact nzT_ne x ρ e hR hx _ hfl 8 P hP
  have hsm := smE_ok x ρ e hR hx _ hfl
  split at h
  · next rr hd =>
    obtain ⟨-, ⟨n₂, q₂⟩, -, hdv⟩ := dnf_val x ρ _ _ _ _ hfl hcl _ hsm e hR hx hX w rr hF hd
    rw [hdv]
    simp only [AX.ev]
    exact mul_ne_zero (hX _ h) (inv_ne_zero (mul_ne_zero (mev_ne_zero _ _ _ hfl n₂) q₂))
  · cases h

/-- The nodes of `e'` among those of `e`: a realization of `e` is one of `e'`. -/
lemma realizes_sub {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e e' : UE) (hs : ∀ n ∈ e'.nodes, n ∈ e.nodes) (hR : Realizes x ρ e) : Realizes x ρ e' :=
  ⟨fun n a h ↦ hR.1 n a (hs _ h), fun a h ↦ hR.2.1 a (hs _ h),
    fun a h ↦ hR.2.2.1 a (hs _ h), fun a h ↦ hR.2.2.2.1 a (hs _ h),
    fun c h ↦ hR.2.2.2.2 c (hs _ h)⟩

/-- **The checked certificate of a reading**: `Rx` a tree without node read as `A/D`
(`Uni.UE.ratOf`), `A` not zero, the derivative of `w` not zero (`wNZ`), and `e / Rx(w) = (q w)′` by
the check `REL.exactKQ` of the relation routes. The value: `(q, A, D)`. -/
def genChk (e w Rx : UE) : Option (ℚ × CPoly ℚ × CPoly ℚ) :=
  match ratOf Rx with
  | some AD =>
    if !isZero AD.1 && wNZ e w then
      (exactKQ (.mul e (.inv (subX w Rx))) w).map fun q ↦ (q, AD.1, AD.2)
    else none
  | none => none

/-- **A value of `genChk` is a reading**: `⟦e⟧ = q (A/D)(⟦w⟧) ⟦w⟧′`, `⟦w⟧′ ≠ 0`, `D ≠ 0`. -/
theorem genChk_rd (e w Rx : UE) (q : ℚ) (A D : CPoly ℚ)
    (h : genChk e w Rx = some (q, A, D)) : RatRd e w q A D ∧ isZero D = false := by
  unfold genChk at h
  split at h
  · next AD hAD =>
    split_ifs at h with hc
    rw [Bool.and_eq_true] at hc
    obtain ⟨hA, hnz⟩ := hc
    obtain ⟨q', hq', hq⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl, rfl⟩ := hq
    refine ⟨fun x ρ hx hR ↦ ?_, ratOf_den _ _ hAD⟩
    have hw := wNZ_ne x ρ e w hR hx hnz
    have hwn := wNZ_nodes hnz
    have hR2 : Realizes x ρ (.mul e (.inv (subX w Rx))) :=
      realizes_sub x ρ e _ (fun n hn ↦ by
        simp only [UE.nodes, List.mem_append] at hn
        exact hn.elim id fun h' ↦ hwn n (subX_nodes w Rx (ratOf_nodes Rx _ hAD) n h')) hR
    have h1 := exactKQ_eq x ρ _ w q' hR2 hx hq'
    have hv := val_subX_rat x ρ w Rx _ hAD hw
    have hPA : P (UE.val x ρ w) AD.1 ≠ 0 :=
      Mob293.P_ne_of_deriv _ hw _ (by simpa using hA)
    have hPD : P (UE.val x ρ w) AD.2 ≠ 0 := Mob293.P_ne_of_deriv _ hw _ (ratOf_den _ _ hAD)
    refine ⟨?_, hw⟩
    simp only [UE.val] at h1
    rw [hv, Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero,
      smul_eq_mul] at h1
    field_simp at h1 ⊢
    linear_combination h1
  · cases h

end Chk

/-! ### The trees shown, and the theorem -/

/-- **The check of the trees shown** for `∫ q (A/D)(w) w′`: `D` not zero; the certificate `Lc`
of rational residues is accepted for the logarithmic part of `CPoly.integrateRational A D` (or
that part is zero and `Lc` is empty); the tree `Fg` (no node) is read by `Uni.UE.ratOf` as a
fraction equal to `gn/gd + Q` (cross multiplication of the lists of coefficients); the trees
`Fs` are read as the logands `Sⱼ` of the certificate. -/
def antiChk (A D : CPoly ℚ) (Lc : List (ℚ × List (CPoly ℚ))) (Fg : UE) (Fs : List UE) : Bool :=
  !isZero D &&
  ((isZero (integrateRational A D).r && Lc.isEmpty) ||
    logPartCheck (integrateRational A D).r (integrateRational A D).s (toLg Lc)) &&
  (match ratOf Fg with
   | some p => Mob293.crossOK
      (CPoly.add (integrateRational A D).gn
        (CPoly.mul (integrateRational A D).Q (integrateRational A D).gd))
      (integrateRational A D).gd p.1 p.2
   | none => false) &&
  decide (Fs.length = Lc.length) &&
  (List.zip Lc Fs).all fun t ↦
    match ratOf t.2 with
    | some p => Mob293.crossOK (sP t.1.1 t.1.2) [1] p.1 p.2
    | none => false

/-- **The antiderivative shown**: `G = q · Fg(w)`, and `(q cⱼ, Fsⱼ(w))` for the logarithms. -/
def ratAnti (w : UE) (q : ℚ) (Lc : List (ℚ × List (CPoly ℚ))) (Fg : UE) (Fs : List UE) :
    RA232.Anti :=
  (.mul (.cst q) (subX w Fg), (List.zip Lc Fs).map fun t ↦ (q * t.1.1, subX w t.2))

lemma ratAnti_nodes (w : UE) (q : ℚ) (A D : CPoly ℚ) (Lc : List (ℚ × List (CPoly ℚ)))
    (Fg : UE) (Fs : List UE) (h : antiChk A D Lc Fg Fs = true) :
    (∀ n ∈ (ratAnti w q Lc Fg Fs).1.nodes, n ∈ w.nodes) ∧
      ∀ p ∈ (ratAnti w q Lc Fg Fs).2, ∀ n ∈ p.2.nodes, n ∈ w.nodes := by
  simp only [antiChk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨-, -⟩, hg⟩, -⟩, hs⟩ := h
  constructor
  · intro n hn
    split at hg
    · next p hp =>
      simp only [ratAnti, UE.nodes, List.nil_append] at hn
      exact subX_nodes w Fg (ratOf_nodes Fg p hp) n hn
    · cases hg
  · intro p hp n hn
    simp only [ratAnti, List.mem_map] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    have := hs t ht
    split at this
    · next p' hp' => exact subX_nodes w t.2 (ratOf_nodes t.2 p' hp') n hn
    · cases this

section Main

variable {E : Type} [Field E] [CharZero E] [Differential E]

/-- The sums of the logarithmic terms: the one of the trees shown is the one of the
certificate. -/
lemma logs_zip (x : E) (ρ : UE → E) (w : UE) (q : ℚ) (hw : (UE.val x ρ w)′ ≠ 0) :
    ∀ (Lc : List (ℚ × List (CPoly ℚ))) (Fs : List UE), Fs.length = Lc.length →
      (∀ t ∈ List.zip Lc Fs, (match ratOf t.2 with
        | some p => Mob293.crossOK (sP t.1.1 t.1.2) [1] p.1 p.2
        | none => false) = true) →
      (((List.zip Lc Fs).map fun t ↦ (q * t.1.1, subX w t.2)).map fun p : ℚ × UE ↦
          (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹) =
        Lc.map fun p ↦ ((q * p.1 : ℚ) : E) * (aeval (UE.val x ρ w) (toPoly (sP p.1 p.2)))′ *
          (aeval (UE.val x ρ w) (toPoly (sP p.1 p.2)))⁻¹
  | [], Fs, hl, _ => by
    cases Fs with
    | nil => rfl
    | cons _ _ => cases hl
  | c :: Lc, Fs, hl, hz => by
    cases Fs with
    | nil => cases hl
    | cons F Fs =>
      simp only [List.zip_cons_cons, List.map_cons]
      have h0 := hz (c, F) (by simp)
      have ih := logs_zip x ρ w q hw Lc Fs (by simpa using hl)
        (fun t ht ↦ hz t (by simp [ht]))
      rw [ih]
      congr 1
      split at h0
      · next p hp =>
        have hv := val_subX_rat x ρ w F p hp hw
        have hne : ∀ q : CPoly ℚ, isZero q = false → aeval (UE.val x ρ w) (toPoly q) ≠ 0 :=
          fun q hq ↦ Mob293.P_ne_of_deriv _ hw q hq
        have e1 := Mob293.crossOK_val h0 (UE.val x ρ w) (by simp)
          (hne p.2 (Mob293.crossOK_den h0))
        have hF : UE.val x ρ (subX w F) = aeval (UE.val x ρ w) (toPoly (sP c.1 c.2)) := by
          rw [hv]
          simp only [P]
          rw [← e1]
          simp
        rw [hF]
      · cases h0

/-- **The trees shown are an antiderivative**: for a reading `RatRd e w q A D` and trees
accepted by `antiChk`, `⟦e⟧ = G′ + ∑ c D′/D` for `(G, [(c, D)]) = ratAnti w q Lc Fg Fs`, in
every differential field of characteristic zero with `x′ = 1` realizing the nodes of `e`. -/
theorem ratAnti_ok (e w : UE) (q : ℚ) (A D : CPoly ℚ) (hrd : RatRd e w q A D)
    (Lc : List (ℚ × List (CPoly ℚ))) (Fg : UE) (Fs : List UE)
    (h : antiChk A D Lc Fg Fs = true) : R294.AntiOK e (ratAnti w q Lc Fg Fs) := by
  intro E _ _ _ x ρ hx hR
  obtain ⟨hf, hw⟩ := hrd x ρ hx hR
  simp only [antiChk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hD, hL⟩, hg⟩, hlen⟩, hs⟩ := h
  have hDz : isZero D = false := by simpa using hD
  obtain ⟨hid, -⟩ := ratGen_anti (UE.val x ρ w) _ hw A D hDz q hf Lc (by simpa using hL)
  have hne : ∀ q : CPoly ℚ, isZero q = false → aeval (UE.val x ρ w) (toPoly q) ≠ 0 :=
    fun q hq ↦ Mob293.P_ne_of_deriv _ hw q hq
  have hgd := Mob293.aeval_ne_of_deriv (UE.val x ρ w) hw _ (Mob293.intRat_gd_ne A D hDz)
  rw [hid]
  simp only [ratAnti]
  rw [logs_zip x ρ w q hw Lc Fs (by simpa using hlen) hs]
  congr 2
  split at hg
  · next p hp =>
    have hv := val_subX_rat x ρ w Fg p hp hw
    have e1 := Mob293.crossOK_val hg (UE.val x ρ w) hgd (hne p.2 (Mob293.crossOK_den hg))
    simp only [UE.val]
    rw [hv]
    simp only [P]
    rw [← e1]
    simp only [toPoly_add, toPoly_mul, map_add, map_mul]
    field_simp
  · cases hg

end Main

end A297

end Uni
