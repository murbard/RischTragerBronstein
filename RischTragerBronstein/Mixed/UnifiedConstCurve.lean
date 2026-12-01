import RischTragerBronstein.Mixed.SupFrontHint
import RischTragerBronstein.Mixed.UnifiedSupG
import RischTragerBronstein.Mixed.UnifiedSubE

/-!
# A square root over an exponential on a curve with constant coefficients

`∫ g(eˣ) dx` with `g(v)` algebraic over `ℚ(v)` is `∫ g(v)/v dv`: an integral on a curve over `ℚ`,
where the question of the Mordell–Weil exception (`N·Δ + μ·δ₀ ~ 0` in `kxDecide`) is the
torsion of one class over a number field. The total deciders answer it, but through
`torsOracle`, whose order search does not end within the limits in genus `2`
(`∫ √(e⁵ˣ − eˣ + 1)/(eˣ − 1) dx`: orders `71`, `237` modulo `5`, `11`). Here the same front end
with the oracle by proposal (`supPtsFrontH`, `TorsHint.lean`):

* `Curves.MT.Front.kumSupPtsH`, **`kumSupPtsH_spec`** (the statement of `kumSupPts_spec`),
  `certRNH`, **`rawSoundN_certH`** (`RawSoundN`: the raw form used by `Prep.run_spec`);
* `Uni.uDecideSH`: an expression in `x` and one radical of a polynomial, read on its curve
  (`Prep.rad`) and decided by `certRNH` over the field of the ordinates of the rational poles
  (`ordField`: `ℚ`, or `ℚ` with at most two square roots adjoined);
  **`uDecideSH_spec`**, in the shape of `uDecideS_spec`;
* `Uni.uDecideE0G D`: `e = g(exp x)` decided as `g(v)/v` by any decider `D`
  (**`uDecideE0G_spec`**: `uDecideE0_spec` with `subG_spec`);
* `Uni.uDecideCH = uDecideE0G uDecideSH`, **`uDecideCH_spec`**.
-/

set_option linter.unusedSectionVars false

open Polynomial Differential IntermediateField

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC GenAnti

universe u

/-- Poles at points with coordinates in the number field, the torsion oracle by proposal. -/
def kumSupPtsH (M p : CPoly ℚ) (n : ℕ) (e : EE) (B np maxOrd : ℕ) : Option Bool :=
  (kumData n p e).bind fun AD ↦ supPtsFrontH M p n AD.1 AD.2 B np maxOrd

theorem kumSupPtsH_spec {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
    [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (M p : CPoly ℚ) (n : ℕ) (e : EE) (B np maxOrd : ℕ) (ans : Bool)
    (h : kumSupPtsH M p n e B np maxOrd = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  have hM : Irreducible (toPoly M) := by unfold supPtsFrontH at hf; exact irred_of_dite hf
  exact kum_transfer n p e A D hd M hM ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      supPtsFrontH_specI hC x y hx M p n hy hg A D B np maxOrd (@ι0) ans hf) T hn hgen

/-- **The field of the ordinates** above the rational poles of `t` on `yⁿ = p`: the `n`-th
roots of the values of `p` at the rational roots of the denominator are adjoined to `ℚ`
(`Sup.extNth`, as the tool does for an algebraic input; an untrusted construction: the front
end checks that the polynomial is irreducible, and answers only when the field suffices). -/
def ordField (n : ℕ) (p : CPoly ℚ) (t : EE) : CPoly ℚ :=
  match kumData n p t with
  | some AD =>
    let vals := (((ratRootsF AD.2).map (Kron.evalC p)).filter fun v ↦ decide (v ≠ 0)).dedup
    if vals.length ≤ 2 then Sup.extNth n vals [0, 1] else [0, 1]
  | none => [0, 1]

/-- **The run of `kumSupPtsH` on a radical curve** (raw form), over the field `ordField`. -/
def certRNH (B np maxOrd : ℕ) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (0 < n) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf then
    kumSupPtsH (ordField n p t) p n t B np maxOrd
  else none

theorem rawSoundN_certH (B np maxOrd : ℕ) : RawSoundN.{u} (certRNH B np maxOrd) := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNH at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hn, hsqc⟩, hlen⟩, hnf⟩ := hok
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  exact raw_of_tree n hn p hsq hdeg t hnf d
    (fun T hn' hg' ↦ kumSupPtsH_spec _ p n t B np maxOrd d h T hn' hg') hC hconst x y hx hy hgen

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front

/-- **One radical of a polynomial with poles at rational points, the torsion oracle by
proposal**, over the field of the ordinates (`ordField`): the primes below `40`, the first `4`
of good reduction where the reduced order is at most `400`. -/
def uDecideSH (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run (certRNH 40 4 400) e
  | _ => none

universe u

/-- **`uDecideSH` is correct.** -/
theorem uDecideSH_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideSH e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSH at h
  split at h
  · exact Prep.run_spec _ (rawSoundN_certH 40 4 400) _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **`e = g(exp x)`, decided as `g(v)/v` by the decider `D`** (`uDecideE0` for any decider). -/
def uDecideE0G (D : UE → Option Bool) (e : UE) : Option Bool :=
  if decide (tauE (sigE e) = e) && decide (UE.exp .x ∈ e.nodes) &&
      decide (UE.log .x ∉ (sigE e).nodes) && rootsPos (sigE e) then
    D (expSubE e)
  else none

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the clauses of `Realizes` for the rescaled derivation, then the subfield
/-- **`uDecideE0G` is correct**, for every decider correct in the shape of `uDecideS_spec`
(the proof of `uDecideE0_spec`, with `subG_spec` in place of `sub_spec`). -/
theorem uDecideE0G_spec (D : UE → Option Bool)
    (hD : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → Realizes x ρ e₀ → Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (e : UE) (ans : Bool) (h : uDecideE0G D e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideE0G at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hts, hexp⟩, hnl⟩, hroots⟩ := hchk
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
  obtain ⟨hv', hv0⟩ := hRe .x hexp
  have hv1 : (ρ (.exp .x))′ = ρ (.exp .x) := by
    rw [hv']
    show x′ * ρ (.exp .x) = ρ (.exp .x)
    rw [hx, one_mul]
  have hc0 : (ρ (.exp .x))⁻¹ ≠ 0 := inv_ne_zero hv0
  have hd : ∀ z : E, (rescale dE (ρ (.exp .x))⁻¹).deriv z = (ρ (.exp .x))⁻¹ * z′ := fun z ↦ rfl
  have hB := valE_tau x ρ
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE (ρ (.exp .x))⁻¹) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE (ρ (.exp .x))⁻¹) (fun a ↦ by
      change (ρ (.exp .x))⁻¹ * dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′)
      rw [show dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE (ρ (.exp .x))⁻¹).deriv z = 0 →
      z ∈ Set.range (algebraMap Kc E) := fun z hz ↦ by
    rw [hd] at hz
    exact hconst z ((mul_eq_zero.mp hz).resolve_left hc0)
  have hu : (rescale dE (ρ (.exp .x))⁻¹).deriv (ρ (.exp .x)) = 1 := by
    rw [hd, hv1, inv_mul_cancel₀ hv0]
  have hmem : ∀ n, n ∈ (sigE e).nodes → tauE n ∈ e.nodes := fun n hn ↦ by
    rcases tauE_nodes _ n hn with rfl | h'
    · exact absurd hn hnl
    · rwa [hts] at h'
  -- the nodes of the reading realize it for the rescaled derivation
  have hR' : @Realizes E _ _ (rescale dE (ρ (.exp .x))⁻¹) (ρ (.exp .x))
      (fun n ↦ UE.val x ρ (tauE n)) (sigE e) := by
    refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun c hn hc P hP ↦ ?_⟩
    · have := hRr k (tauE a) (hmem _ hn)
      show ρ (.root k (tauE a)) ^ k = _
      rw [hB a]
      exact this
    · have := hRe (tauE a) (hmem _ hn)
      show (rescale dE (ρ (.exp .x))⁻¹).deriv (ρ (.exp (tauE a))) =
          (rescale dE (ρ (.exp .x))⁻¹).deriv
            (UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a) * ρ (.exp (tauE a)) ∧
        ρ (.exp (tauE a)) ≠ 0
      rw [hB a, hd, hd]
      exact ⟨by rw [this.1]; ring, this.2⟩
    · have ha : a ≠ .x := fun h0 ↦ hnl (h0 ▸ hn)
      have e2 : tauE (.log a) = .log (tauE a) := by simp [tauE, ha]
      have h' := hmem _ hn
      rw [e2] at h'
      have := hRl (tauE a) h'
      show (rescale dE (ρ (.exp .x))⁻¹).deriv (UE.val x ρ (tauE (.log a))) =
          (rescale dE (ρ (.exp .x))⁻¹).deriv
            (UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a) /
          UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a ∧
        UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a ≠ 0
      rw [e2, hB a, hd, hd]
      show (ρ (.exp .x))⁻¹ * (ρ (.log (tauE a)))′ =
          (ρ (.exp .x))⁻¹ * (UE.val x ρ (tauE a))′ / UE.val x ρ (tauE a) ∧
        UE.val x ρ (tauE a) ≠ 0
      exact ⟨by rw [this.1]; ring, this.2⟩
    · have := hRa (tauE a) (hmem _ hn)
      show (rescale dE (ρ (.exp .x))⁻¹).deriv (ρ (.atan (tauE a))) =
          (rescale dE (ρ (.exp .x))⁻¹).deriv
            (UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a) /
          (1 + UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a ^ 2) ∧
        1 + UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a ^ 2 ≠ 0
      rw [hB a, hd, hd]
      exact ⟨by rw [this.1]; ring, this.2⟩
    · have ha : UE.cst c ≠ .x := fun h0 ↦ by cases h0
      have e2 : tauE (.log (.cst c)) = .log (.cst c) := by simp [tauE]
      have h' := hmem _ hn
      rw [e2] at h'
      have := hRt c h' hc P hP
      show P.eval₂ (algebraMap ℚ E) (UE.val x ρ (tauE (.log (.cst c)))) ≠ 0
      rw [e2]
      exact this
  have hnodes0 : (expSubE e).nodes = (sigE e).nodes := by simp [expSubE, nodes]
  have hR0 : @Realizes E _ _ (rescale dE (ρ (.exp .x))⁻¹) (ρ (.exp .x))
      (fun n ↦ UE.val x ρ (tauE n)) (expSubE e) :=
    @realizes_mono E _ (rescale dE (ρ (.exp .x))⁻¹) _ _ _ _ _
      (fun n hn ↦ by rw [← hnodes0]; exact hn) hR'
  have hroots0 : rootsPos (expSubE e) = true := by
    unfold rootsPos at hroots ⊢
    rw [hnodes0]
    exact hroots
  have key := @subG_spec Kc E _ _ _ _ (rescale dE (ρ (.exp .x))⁻¹) hDA _ _ (expSubE e)
    ans (hD (expSubE e) ans h) hroots0 hC hconst' (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) hu hR0 x (ρ (.exp .x))
    (subset_adjoin Kc _ (Or.inl rfl))
    (Or.inr <| Or.inl ⟨by
      show (ρ (.exp .x))⁻¹ * dE.deriv x =
        (rescale dE (ρ (.exp .x))⁻¹).deriv (ρ (.exp .x)) / ρ (.exp .x)
      rw [hu]
      show (ρ (.exp .x))⁻¹ * x′ = 1 / ρ (.exp .x)
      rw [hx, mul_one, one_div], hv0⟩)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      rintro w (rfl | ⟨n, hn, rfl⟩)
      · exact subset_adjoin Kc _ (Or.inl rfl)
      · have hn' : n ∈ (tauE (sigE e)).nodes := by rw [hts]; exact hn
        rcases nodesE_tau x ρ _ n hn' with rfl | ⟨n', hn'', e'⟩
        · exact subset_adjoin Kc _ (Or.inr (Or.inl rfl))
        · rw [← hnodes0] at hn''
          exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨n', hn'', e'⟩)))
  have hval : UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) (expSubE e) =
      (ρ (.exp .x))⁻¹ * UE.val x ρ e := by
    show (UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) .x)⁻¹ *
      UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) (sigE e) = _
    rw [hB (sigE e), hts]
    rfl
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE (ρ (.exp .x))⁻¹ _ hc0

/-- **A square root over `exp x` on a curve with constant coefficients**: `g(exp x)` as
`g(v)/v`, decided on the curve with the torsion oracle by proposal. -/
def uDecideCH (e : UE) : Option Bool := uDecideE0G uDecideSH e

/-- **`uDecideCH` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideCH_spec (e : UE) (ans : Bool) (h : uDecideCH e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideE0G_spec uDecideSH
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideSH_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
