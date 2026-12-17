import RischTragerBronstein.Mixed.TrigNestMu
import RischTragerBronstein.Mixed.UnifiedConstCurve

/-!
# Sines and cosines of exponentials with constant offsets: `e` as a transcendental constant (a144)

`sin(e^{x+1}) cos eˣ`, `cos(e·eˣ) sin eˣ`: with `v = exp x` the exponential `exp(x + 1)` is
`μ v`, `μ = e` a constant, and the integrand `sin(μ v) cos v` is elementary or not according to
the value of `μ` (`μ = 1` gives `sin v cos v`). Read in `v` (`dx = dv/v`), the integrand is an
expression in `v`, `exp(i μ v)`, `exp(i v)`, `i`, `μ`: exponentials of polynomials over
`ℚ(i)(μ)`, decided by a136's `shE`/`shEE` (`Tower.decideExp`, `Tower.decideExpExp` over the
computable field `ℚ(i)(μ)`, the exponents independent over `ℤ`) when `μ` is transcendental over
`ℚ` (`UOKS`; `Realizes` asks of the node `US.mu η` only `μ′ = 0`, `μ ≠ 0`, so it may stand for
`exp(h)`, `h` rational: transcendental by the Hermite–Lindemann theorem, a hypothesis of the
theorem, not an axiom).

* `subGM_spec`: `subG_spec` (the decision in the subfield of the expression) for a decision that
  is correct on the realizations with `μ` transcendental;
* `uDecideE0M` (`uDecideE0M_spec`): `uDecideE0G` (`e = g(exp x)` decided as `g(v)/v`) for such a
  decider;
* `emInner` (**`emInner_ok : UOKS η (emInner η)`**): one or two exponentials beside `i`, `μ`;
  `emDecide = uDecideE0M η emInner`, **`emDecide_ok : UOKS η (emDecide η)`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

section Sub

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- instances on a subfield
/-- **`subG_spec` for a decision correct when `μ` is transcendental.** -/
theorem subGM_spec (η : ℚ) (e₀ : UE) (ans : Bool)
    (hD : ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → Realizes x ρ e₀ → Gen K' x ρ e₀ →
      Transcendental ℚ (ρ (US.mu η)) →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (hk : rootsPos e₀ = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e₀)
    (hμm : US.mu η ∈ e₀.nodes) (hμ : Transcendental ℚ (ρ (US.mu η)))
    (θ a : E) (ha : a ∈ adjoin Kc (insert x (ρ '' {s | s ∈ e₀.nodes})))
    (hθ : (θ′ = a′ * θ ∧ θ ≠ 0) ∨ (θ′ = a′ / a ∧ a ≠ 0) ∨
      (θ′ = a′ / (1 + a ^ 2) ∧ 1 + a ^ 2 ≠ 0) ∨ θ′ = a′ * (1 + θ ^ 2) ∨
      (∃ k : ℕ, 0 < k ∧ θ ^ k = a))
    (hgen : ∀ z : E, z ∈ adjoin Kc (insert θ (insert x (ρ '' {s | s ∈ e₀.nodes})))) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set E, S = insert x (ρ '' {s | s ∈ e₀.nodes}) := ⟨_, rfl⟩
  rw [← hS] at ha hgen
  obtain ⟨N, hN⟩ : ∃ N : IntermediateField Kc E, N = adjoin Kc S := ⟨_, rfl⟩
  have hxN : x ∈ N := by rw [hN, hS]; exact subset_adjoin Kc _ (Or.inl rfl)
  have hnN : ∀ n ∈ e₀.nodes, ρ n ∈ N := fun n hn ↦ by
    rw [hN, hS]; exact subset_adjoin Kc _ (Or.inr ⟨n, hn, rfl⟩)
  have hx'N : x′ ∈ N := by rw [hx]; exact one_mem _
  have hNc : DerivClosed N := by
    have h := (derivClosed_bot (F := Kc) (K := E)).adjoin_set S (by
      intro w hw
      refine (le_sup_right : adjoin Kc S ≤ ⊥ ⊔ adjoin Kc S) ?_
      rw [← hN]
      rw [hS] at hw
      rcases hw with rfl | ⟨n, hn, rfl⟩
      · exact hx'N
      · exact node_deriv_mem N x ρ hxN hx'N e₀ hR hk hnN e₀ (fun _ hs ↦ hs) n hn)
    rwa [bot_sup_eq, ← hN] at h
  letI : Differential N := differentialOfDerivClosed hNc
  haveI : DifferentialAlgebra N E := differentialAlgebra_of_derivClosed hNc
  haveI : DifferentialAlgebra Kc N := ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := E) k)⟩
  haveI : CharZero N := charZero_of_injective_algebraMap (algebraMap Kc N).injective
  obtain ⟨x', hx'def⟩ : ∃ x' : N, (x' : E) = x := ⟨⟨x, hxN⟩, rfl⟩
  obtain ⟨ρN, hρN⟩ : ∃ ρN : UE → N, ∀ n ∈ e₀.nodes, ((ρN n : N) : E) = ρ n :=
    ⟨fun n ↦ if hn : ρ n ∈ N then ⟨ρ n, hn⟩ else 0, fun n hn ↦ by
      simp only [dif_pos (hnN n hn)]⟩
  have hvalN : ∀ m : UE, (∀ n ∈ m.nodes, n ∈ e₀.nodes) →
      ((UE.val x' ρN m : N) : E) = UE.val x ρ m := fun m hm ↦ by
    have := val_map (algebraMap N E) x' ρN ρ m fun s hs ↦ (hρN s (hm s hs)).symm
    rw [← hx'def]
    exact this.symm
  have hsubn : ∀ (n : UE), n ∈ e₀.nodes → ∀ s ∈ n.nodes, s ∈ e₀.nodes := fun n hn s hs ↦
    nodes_sub e₀ n hn s hs
  have harg : ∀ (c : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (c a).nodes) → c a ∈ e₀.nodes →
      ∀ s ∈ a.nodes, s ∈ e₀.nodes := fun c a hc hn s hs ↦ hsubn _ hn s (hc s hs)
  have hx1 : x'′ = 1 := Subtype.ext (by
    show ((x' : N) : E)′ = 1
    rw [hx'def, hx])
  -- the realization in `N`
  have hRN : Realizes x' ρN e₀ := by
    refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun c hn hc P hP ↦ ?_⟩
    · apply Subtype.ext
      show ((ρN (.root k a) : N) : E) ^ k = ((UE.val x' ρN a : N) : E)
      rw [hρN _ hn, hvalN a (harg (UE.root k) a
        (fun s hs ↦ by simp only [nodes, List.mem_append]; exact Or.inl hs) hn)]
      exact hR.1 k a hn
    · have hva := hvalN a (harg UE.exp a
        (fun s hs ↦ by simp only [nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.1 a hn).2 ?_⟩
      · show ((ρN (.exp a) : N) : E)′ = ((UE.val x' ρN a : N) : E)′ * ((ρN (.exp a) : N) : E)
        rw [hρN _ hn, hva]
        exact (hR.2.1 a hn).1
      · rw [← hρN _ hn, h0]
        rfl
    · have hva := hvalN a (harg UE.log a
        (fun s hs ↦ by simp only [nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.2.1 a hn).2 ?_⟩
      · show ((ρN (.log a) : N) : E)′ = ((UE.val x' ρN a : N) : E)′ / ((UE.val x' ρN a : N) : E)
        rw [hρN _ hn, hva]
        exact (hR.2.2.1 a hn).1
      · rw [← hva, h0]
        rfl
    · have hva := hvalN a (harg UE.atan a
        (fun s hs ↦ by simp only [nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.2.2.1 a hn).2 ?_⟩
      · show ((ρN (.atan a) : N) : E)′ =
          ((UE.val x' ρN a : N) : E)′ / (1 + ((UE.val x' ρN a : N) : E) ^ 2)
        rw [hρN _ hn, hva]
        exact (hR.2.2.2.1 a hn).1
      · rw [← hva]
        exact congrArg (algebraMap N E) h0
    · intro h0
      apply hR.2.2.2.2 c hn hc P hP
      have h1 := congrArg (algebraMap N E) h0
      rw [Polynomial.hom_eval₂, map_zero] at h1
      rw [← hρN _ hn]
      have hcomp : (algebraMap N E).comp (algebraMap ℚ N) = algebraMap ℚ E :=
        Subsingleton.elim _ _
      rw [hcomp] at h1
      exact h1
  -- generation in `N`
  have hGN : Gen Kc x' ρN e₀ := by
    intro z
    have himg : N.val '' (insert x' (ρN '' {s | s ∈ e₀.nodes})) = S := by
      have h1 : N.val x' = x := hx'def
      have h2 : (fun n ↦ N.val (ρN n)) '' {s | s ∈ e₀.nodes} = ρ '' {s | s ∈ e₀.nodes} :=
        Set.image_congr fun n hn ↦ hρN n hn
      rw [hS, Set.image_insert_eq, Set.image_image, h1, h2]
    have hz : (z : E) ∈ (adjoin Kc (insert x' (ρN '' {s | s ∈ e₀.nodes}))).map N.val := by
      rw [adjoin_map, himg, ← hN]
      exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have : w = z := Subtype.ext hwz
    rw [← this]
    exact hw
  have hconstN : ∀ z : N, z′ = 0 → z ∈ Set.range (algebraMap Kc N) := fun z hz ↦ by
    have hzE : (z : E)′ = 0 := congrArg Subtype.val hz
    obtain ⟨k, hk'⟩ := hconst (z : E) hzE
    exact ⟨k, Subtype.ext hk'⟩
  have hμN : Transcendental ℚ (ρN (US.mu η)) := by
    intro hal
    apply hμ
    rw [← hρN _ hμm]
    exact hal.algHom (algebraMap N E).toRatAlgHom
  have key := hD Kc N hC hconstN x' ρN hx1 hRN hGN hμN
  -- `E = N(θ)`
  have hle : adjoin Kc (insert θ S) ≤ (N⟮θ⟯).restrictScalars Kc := by
    rw [adjoin_le_iff]
    rintro w (rfl | hw)
    · exact mem_adjoin_simple_self N w
    · have hwN : w ∈ N := by rw [hN]; exact subset_adjoin Kc _ hw
      exact (N⟮θ⟯).algebraMap_mem ⟨w, hwN⟩
  have htopE : ∀ z : E, z ∈ N⟮θ⟯ := fun z ↦ hle (hgen z)
  have htop : (⊥ : IntermediateField N E) ⊔ N⟮θ⟯ = ⊤ := by
    rw [bot_sup_eq, eq_top_iff]
    intro z _
    exact htopE z
  have haN : a ∈ N := by rw [hN]; exact ha
  have hab : a ∈ (⊥ : IntermediateField N E) :=
    (⊥ : IntermediateField N E).algebraMap_mem ⟨a, haN⟩
  rw [key, ← hvalN e₀ fun _ hs ↦ hs]
  rcases hθ with ⟨hθ, hθ0⟩ | ⟨hθ, ha0⟩ | ⟨hθ, ha1⟩ | hθ | ⟨k, hk0, hθk⟩
  · have hel : IsElementaryExtension N E := by
      unfold IsElementaryExtension
      rw [← htop]
      refine IsElementaryTower.adjoin ⊥ θ IsElementaryTower.base
        (Or.inr (Or.inr ⟨hθ0, a, hab, ?_⟩))
      rw [logDeriv, hθ, mul_div_assoc, div_self hθ0, mul_one]
    exact (hasElementaryIntegral_elementary_iff hel (UE.val x' ρN e₀)).symm
  · have hel : IsElementaryExtension N E := by
      unfold IsElementaryExtension
      rw [← htop]
      exact IsElementaryTower.adjoin ⊥ θ IsElementaryTower.base
        (Or.inr (Or.inl ⟨a, hab, ha0, by rw [logDeriv, hθ]⟩))
    exact (hasElementaryIntegral_elementary_iff hel (UE.val x' ρN e₀)).symm
  · exact (hei_iff_of_atan N hNc θ a haN hθ ha1 htopE (UE.val x' ρN e₀)).symm
  · exact (hei_iff_of_tan N hNc θ a haN hθ htopE (UE.val x' ρN e₀)).symm
  · -- `θ` is algebraic over `N`: `E` is a finite extension
    have hint : IsIntegral N θ := IsIntegral.of_pow hk0 (by
      have h1 : θ ^ k = algebraMap N E ⟨a, haN⟩ := by rw [hθk]; rfl
      rw [h1]
      exact isIntegral_algebraMap)
    haveI : FiniteDimensional N E := by
      have h1 : FiniteDimensional N (N⟮θ⟯) := IntermediateField.adjoin.finiteDimensional hint
      have h2 : N⟮θ⟯ = ⊤ := by
        rw [eq_top_iff]
        intro z _
        exact htopE z
      rw [h2] at h1
      exact (IntermediateField.topEquiv (F := N) (E := E)).toLinearEquiv.finiteDimensional
    exact (hasElementaryIntegral_elementary_iff isElementaryExtension_of_finiteDimensional
      (UE.val x' ρN e₀)).symm


end Sub

/-- **`e = g(exp x)`, decided as `g(v)/v` by `D`** (`uDecideE0G`), the node `μ` in the reading. -/
def uDecideE0M (η : ℚ) (D : UE → Option Bool) (e : UE) : Option Bool :=
  if decide (tauE (sigE e) = e) && decide (UE.exp .x ∈ e.nodes) &&
      decide (UE.log .x ∉ (sigE e).nodes) && rootsPos (sigE e) &&
      decide (US.mu η ∈ (sigE e).nodes) then
    D (expSubE e)
  else none

section E0

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the clauses of `Realizes` for the rescaled derivation, then the subfield
/-- **`uDecideE0M` is correct** on every realization in which `μ` is transcendental, for every
decider correct in that sense (`UOKS`): the proof of `uDecideE0G_spec`, with `subGM_spec`. -/
theorem uDecideE0M_spec (η : ℚ) (D : UE → Option Bool) (hD : UOKS η D)
    (e : UE) (ans : Bool) (h : uDecideE0M η D e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (hμ : Transcendental ℚ (ρ (US.mu η))) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideE0M at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hts, hexp⟩, hnl⟩, hroots⟩, hμm⟩ := hchk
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
  have hμm0 : US.mu η ∈ (expSubE e).nodes := by rw [hnodes0]; exact hμm
  have htμ : tauE (US.mu η) = US.mu η := by simp [tauE, US.mu, UT.kap]
  have hμ0 : Transcendental ℚ (UE.val x ρ (tauE (US.mu η))) := by
    rw [htμ]
    exact hμ
  have key := @subGM_spec Kc E _ _ _ _ (rescale dE (ρ (.exp .x))⁻¹) hDA _ _ η (expSubE e)
    ans (fun K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' hμ' ↦
      hD (expSubE e) ans h K' F' hC' hc' x' ρ' hx' hR' hG' hμ') hroots0 hC hconst'
    (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) hu hR0 hμm0 hμ0 x (ρ (.exp .x))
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

end E0

/-- **One or two exponentials beside `i` and `μ`** (in the variable of the expression):
`shE`, or `shEE` in the two orders. -/
def emInner (η : ℚ) (e : UE) : Option Bool :=
  match (expNodes e).eraseDups.filter (fun s ↦ !decide (s = US.mu η)) with
  | [.exp a] => shE η a e
  | [.exp a, .exp b] => (shEE η a b e).orElse fun _ ↦ shEE η b a e
  | _ => none

theorem emInner_ok (η : ℚ) : UOKS η (emInner η) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG hμ
  unfold emInner at h
  split at h
  · exact shE_spec η _ e ans h hC x ρ hx hR hG hμ
  · rcases orElse_some_S h with h | h
    · exact shEE_spec η _ _ e ans h hC x ρ hx hR hG hμ
    · exact shEE_spec η _ _ e ans h hC x ρ hx hR hG hμ
  · cases h

/-- **Sines and cosines of exponentials with a constant factor `μ`**: `v = exp x` as the
variable, then `emInner`. -/
def emDecide (η : ℚ) (e : UE) : Option Bool := uDecideE0M η (emInner η) e

/-- **`emDecide` is correct** on every realization in which `μ` is transcendental. -/
theorem emDecide_ok (η : ℚ) : UOKS η (emDecide η) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG hμ
  exact uDecideE0M_spec η (emInner η) (emInner_ok η) e ans h hC hconst x ρ hx hR hG hμ

end Uni
