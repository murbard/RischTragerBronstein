import RischTragerBronstein.Mixed.UnifiedSinSub
import RischTragerBronstein.Mixed.UnifiedTan
import RischTragerBronstein.Mixed.UnifiedCheb
import RischTragerBronstein.Mixed.UnifiedBiquadU
import RischTragerBronstein.Mixed.UnifiedRadSq
import RischTragerBronstein.Mixed.UnifiedRtX

/-!
# Parity-aware `s = sin(a x + b)`, `c = cos(a x + b)`, and `t = tan(a x + b)` substitutions

Generalizes `UnifiedSinSub` (`vDecideX`) and `UnifiedTan` (`tDecTanX`) in three ways:

1. **Linear argument `a x + b` (`a ∈ ℚ`, `a ≠ 0`)**: works in any differential field with
   `x′ = 1`, `S′ = a C`, `C′ = −a S`, `S² + C² = 1` (multiples `k (a x + b)` expanded into `S`, `C`
   beforehand by the addition formulas).
2. **Two-state parity readers (`parV`, `parTan`)**:
   * `parV b e = some (odd, u)` reads any `TE` expression without bare `x` in `U = sin(a x + b)`
     (`b = true`) or `U = cos(a x + b)` (`b = false`), tracking the parity in the complementary
     function `V` (`V² = 1 − U²`): `val e = (if odd then V else 1) · val_U u`. Even powers of `V`
     (`cos² x`, `cos⁴ x`, `cos(2 x) = cos² x − sin² x`, …) become powers of `1 − U²`, and an odd
     overall parity (`odd = true`) extracts one factor `V` from products, quotients, powers, or
     sums of odd terms (`ri092`, `ri093`, `ri094`).
   * `parTan e = some (odd, u)` tracks total `C`-parity with `S = C t`, `C² = 1/(1 + t²)`, so
     `val e = (if odd then C else 1) · val_t u`; any even-degree expression (`odd = false`,
     including `cos⁴ x` in `ri082`) is read in `t = S/C` without fixed binary patterns.
3. **Multi-term parity sums (`splitTermsTE`)**: when an integrand expands (distributing sums over
   products and negations) into terms each decided elementary by `s = S`, `c = C`, or `t = S/C`
   (such as `ri095`, whose first term is odd in `cos x` and second term is odd in `sin x` over the
   common radical `√(sin² x − 5)`), each term has an elementary integral in its own `DerivClosed`
   subfield (`hei_of_uok`), lifts to `E` (`HasElementaryIntegral.over_ext`), and sums by
   `HasElementaryIntegral.add`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

/-- **An elementary answer of a `UOK` decider holds without `UE.Gen`**: the subfield generated over
`Kc` by `x` and the node values of `e₀` is `DerivClosed` (`node_deriv_mem`), realizes `e₀`, and
lifts to `E` by `HasElementaryIntegral.over_ext`. -/
theorem hei_of_uok {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    {D : UE → Option Bool} (hD : UOK D) (e₀ : UE) (hans : D e₀ = some true)
    (hk : rootsPos e₀ = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e₀) :
    HasElementaryIntegral (UE.val x ρ e₀) := by
  classical
  set S : Set E := insert x (ρ '' {s | s ∈ e₀.nodes}) with hS
  set N : IntermediateField Kc E := adjoin Kc S with hN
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
  let x' : N := ⟨x, hxN⟩
  have hx'def : (x' : E) = x := rfl
  let ρN : UE → N := fun n ↦ if hn : ρ n ∈ N then ⟨ρ n, hn⟩ else 0
  have hρN : ∀ n ∈ e₀.nodes, ((ρN n : N) : E) = ρ n := fun n hn ↦ by
    simp only [ρN, dif_pos (hnN n hn)]
  have hvalN : ∀ m : UE, (∀ n ∈ m.nodes, n ∈ e₀.nodes) →
      ((UE.val x' ρN m : N) : E) = UE.val x ρ m := fun m hm ↦ by
    have := val_map (algebraMap N E) x' ρN ρ m fun s hs ↦ (hρN s (hm s hs)).symm
    rw [← hx'def]
    exact this.symm
  have harg : ∀ (c : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (c a).nodes) → c a ∈ e₀.nodes →
      ∀ s ∈ a.nodes, s ∈ e₀.nodes := fun c a hc hn s hs ↦ nodes_sub e₀ _ hn s (hc s hs)
  have hx1 : x'′ = 1 := Subtype.ext (by change ((x' : N) : E)′ = 1; rw [hx'def, hx])
  have hRN : UE.Realizes x' ρN e₀ := by
    refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun c hn hc P hP ↦ ?_⟩
    · apply Subtype.ext
      change ((ρN (.root k a) : N) : E) ^ k = ((UE.val x' ρN a : N) : E)
      rw [hρN _ hn, hvalN a (harg (UE.root k) a
        (fun s hs ↦ by simp only [UE.nodes, List.mem_append]; exact Or.inl hs) hn)]
      exact hR.1 k a hn
    · have hva := hvalN a (harg UE.exp a
        (fun s hs ↦ by simp only [UE.nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.1 a hn).2 ?_⟩
      · change ((ρN (.exp a) : N) : E)′ = ((UE.val x' ρN a : N) : E)′ * ((ρN (.exp a) : N) : E)
        rw [hρN _ hn, hva]; exact (hR.2.1 a hn).1
      · rw [← hρN _ hn, h0]; rfl
    · have hva := hvalN a (harg UE.log a
        (fun s hs ↦ by simp only [UE.nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.2.1 a hn).2 ?_⟩
      · change ((ρN (.log a) : N) : E)′ = ((UE.val x' ρN a : N) : E)′ / ((UE.val x' ρN a : N) : E)
        rw [hρN _ hn, hva]; exact (hR.2.2.1 a hn).1
      · rw [← hva, h0]; rfl
    · have hva := hvalN a (harg UE.atan a
        (fun s hs ↦ by simp only [UE.nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.2.2.1 a hn).2 ?_⟩
      · change ((ρN (.atan a) : N) : E)′ =
          ((UE.val x' ρN a : N) : E)′ / (1 + ((UE.val x' ρN a : N) : E) ^ 2)
        rw [hρN _ hn, hva]; exact (hR.2.2.2.1 a hn).1
      · rw [← hva]; exact congrArg (algebraMap N E) h0
    · intro h0
      apply hR.2.2.2.2 c hn hc P hP
      have h1 := congrArg (algebraMap N E) h0
      rw [Polynomial.hom_eval₂, map_zero] at h1
      rw [← hρN _ hn]
      have hcomp : (algebraMap N E).comp (algebraMap ℚ N) = algebraMap ℚ E :=
        Subsingleton.elim _ _
      rw [hcomp] at h1
      exact h1
  have hGN : UE.Gen Kc x' ρN e₀ := by
    intro z
    have himg : N.val '' (insert x' (ρN '' {s | s ∈ e₀.nodes})) = S := by
      have h1 : N.val x' = x := hx'def
      have h2 : (fun n ↦ N.val (ρN n)) '' {s | s ∈ e₀.nodes} = ρ '' {s | s ∈ e₀.nodes} :=
        Set.image_congr fun n hn ↦ hρN n hn
      rw [hS, Set.image_insert_eq, Set.image_image, h1, h2]
    have hz : (z : E) ∈ (adjoin Kc (insert x' (ρN '' {s | s ∈ e₀.nodes}))).map N.val := by
      rw [adjoin_map, himg, ← hN]; exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have : w = z := Subtype.ext hwz
    rwa [← this]
  have hconstN : ∀ z : N, z′ = 0 → z ∈ Set.range (algebraMap Kc N) := fun z hz ↦ by
    obtain ⟨k, hk'⟩ := hconst (z : E) (congrArg Subtype.val hz)
    exact ⟨k, Subtype.ext hk'⟩
  have hN_hei := (hD e₀ true hans Kc N hC hconstN x' ρN hx1 hRN hGN).mp rfl
  have hE_hei := hN_hei.over_ext E
  rwa [show algebraMap N E (UE.val x' ρN e₀) = UE.val x ρ e₀ from hvalN e₀ fun _ hs ↦ hs] at hE_hei

namespace TE

lemma realizes_mono {E : Type*} [Field E] [CharZero E] [Differential E]
    {x S C : E} {ρ : TE → E} {e₁ e₂ : TE} (h : ∀ n ∈ e₁.nodes, n ∈ e₂.nodes)
    (hR : TE.Realizes x S C ρ e₂) : TE.Realizes x S C ρ e₁ :=
  ⟨fun k a hn ↦ hR.1 k a (h _ hn), fun a hn ↦ hR.2.1 a (h _ hn), fun a hn ↦ hR.2.2.1 a (h _ hn),
    fun a hn ↦ hR.2.2.2.1 a (h _ hn), fun c hn ↦ hR.2.2.2.2 c (h _ hn)⟩

/-- `1 − u²`. -/
def oneMinusSqU : UE := .add (.cst 1) (.neg (.mul .x .x))

lemma oneMinusSqU_nodes : oneMinusSqU.nodes = [] := rfl

/-- **Two-state parity reading in `U = sin(a x + b)` (`b = true`) or `U = cos(a x + b)`
(`b = false`)**: `some (odd, u)` means `val e = (if odd then V else 1) · val_U u`, where
`V` is the complementary trig function (`V² = 1 − U²`). -/
def parV (b : Bool) : TE → Option (Bool × UE)
  | .x => none
  | .cst q => some (false, .cst q)
  | .sin => if b then some (false, .x) else some (true, .cst 1)
  | .cos => if b then some (true, .cst 1) else some (false, .x)
  | .neg a => (parV b a).map fun pu ↦ (pu.1, .neg pu.2)
  | .add a c =>
    (parV b a).bind fun pa ↦ (parV b c).bind fun pc ↦
      if pa.1 == pc.1 then some (pa.1, .add pa.2 pc.2) else none
  | .mul a c =>
    (parV b a).bind fun pa ↦ (parV b c).map fun pc ↦
      match pa.1, pc.1 with
      | false, false => (false, .mul pa.2 pc.2)
      | true, false => (true, .mul pa.2 pc.2)
      | false, true => (true, .mul pa.2 pc.2)
      | true, true => (false, .mul oneMinusSqU (.mul pa.2 pc.2))
  | .inv a =>
    (parV b a).map fun pa ↦
      if pa.1 then (true, .inv (.mul oneMinusSqU pa.2)) else (false, .inv pa.2)
  | .root n a =>
    (parV b a).bind fun pa ↦ if pa.1 then none else some (false, .root n pa.2)
  | .exp a =>
    (parV b a).bind fun pa ↦ if pa.1 then none else some (false, .exp pa.2)
  | .log a =>
    (parV b a).bind fun pa ↦ if pa.1 then none else some (false, .log pa.2)
  | .atan a =>
    (parV b a).bind fun pa ↦ if pa.1 then none else some (false, .atan pa.2)

lemma parV_nodes (b : Bool) : ∀ (m : TE) (p : Bool) (m' : UE), parV b m = some (p, m') →
    ∀ n' ∈ m'.nodes, ∃ n ∈ m.nodes, parV b n = some (false, n')
  | .x, _, _, h, _, _ => by simp [parV] at h
  | .cst _, _, _, h, _, hn => by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp [UE.nodes] at hn
  | .sin, _, _, h, _, hn => by
    cases b <;> obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h) <;> simp [UE.nodes] at hn
  | .cos, _, _, h, _, hn => by
    cases b <;> obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h) <;> simp [UE.nodes] at hn
  | .neg a, p, m', h, n', hn => by
    simp only [parV, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, heq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact parV_nodes b a pa ua ha n' hn
  | .add a c, p, m', h, n', hn => by
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, ⟨pc, uc⟩, hc, hif⟩ := h
    split_ifs at hif with hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := parV_nodes b a pa ua ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := parV_nodes b c pc uc hc n' hn
      exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .mul a c, p, m', h, n', hn => by
    simp only [parV, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, ⟨pc, uc⟩, hc, heq⟩ := h
    cases pa <;> cases pc <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := parV_nodes b a false ua ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · obtain ⟨n, h1, h2⟩ := parV_nodes b c false uc hc n' hn
        exact ⟨n, List.mem_append_right _ h1, h2⟩
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := parV_nodes b a false ua ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · obtain ⟨n, h1, h2⟩ := parV_nodes b c true uc hc n' hn
        exact ⟨n, List.mem_append_right _ h1, h2⟩
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := parV_nodes b a true ua ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · obtain ⟨n, h1, h2⟩ := parV_nodes b c false uc hc n' hn
        exact ⟨n, List.mem_append_right _ h1, h2⟩
    · simp only [UE.nodes, oneMinusSqU_nodes, List.nil_append] at hn
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := parV_nodes b a true ua ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · obtain ⟨n, h1, h2⟩ := parV_nodes b c true uc hc n' hn
        exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .inv a, p, m', h, n', hn => by
    simp only [parV, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, heq⟩ := h
    cases pa <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · exact parV_nodes b a false ua ha n' hn
    · simp only [UE.nodes, oneMinusSqU_nodes, List.nil_append] at hn
      exact parV_nodes b a true ua ha n' hn
  | .root k a, p, m', h, n', hn => by
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := parV_nodes b a false ua ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.root k a, by simp [TE.nodes], by simp [parV, ha]⟩
    · simp at hif
  | .exp a, p, m', h, n', hn => by
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := parV_nodes b a false ua ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.exp a, by simp [TE.nodes], by simp [parV, ha]⟩
    · simp at hif
  | .log a, p, m', h, n', hn => by
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := parV_nodes b a false ua ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.log a, by simp [TE.nodes], by simp [parV, ha]⟩
    · simp at hif
  | .atan a, p, m', h, n', hn => by
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := parV_nodes b a false ua ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.atan a, by simp [TE.nodes], by simp [parV, ha]⟩
    · simp at hif

lemma parV_nodes_fwd (b : Bool) : ∀ (m : TE) (p : Bool) (m' : UE), parV b m = some (p, m') →
    ∀ n ∈ m.nodes, ∃ n', parV b n = some (false, n') ∧ n' ∈ m'.nodes
  | .x, _, _, _, n, hn => by simp [TE.nodes] at hn
  | .cst _, _, _, _, n, hn => by simp [TE.nodes] at hn
  | .sin, _, _, _, n, hn => by simp [TE.nodes] at hn
  | .cos, _, _, _, n, hn => by simp [TE.nodes] at hn
  | .neg a, p, m', h, n, hn => by
    simp only [parV, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, heq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact parV_nodes_fwd b a pa ua ha n hn
  | .add a c, p, m', h, n, hn => by
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, ⟨pc, uc⟩, hc, hif⟩ := h
    split_ifs at hif with hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := parV_nodes_fwd b a pa ua ha n hn
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · obtain ⟨n', h1, h2⟩ := parV_nodes_fwd b c pc uc hc n hn
      exact ⟨n', h1, List.mem_append_right _ h2⟩
  | .mul a c, p, m', h, n, hn => by
    simp only [parV, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, ⟨pc, uc⟩, hc, heq⟩ := h
    cases pa <;> cases pc <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := parV_nodes_fwd b a false ua ha n hn
        exact ⟨n', h1, List.mem_append_left _ h2⟩
      · obtain ⟨n', h1, h2⟩ := parV_nodes_fwd b c false uc hc n hn
        exact ⟨n', h1, List.mem_append_right _ h2⟩
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := parV_nodes_fwd b a false ua ha n hn
        exact ⟨n', h1, List.mem_append_left _ h2⟩
      · obtain ⟨n', h1, h2⟩ := parV_nodes_fwd b c true uc hc n hn
        exact ⟨n', h1, List.mem_append_right _ h2⟩
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := parV_nodes_fwd b a true ua ha n hn
        exact ⟨n', h1, List.mem_append_left _ h2⟩
      · obtain ⟨n', h1, h2⟩ := parV_nodes_fwd b c false uc hc n hn
        exact ⟨n', h1, List.mem_append_right _ h2⟩
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := parV_nodes_fwd b a true ua ha n hn
        exact ⟨n', h1, by simp [UE.nodes, oneMinusSqU_nodes, h2]⟩
      · obtain ⟨n', h1, h2⟩ := parV_nodes_fwd b c true uc hc n hn
        exact ⟨n', h1, by simp [UE.nodes, oneMinusSqU_nodes, h2]⟩
  | .inv a, p, m', h, n, hn => by
    simp only [parV, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, heq⟩ := h
    cases pa <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · exact parV_nodes_fwd b a false ua ha n hn
    · obtain ⟨n', h1, h2⟩ := parV_nodes_fwd b a true ua ha n hn
      exact ⟨n', h1, by simp [UE.nodes, oneMinusSqU_nodes, h2]⟩
  | .root k a, p, m', h, n, hn => by
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := parV_nodes_fwd b a false ua ha n hn
        exact ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨UE.root k ua, by simp [parV, ha], by simp [UE.nodes]⟩
    · simp at hif
  | .exp a, p, m', h, n, hn => by
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := parV_nodes_fwd b a false ua ha n hn
        exact ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨UE.exp ua, by simp [parV, ha], by simp [UE.nodes]⟩
    · simp at hif
  | .log a, p, m', h, n, hn => by
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := parV_nodes_fwd b a false ua ha n hn
        exact ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨UE.log ua, by simp [parV, ha], by simp [UE.nodes]⟩
    · simp at hif
  | .atan a, p, m', h, n, hn => by
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := parV_nodes_fwd b a false ua ha n hn
        exact ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨UE.atan ua, by simp [parV, ha], by simp [UE.nodes]⟩
    · simp at hif

lemma parV_node {b : Bool} {m : TE} {m' : UE} (h : parV b m = some (false, m')) :
    (∀ c : ℚ, m' = .cst c → m = .cst c) ∧
    (∀ k a', m' = .root k a' → ∃ a, m = .root k a ∧ parV b a = some (false, a')) ∧
    (∀ a', m' = .exp a' → ∃ a, m = .exp a ∧ parV b a = some (false, a')) ∧
    (∀ a', m' = .log a' → ∃ a, m = .log a ∧ parV b a = some (false, a')) ∧
    (∀ a', m' = .atan a' → ∃ a, m = .atan a ∧ parV b a = some (false, a')) := by
  cases m with
  | x => simp [parV] at h
  | cst q =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      try cases hc
    rfl
  | sin =>
    cases b <;> simp only [parV, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq,
      Bool.true_eq_false, false_and] at h
    rcases h with ⟨-, rfl⟩
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      cases hc
  | cos =>
    cases b <;> simp only [parV, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq,
      Bool.true_eq_false, false_and] at h
    rcases h with ⟨-, rfl⟩
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      cases hc
  | neg a =>
    simp only [parV, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, _, heq⟩ := h; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      cases hc
  | add a c =>
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, _, ⟨_, _⟩, _, hif⟩ := h
    split_ifs at hif; obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      cases hc
  | mul a c =>
    simp only [parV, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, _⟩, _, ⟨pc, _⟩, _, heq⟩ := h
    cases pa <;> cases pc <;> obtain ⟨hp, rfl⟩ := Prod.mk.inj heq <;>
      (refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        cases hc)
  | inv a =>
    simp only [parV, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, _⟩, _, heq⟩ := h
    cases pa <;> obtain ⟨hp, rfl⟩ := Prod.mk.inj heq <;>
      (refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        cases hc)
  | root n a =>
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa; · (obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
                 refine ⟨fun c hc ↦ ?_, fun k a' hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_,
                   fun _ hc ↦ ?_⟩ <;> try cases hc
                 exact ⟨_, rfl, ha⟩)
    · simp at hif
  | exp a =>
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa; · (obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
                 refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun a' hc ↦ ?_, fun _ hc ↦ ?_,
                   fun _ hc ↦ ?_⟩ <;> try cases hc
                 exact ⟨_, rfl, ha⟩)
    · simp at hif
  | log a =>
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa; · (obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
                 refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun a' hc ↦ ?_,
                   fun _ hc ↦ ?_⟩ <;> try cases hc
                 exact ⟨_, rfl, ha⟩)
    · simp at hif
  | atan a =>
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa; · (obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
                 refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_,
                   fun a' hc ↦ ?_⟩ <;> try cases hc
                 exact ⟨_, rfl, ha⟩)
    · simp at hif

lemma parV_val {E : Type*} [Field E] [CharZero E] (x S C : E) (ρ : TE → E) (ρ' : UE → E)
    (b : Bool) (hSC : S ^ 2 + C ^ 2 = 1) (hV0 : (if b then C else S) ≠ 0) :
    ∀ (m : TE) (p : Bool) (m' : UE), parV b m = some (p, m') →
      (∀ n ∈ m.nodes, ∀ n', parV b n = some (false, n') → ρ' n' = ρ n) →
      TE.val x S C ρ m =
        (if p then (if b then C else S) else 1) * UE.val (if b then S else C) ρ' m'
  | .x, _, _, h, _ => by simp [parV] at h
  | .cst q, _, _, h, _ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp [TE.val, UE.val]
  | .sin, _, _, h, _ => by
    cases b <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h) <;> simp [TE.val, UE.val]
  | .cos, _, _, h, _ => by
    cases b <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h) <;> simp [TE.val, UE.val]
  | .neg a, p, m', h, hn => by
    simp only [parV, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, heq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp only [TE.val, UE.val, parV_val x S C ρ ρ' b hSC hV0 a pa ua ha hn, mul_neg]
  | .add a c, p, m', h, hn => by
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, ⟨pc, uc⟩, hc, hif⟩ := h
    split_ifs at hif with hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
    have hpc : pc = pa := (beq_iff_eq.mp hp).symm
    rw [hpc] at hc
    simp only [TE.val, UE.val,
      parV_val x S C ρ ρ' b hSC hV0 a pa ua ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      parV_val x S C ρ ρ' b hSC hV0 c pa uc hc fun n h1 ↦ hn n (List.mem_append_right _ h1)]
    ring
  | .mul a c, p, m', h, hn => by
    simp only [parV, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, ⟨pc, uc⟩, hc, heq⟩ := h
    have iha := parV_val x S C ρ ρ' b hSC hV0 a pa ua ha
      fun n h1 ↦ hn n (List.mem_append_left _ h1)
    have ihc := parV_val x S C ρ ρ' b hSC hV0 c pc uc hc
      fun n h1 ↦ hn n (List.mem_append_right _ h1)
    have h1m : (1 : E) + -((if b then S else C) * (if b then S else C)) =
        (if b then C else S) ^ 2 := by
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linear_combination -hSC
    have h1v : UE.val (if b then S else C) ρ' oneMinusSqU = (if b then C else S) ^ 2 := by
      simp only [oneMinusSqU, UE.val, Rat.cast_one]; exact h1m
    cases pa <;> cases pc <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
      simp only [TE.val, UE.val, iha, ihc, h1v, ↓reduceIte, Bool.false_eq_true] <;> ring
  | .inv a, p, m', h, hn => by
    simp only [parV, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, heq⟩ := h
    have iha := parV_val x S C ρ ρ' b hSC hV0 a pa ua ha hn
    have h1m : (1 : E) + -((if b then S else C) * (if b then S else C)) =
        (if b then C else S) ^ 2 := by
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linear_combination -hSC
    have h1v : UE.val (if b then S else C) ρ' oneMinusSqU = (if b then C else S) ^ 2 := by
      simp only [oneMinusSqU, UE.val, Rat.cast_one]; exact h1m
    cases pa <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · simp only [TE.val, UE.val, iha, Bool.false_eq_true, ↓reduceIte, one_mul]
    · simp only [TE.val, UE.val, iha, ↓reduceIte, h1v]
      set V := if b then C else S
      set u := UE.val (if b then S else C) ρ' ua
      by_cases hu : u = 0
      · simp [hu]
      · field_simp [hV0, hu]
  | .root k a, p, m', h, hn => by
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      simp only [TE.val, UE.val, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact (hn _ (by simp [TE.nodes]) _ (by simp [parV, ha])).symm
    · simp at hif
  | .exp a, p, m', h, hn => by
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      simp only [TE.val, UE.val, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact (hn _ (by simp [TE.nodes]) _ (by simp [parV, ha])).symm
    · simp at hif
  | .log a, p, m', h, hn => by
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      simp only [TE.val, UE.val, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact (hn _ (by simp [TE.nodes]) _ (by simp [parV, ha])).symm
    · simp at hif
  | .atan a, p, m', h, hn => by
    simp only [parV, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      simp only [TE.val, UE.val, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact (hn _ (by simp [TE.nodes]) _ (by simp [parV, ha])).symm
    · simp at hif

/-- **Two-state parity reading in `t = tan(a x + b) = S/C`**: `some (odd, u)` means
`val e = (if odd then C else 1) · val_t u`, using `S = C t` and `C² = 1/(1 + t²)`. -/
def parTan : TE → Option (Bool × UE)
  | .x => none
  | .cst q => some (false, .cst q)
  | .sin => some (true, .x)
  | .cos => some (true, .cst 1)
  | .neg a => (parTan a).map fun pu ↦ (pu.1, .neg pu.2)
  | .add a c =>
    (parTan a).bind fun pa ↦ (parTan c).bind fun pc ↦
      if pa.1 == pc.1 then some (pa.1, .add pa.2 pc.2) else none
  | .mul a c =>
    (parTan a).bind fun pa ↦ (parTan c).map fun pc ↦
      match pa.1, pc.1 with
      | false, false => (false, .mul pa.2 pc.2)
      | true, false => (true, .mul pa.2 pc.2)
      | false, true => (true, .mul pa.2 pc.2)
      | true, true => (false, .mul (.mul pa.2 pc.2) (.inv onePlusSq))
  | .inv a =>
    (parTan a).map fun pa ↦
      if pa.1 then (true, .mul onePlusSq (.inv pa.2)) else (false, .inv pa.2)
  | .root n a =>
    (parTan a).bind fun pa ↦ if pa.1 then none else some (false, .root n pa.2)
  | .exp a =>
    (parTan a).bind fun pa ↦ if pa.1 then none else some (false, .exp pa.2)
  | .log a =>
    (parTan a).bind fun pa ↦ if pa.1 then none else some (false, .log pa.2)
  | .atan a =>
    (parTan a).bind fun pa ↦ if pa.1 then none else some (false, .atan pa.2)

lemma onePlusSq_nodes : onePlusSq.nodes = [] := rfl

lemma parTan_nodes : ∀ (m : TE) (p : Bool) (m' : UE), parTan m = some (p, m') →
    ∀ n' ∈ m'.nodes, ∃ n ∈ m.nodes, parTan n = some (false, n')
  | .x, _, _, h, _, _ => by simp [parTan] at h
  | .cst _, _, _, h, _, hn => by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp [UE.nodes] at hn
  | .sin, _, _, h, _, hn => by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp [UE.nodes] at hn
  | .cos, _, _, h, _, hn => by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp [UE.nodes] at hn
  | .neg a, p, m', h, n', hn => by
    simp only [parTan, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, heq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact parTan_nodes a pa ua ha n' hn
  | .add a c, p, m', h, n', hn => by
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, ⟨pc, uc⟩, hc, hif⟩ := h
    split_ifs at hif
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := parTan_nodes a pa ua ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := parTan_nodes c pc uc hc n' hn
      exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .mul a c, p, m', h, n', hn => by
    simp only [parTan, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, ⟨pc, uc⟩, hc, heq⟩ := h
    cases pa <;> cases pc <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := parTan_nodes a false ua ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · obtain ⟨n, h1, h2⟩ := parTan_nodes c false uc hc n' hn
        exact ⟨n, List.mem_append_right _ h1, h2⟩
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := parTan_nodes a false ua ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · obtain ⟨n, h1, h2⟩ := parTan_nodes c true uc hc n' hn
        exact ⟨n, List.mem_append_right _ h1, h2⟩
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := parTan_nodes a true ua ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · obtain ⟨n, h1, h2⟩ := parTan_nodes c false uc hc n' hn
        exact ⟨n, List.mem_append_right _ h1, h2⟩
    · simp only [UE.nodes, onePlusSq_nodes, List.append_nil] at hn
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := parTan_nodes a true ua ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · obtain ⟨n, h1, h2⟩ := parTan_nodes c true uc hc n' hn
        exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .inv a, p, m', h, n', hn => by
    simp only [parTan, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, heq⟩ := h
    cases pa <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · exact parTan_nodes a false ua ha n' hn
    · simp only [UE.nodes, onePlusSq_nodes, List.nil_append] at hn
      exact parTan_nodes a true ua ha n' hn
  | .root k a, p, m', h, n', hn => by
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := parTan_nodes a false ua ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.root k a, by simp [TE.nodes], by simp [parTan, ha]⟩
    · simp at hif
  | .exp a, p, m', h, n', hn => by
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := parTan_nodes a false ua ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.exp a, by simp [TE.nodes], by simp [parTan, ha]⟩
    · simp at hif
  | .log a, p, m', h, n', hn => by
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := parTan_nodes a false ua ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.log a, by simp [TE.nodes], by simp [parTan, ha]⟩
    · simp at hif
  | .atan a, p, m', h, n', hn => by
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := parTan_nodes a false ua ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.atan a, by simp [TE.nodes], by simp [parTan, ha]⟩
    · simp at hif

lemma parTan_nodes_fwd : ∀ (m : TE) (p : Bool) (m' : UE), parTan m = some (p, m') →
    ∀ n ∈ m.nodes, ∃ n', parTan n = some (false, n') ∧ n' ∈ m'.nodes
  | .x, _, _, _, n, hn => by simp [TE.nodes] at hn
  | .cst _, _, _, _, n, hn => by simp [TE.nodes] at hn
  | .sin, _, _, _, n, hn => by simp [TE.nodes] at hn
  | .cos, _, _, _, n, hn => by simp [TE.nodes] at hn
  | .neg a, p, m', h, n, hn => by
    simp only [parTan, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, heq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact parTan_nodes_fwd a pa ua ha n hn
  | .add a c, p, m', h, n, hn => by
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, ⟨pc, uc⟩, hc, hif⟩ := h
    split_ifs at hif
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := parTan_nodes_fwd a pa ua ha n hn
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · obtain ⟨n', h1, h2⟩ := parTan_nodes_fwd c pc uc hc n hn
      exact ⟨n', h1, List.mem_append_right _ h2⟩
  | .mul a c, p, m', h, n, hn => by
    simp only [parTan, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, ⟨pc, uc⟩, hc, heq⟩ := h
    cases pa <;> cases pc <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := parTan_nodes_fwd a false ua ha n hn
        exact ⟨n', h1, List.mem_append_left _ h2⟩
      · obtain ⟨n', h1, h2⟩ := parTan_nodes_fwd c false uc hc n hn
        exact ⟨n', h1, List.mem_append_right _ h2⟩
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := parTan_nodes_fwd a false ua ha n hn
        exact ⟨n', h1, List.mem_append_left _ h2⟩
      · obtain ⟨n', h1, h2⟩ := parTan_nodes_fwd c true uc hc n hn
        exact ⟨n', h1, List.mem_append_right _ h2⟩
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := parTan_nodes_fwd a true ua ha n hn
        exact ⟨n', h1, List.mem_append_left _ h2⟩
      · obtain ⟨n', h1, h2⟩ := parTan_nodes_fwd c false uc hc n hn
        exact ⟨n', h1, List.mem_append_right _ h2⟩
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := parTan_nodes_fwd a true ua ha n hn
        exact ⟨n', h1, by simp [UE.nodes, onePlusSq_nodes, h2]⟩
      · obtain ⟨n', h1, h2⟩ := parTan_nodes_fwd c true uc hc n hn
        exact ⟨n', h1, by simp [UE.nodes, onePlusSq_nodes, h2]⟩
  | .inv a, p, m', h, n, hn => by
    simp only [parTan, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, heq⟩ := h
    cases pa <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · exact parTan_nodes_fwd a false ua ha n hn
    · obtain ⟨n', h1, h2⟩ := parTan_nodes_fwd a true ua ha n hn
      exact ⟨n', h1, by simp [UE.nodes, onePlusSq_nodes, h2]⟩
  | .root k a, p, m', h, n, hn => by
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := parTan_nodes_fwd a false ua ha n hn
        exact ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨UE.root k ua, by simp [parTan, ha], by simp [UE.nodes]⟩
    · simp at hif
  | .exp a, p, m', h, n, hn => by
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := parTan_nodes_fwd a false ua ha n hn
        exact ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨UE.exp ua, by simp [parTan, ha], by simp [UE.nodes]⟩
    · simp at hif
  | .log a, p, m', h, n, hn => by
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := parTan_nodes_fwd a false ua ha n hn
        exact ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨UE.log ua, by simp [parTan, ha], by simp [UE.nodes]⟩
    · simp at hif
  | .atan a, p, m', h, n, hn => by
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := parTan_nodes_fwd a false ua ha n hn
        exact ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨UE.atan ua, by simp [parTan, ha], by simp [UE.nodes]⟩
    · simp at hif

lemma parTan_node {m : TE} {m' : UE} (h : parTan m = some (false, m')) :
    (∀ c : ℚ, m' = .cst c → m = .cst c) ∧
    (∀ k a', m' = .root k a' → ∃ a, m = .root k a ∧ parTan a = some (false, a')) ∧
    (∀ a', m' = .exp a' → ∃ a, m = .exp a ∧ parTan a = some (false, a')) ∧
    (∀ a', m' = .log a' → ∃ a, m = .log a ∧ parTan a = some (false, a')) ∧
    (∀ a', m' = .atan a' → ∃ a, m = .atan a ∧ parTan a = some (false, a')) := by
  cases m with
  | x => simp [parTan] at h
  | sin => simp [parTan] at h
  | cos => simp [parTan] at h
  | cst q =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      try cases hc
    rfl
  | neg a =>
    simp only [parTan, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, _, heq⟩ := h; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      cases hc
  | add a c =>
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, _, ⟨_, _⟩, _, hif⟩ := h
    split_ifs at hif; obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      cases hc
  | mul a c =>
    simp only [parTan, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, _⟩, _, ⟨pc, _⟩, _, heq⟩ := h
    cases pa <;> cases pc <;> obtain ⟨_, rfl⟩ := Prod.mk.inj heq <;>
      (refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        cases hc)
  | inv a =>
    simp only [parTan, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, _⟩, _, heq⟩ := h
    cases pa <;> obtain ⟨_, rfl⟩ := Prod.mk.inj heq <;>
      (refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        cases hc)
  | root n a =>
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa; · (obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
                 refine ⟨fun c hc ↦ ?_, fun k a' hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_,
                   fun _ hc ↦ ?_⟩ <;> try cases hc
                 exact ⟨_, rfl, ha⟩)
    · simp at hif
  | exp a =>
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa; · (obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
                 refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun a' hc ↦ ?_, fun _ hc ↦ ?_,
                   fun _ hc ↦ ?_⟩ <;> try cases hc
                 exact ⟨_, rfl, ha⟩)
    · simp at hif
  | log a =>
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa; · (obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
                 refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun a' hc ↦ ?_,
                   fun _ hc ↦ ?_⟩ <;> try cases hc
                 exact ⟨_, rfl, ha⟩)
    · simp at hif
  | atan a =>
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa; · (obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
                 refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_,
                   fun a' hc ↦ ?_⟩ <;> try cases hc
                 exact ⟨_, rfl, ha⟩)
    · simp at hif

lemma parTan_val {E : Type*} [Field E] [CharZero E] (x S C t : E) (ρ : TE → E) (ρ' : UE → E)
    (hC0 : C ≠ 0) (ht : t * C = S) (h1 : (1 + t * t) * (C * C) = 1) :
    ∀ (m : TE) (p : Bool) (m' : UE), parTan m = some (p, m') →
      (∀ n ∈ m.nodes, ∀ n', parTan n = some (false, n') → ρ' n' = ρ n) →
      TE.val x S C ρ m = (if p then C else 1) * UE.val t ρ' m'
  | .x, _, _, h, _ => by simp [parTan] at h
  | .cst q, _, _, h, _ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp [TE.val, UE.val]
  | .sin, _, _, h, _ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [TE.val, UE.val, ↓reduceIte, ← ht, mul_comm]
  | .cos, _, _, h, _ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp [TE.val, UE.val]
  | .neg a, p, m', h, hn => by
    simp only [parTan, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, heq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp only [TE.val, UE.val, parTan_val x S C t ρ ρ' hC0 ht h1 a pa ua ha hn, mul_neg]
  | .add a c, p, m', h, hn => by
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, ⟨pc, uc⟩, hc, hif⟩ := h
    split_ifs at hif with hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
    have hpc : pc = pa := (beq_iff_eq.mp hp).symm
    rw [hpc] at hc
    simp only [TE.val, UE.val,
      parTan_val x S C t ρ ρ' hC0 ht h1 a pa ua ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      parTan_val x S C t ρ ρ' hC0 ht h1 c pa uc hc fun n h1 ↦ hn n (List.mem_append_right _ h1)]
    ring
  | .mul a c, p, m', h, hn => by
    simp only [parTan, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, ⟨pc, uc⟩, hc, heq⟩ := h
    have iha := parTan_val x S C t ρ ρ' hC0 ht h1 a pa ua ha
      fun n h1 ↦ hn n (List.mem_append_left _ h1)
    have ihc := parTan_val x S C t ρ ρ' hC0 ht h1 c pc uc hc
      fun n h1 ↦ hn n (List.mem_append_right _ h1)
    have hinv : (1 + t * t)⁻¹ = C * C := (eq_inv_of_mul_eq_one_right h1).symm
    have h1p : UE.val t ρ' onePlusSq = 1 + t * t := by simp [onePlusSq, UE.val]
    cases pa <;> cases pc <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
      simp only [TE.val, UE.val, iha, ihc, h1p, hinv, ↓reduceIte, Bool.false_eq_true] <;> ring
  | .inv a, p, m', h, hn => by
    simp only [parTan, Option.map_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, heq⟩ := h
    have iha := parTan_val x S C t ρ ρ' hC0 ht h1 a pa ua ha hn
    have h1p : UE.val t ρ' onePlusSq = 1 + t * t := by simp [onePlusSq, UE.val]
    cases pa <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · simp only [TE.val, UE.val, iha, Bool.false_eq_true, ↓reduceIte, one_mul]
    · simp only [TE.val, UE.val, iha, ↓reduceIte, h1p]
      set u := UE.val t ρ' ua
      by_cases hu : u = 0
      · simp [hu]
      · have hCinv : C⁻¹ = C * (1 + t * t) :=
          inv_eq_of_mul_eq_one_right (by linear_combination h1)
        rw [mul_inv, hCinv]
        ring
  | .root k a, p, m', h, hn => by
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      simp only [TE.val, UE.val, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact (hn _ (by simp [TE.nodes]) _ (by simp [parTan, ha])).symm
    · simp at hif
  | .exp a, p, m', h, hn => by
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      simp only [TE.val, UE.val, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact (hn _ (by simp [TE.nodes]) _ (by simp [parTan, ha])).symm
    · simp at hif
  | .log a, p, m', h, hn => by
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      simp only [TE.val, UE.val, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact (hn _ (by simp [TE.nodes]) _ (by simp [parTan, ha])).symm
    · simp at hif
  | .atan a, p, m', h, hn => by
    simp only [parTan, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pa, ua⟩, ha, hif⟩ := h
    cases pa
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      simp only [TE.val, UE.val, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact (hn _ (by simp [TE.nodes]) _ (by simp [parTan, ha])).symm
    · simp at hif

/-- Number of expanded top-level terms before splitting sums over products and negations. -/
def termCountTE : TE → ℕ
  | .add a c => termCountTE a + termCountTE c
  | .neg a => termCountTE a
  | .mul a c => termCountTE a * termCountTE c
  | _ => 1

/-- Distribute sums over products and negations (never under `.inv` or function nodes). -/
def splitTermsTE : TE → List TE
  | .add a c => splitTermsTE a ++ splitTermsTE c
  | .neg a => (splitTermsTE a).map .neg
  | .mul a c =>
    (splitTermsTE a).flatMap fun u ↦ (splitTermsTE c).map fun v ↦ .mul u v
  | e => [e]

lemma splitTermsTE_nodes : ∀ (e t : TE), t ∈ splitTermsTE e → ∀ n ∈ t.nodes, n ∈ e.nodes
  | .add a c, t, ht, n, hn => by
    rcases List.mem_append.mp ht with ht | ht
    · exact List.mem_append_left _ (splitTermsTE_nodes a t ht n hn)
    · exact List.mem_append_right _ (splitTermsTE_nodes c t ht n hn)
  | .neg a, t, ht, n, hn => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact splitTermsTE_nodes a u hu n hn
  | .mul a c, t, ht, n, hn => by
    obtain ⟨u, hu, hv0⟩ := List.mem_flatMap.mp ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv0
    rcases List.mem_append.mp hn with hn | hn
    · exact List.mem_append_left _ (splitTermsTE_nodes a u hu n hn)
    · exact List.mem_append_right _ (splitTermsTE_nodes c v hv n hn)
  | .x, t, ht, n, hn | .cst _, t, ht, n, hn | .sin, t, ht, n, hn | .cos, t, ht, n, hn
  | .inv _, t, ht, n, hn | .root _ _, t, ht, n, hn | .exp _, t, ht, n, hn
  | .log _, t, ht, n, hn | .atan _, t, ht, n, hn => by
    rw [List.mem_singleton.mp ht] at hn; exact hn

lemma list_sum_neg {R : Type*} [CommRing R] : ∀ (l : List R), (l.map Neg.neg).sum = -l.sum
  | [] => by simp
  | r :: rs => by simp [list_sum_neg rs]; ring

lemma list_sum_mul_right {R : Type*} [Ring R] (c : R) :
    ∀ (l : List R), (l.map (· * c)).sum = l.sum * c
  | [] => by simp
  | r :: rs => by simp [list_sum_mul_right c rs, add_mul]

lemma list_sum_mul_left {R : Type*} [Ring R] (a : R) :
    ∀ (l : List R), (l.map (a * ·)).sum = a * l.sum
  | [] => by simp
  | r :: rs => by simp [list_sum_mul_left a rs, mul_add]

lemma splitTermsTE_val {E : Type*} [Field E] (x S C : E) (ρ : TE → E) :
    ∀ (e : TE), ((splitTermsTE e).map (TE.val x S C ρ)).sum = TE.val x S C ρ e
  | .add a c => by
    simp only [splitTermsTE, List.map_append, List.sum_append, TE.val,
      splitTermsTE_val x S C ρ a, splitTermsTE_val x S C ρ c]
  | .neg a => by
    simp only [splitTermsTE, List.map_map]
    have h1 : (TE.val x S C ρ ∘ TE.neg) = (Neg.neg ∘ TE.val x S C ρ) := by ext u; rfl
    rw [h1, ← List.map_map, list_sum_neg, splitTermsTE_val x S C ρ a]; rfl
  | .mul a c => by
    simp only [splitTermsTE, TE.val, ← splitTermsTE_val x S C ρ a, ← splitTermsTE_val x S C ρ c]
    induction (splitTermsTE a) with
    | nil => simp
    | cons u us ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, add_mul, ih, List.map_map]
      congr 1
      have h1 : (TE.val x S C ρ ∘ fun v ↦ TE.mul u v) =
          ((TE.val x S C ρ u * ·) ∘ TE.val x S C ρ) := by ext v; rfl
      rw [h1, ← List.map_map, list_sum_mul_left]
  | .x | .cst _ | .sin | .cos | .inv _ | .root _ _ | .exp _ | .log _ | .atan _ => by
    simp [splitTermsTE]

end TE

open TE

/-- Node realization for `parV`. -/
noncomputable def parVRho {E : Type*} [Field E] (b : Bool) (e : TE) (V : E) (ρ : TE → E)
    (n' : UE) : E :=
  if n' = rootV then V
  else match e.nodes.find? (fun n ↦ decide (parV b n = some (false, n'))) with
    | some n => ρ n
    | none => 0

/-- Node realization for `parTan`. -/
noncomputable def parTanRho {E : Type*} [Field E] (e : TE) (C : E) (ρ : TE → E) (n' : UE) : E :=
  if n' = wU then C
  else match e.nodes.find? (fun n ↦ decide (parTan n = some (false, n'))) with
    | some n => ρ n
    | none => 0

/-- Validity checks for `parV`: nonzero `a`, injectivity on `e.nodes`, no collision with `rootV`,
and positive root orders. -/
def parVOK (b : Bool) (a : ℚ) (e : TE) (e₀ : UE) : Bool :=
  (a != 0) &&
    e.nodes.all (fun n ↦ e.nodes.all fun m ↦ decide (parV b n = parV b m) → decide (n = m)) &&
    e.nodes.all (fun n ↦ decide (parV b n ≠ some (false, rootV))) &&
    rootsPos e₀ && rootsPos (shadowV e₀)

/-- The substituted `UE` for `s = sin(a x + b)` (`b = true`) or `c = cos(a x + b)` (`b = false`). -/
def sinCosRead (b : Bool) (a : ℚ) (e : TE) : Option UE :=
  match parV b e with
  | some (true, g') =>
    let e₀ : UE := .mul (.cst (if b then a⁻¹ else -a⁻¹)) g'
    if parVOK b a e e₀ then some e₀ else none
  | _ => none

/-- Validity checks for `parTan`. -/
def parTanOK (a : ℚ) (e : TE) (e₀ : UE) : Bool :=
  (a != 0) &&
    e.nodes.all (fun n ↦ e.nodes.all fun m ↦ decide (parTan n = parTan m) → decide (n = m)) &&
    e.nodes.all (fun n ↦ decide (parTan n ≠ some (false, wU))) &&
    rootsPos e₀ && rootsPos (.add e₀ (.mul (.cst 0) wU))

/-- The substituted `UE` for `t = tan(a x + b)` (`(a (1 + t²))⁻¹ · e(t)`). -/
def tanSubRead (a : ℚ) (e : TE) : Option UE :=
  match parTan e with
  | some (false, e') =>
    let e₀ : UE := .mul (.cst a⁻¹) (tanE e')
    if parTanOK a e e₀ then some e₀ else none
  | _ => none

/-- Decision by `s = sin(a x + b)` (`b = true`) or `c = cos(a x + b)` (`b = false`). -/
def sinCosSubG (D : UE → Option Bool) (b : Bool) (a : ℚ) (e : TE) : Option Bool :=
  (sinCosRead b a e).bind D

/-- Decision by `t = tan(a x + b)`. -/
def tanSubG (D : UE → Option Bool) (a : ℚ) (e : TE) : Option Bool :=
  (tanSubRead a e).bind D

/-- Single-term `sin` / `cos` / `tan` substitution decision. -/
def trigSingleG (D : UE → Option Bool) (a : ℚ) (e : TE) : Option Bool :=
  ((sinCosSubG D true a e).orElse fun _ ↦ sinCosSubG D false a e).orElse fun _ ↦ tanSubG D a e

/-- Combined `sin` / `cos` / `tan` substitution decider, with multi-term parity splitting when
every expanded term is decided elementary. -/
def trigSinCosTanG (D : UE → Option Bool) (a : ℚ) (e : TE) : Option Bool :=
  (trigSingleG D a e).orElse fun _ ↦
    if termCountTE e ≤ 16 then
      let ts := splitTermsTE e
      if 2 ≤ ts.length ∧ ts.all (fun t ↦ trigSingleG D a t == some true) then some true
      else none
    else none

/-- Inspection helper for CLI display: `(kind, e₀)` with `0 ↦ sin`, `1 ↦ cos`, `2 ↦ tan`. -/
def trigSubPlan (D : UE → Option Bool) (a : ℚ) (e : TE) : Option (ℕ × UE × Bool) :=
  match sinCosRead true a e with
  | some e₀ => (D e₀).map fun ans ↦ (0, e₀, ans)
  | none =>
    match sinCosRead false a e with
    | some e₀ => (D e₀).map fun ans ↦ (1, e₀, ans)
    | none =>
      match tanSubRead a e with
      | some e₀ => (D e₀).map fun ans ↦ (2, e₀, ans)
      | none => none

section Proofs

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- rescaled derivation and five realization clauses
/-- Core setup of `s = S` (`b = true`) / `c = C` (`b = false`): the rescaled derivation
`δ = ((±a) V)⁻¹ d/dx`, the realization of `e₁ = shadowV e₀` in `(E, δ)`, and its value. -/
private lemma sinCosRead_core (b : Bool) (a : ℚ) (e : TE) (e₀ : UE)
    (hr : sinCosRead b a e = some e₀)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) :
    ∃ (g' : UE) (U V φ : E) (ρ' : UE → E),
      parV b e = some (true, g') ∧
      e₀ = .mul (.cst (if b then a⁻¹ else -a⁻¹)) g' ∧
      a ≠ 0 ∧ U = (if b then S else C) ∧ V = (if b then C else S) ∧
      V ≠ 0 ∧ U ^ 2 + V ^ 2 = 1 ∧ φ ≠ 0 ∧
      rootsPos e₀ = true ∧ rootsPos (shadowV e₀) = true ∧
      (rescale dE φ).deriv U = 1 ∧
      (∀ z : E, (rescale dE φ).deriv z = 0 → z ∈ Set.range (algebraMap Kc E)) ∧
      @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) ∧
      @UE.Realizes E _ _ (rescale dE φ) U ρ' (shadowV e₀) ∧
      UE.val U ρ' (shadowV e₀) = φ * TE.val x S C ρ e ∧
      UE.val U ρ' e₀ = φ * TE.val x S C ρ e ∧
      ρ' rootV = V ∧
      (∀ n ∈ e.nodes, ∃ n', parV b n = some (false, n') ∧ n' ∈ g'.nodes ∧ ρ' n' = ρ n) ∧
      (rescale dE φ).deriv ((a : E) * x) =
        (rescale dE φ).deriv (((if b then 1 else -1 : ℚ) : E) * U * V⁻¹) /
          (1 + (((if b then 1 else -1 : ℚ) : E) * U * V⁻¹) ^ 2) ∧
      1 + (((if b then 1 else -1 : ℚ) : E) * U * V⁻¹) ^ 2 ≠ 0 := by
  classical
  unfold sinCosRead at hr
  rcases hpv : parV b e with _ | ⟨p, g'⟩
  · rw [hpv] at hr; cases hr
  cases p
  · rw [hpv] at hr; cases hr
  simp only [hpv] at hr
  have hok : parVOK b a e (.mul (.cst (if b then a⁻¹ else -a⁻¹)) g') = true := by
    by_contra hnot
    rw [if_neg hnot] at hr; cases hr
  rw [if_pos hok] at hr
  obtain rfl := Option.some.inj hr
  set e₀ : UE := .mul (.cst (if b then a⁻¹ else -a⁻¹)) g' with he₀
  simp only [parVOK, bne_iff_ne, ne_eq, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨ha0, hinj⟩, hnat⟩, hroots0⟩, hroots1⟩ := hok
  have haE0 : (a : E) ≠ 0 := Rat.cast_ne_zero.mpr ha0
  set U : E := if b then S else C with hU
  set V : E := if b then C else S with hV
  set τ : ℚ := if b then 1 else -1 with hτ
  set σ : ℚ := if b then a else -a with hσ
  have hττ : (τ : E) * τ = 1 := by rw [hτ]; cases b <;> norm_num
  have hτ0 : (τ : E) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hττ; exact zero_ne_one hττ
  have hσ_eq : (σ : E) = (τ : E) * (a : E) := by
    rw [hσ, hτ]; cases b <;> simp
  have hσ0 : (σ : E) ≠ 0 := by rw [hσ_eq]; exact mul_ne_zero hτ0 haE0
  have hU' : U′ = (σ : E) * V := by
    rw [hU, hV, hσ]; cases b <;> simp [hS, hCd]
  have hV' : V′ = -((σ : E) * U) := by
    rw [hU, hV, hσ]; cases b <;> simp [hS, hCd]
  have hUV : U ^ 2 + V ^ 2 = 1 := by
    rw [hU, hV]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linear_combination hSC
  have hV0 : V ≠ 0 := by
    intro h0
    have hU0 : U = 0 := by
      have : (σ : E) * U = 0 := by rw [← neg_eq_zero, ← hV', h0, map_zero]
      exact (mul_eq_zero.mp this).resolve_left hσ0
    rw [hU0, h0] at hUV; norm_num at hUV
  set φ : E := ((σ : E) * V)⁻¹ with hφ
  have hφ0 : φ ≠ 0 := by rw [hφ]; exact inv_ne_zero (mul_ne_zero hσ0 hV0)
  have hd : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun _ ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE φ) (fun k ↦ by
      change φ * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
      rw [deriv_algebraMap k, hC k, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE φ).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ hconst z ((mul_eq_zero.mp hz).resolve_left hφ0)
  have hDU : (rescale dE φ).deriv U = 1 := by rw [hd, hU', hφ]; field_simp
  set q : E := (τ : E) * U * V⁻¹ with hq
  have h1q : 1 + q ^ 2 = (V ^ 2)⁻¹ := by
    rw [hq]; field_simp; linear_combination (U ^ 2) * hττ + hUV
  have h1q0 : 1 + q ^ 2 ≠ 0 := by rw [h1q]; exact inv_ne_zero (pow_ne_zero 2 hV0)
  have hτ' : ((τ : ℚ) : E)′ = 0 := by rw [hτ]; cases b <;> simp
  have ha' : ((a : ℚ) : E)′ = 0 := Differential.deriv_ratCast_L a
  have hdq : q′ = (a : E) * (V ^ 2)⁻¹ := by
    have : q′ = (τ : E) * σ * (U ^ 2 + V ^ 2) / V ^ 2 := by
      rw [hq, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_inv, hτ', hU', hV']
      simp only [smul_eq_mul]; field_simp; ring
    rw [this, hσ_eq, hUV]
    have hτa : (τ : E) * ((τ : E) * (a : E)) = (a : E) := by
      calc (τ : E) * ((τ : E) * (a : E)) = ((τ : E) * τ) * (a : E) := by ring
        _ = (a : E) := by rw [hττ, one_mul]
    rw [hτa]; field_simp
  have hatan : (rescale dE φ).deriv ((a : E) * x) =
      (rescale dE φ).deriv q / (1 + q ^ 2) := by
    have hax : ((a : E) * x)′ = (a : E) := by
      rw [Derivation.leibniz, ha', hx]; simp
    rw [hd, hd, hax, hdq, h1q]; field_simp
  set ρ' : UE → E := parVRho b e V ρ with hρ'
  have hρ'V : ρ' rootV = V := by rw [hρ', parVRho, if_pos rfl]
  have hρ'n : ∀ n ∈ e.nodes, ∀ n', parV b n = some (false, n') → ρ' n' = ρ n := by
    intro n hn n' hsn
    have hne : n' ≠ rootV := fun h0 ↦ hnat n hn (by rw [hsn, h0])
    rw [hρ', parVRho, if_neg hne]
    have hfind : (e.nodes.find? fun m ↦ decide (parV b m = some (false, n'))).isSome := by
      rw [List.find?_isSome]; exact ⟨n, hn, by simp [hsn]⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hfind
    rw [hm]
    have hmm := List.mem_of_find?_eq_some hm
    have hsm : parV b m = some (false, n') := by simpa using List.find?_some hm
    rw [hinj m hmm n hn (by rw [hsm, hsn])]
  have hvsub : ∀ m : TE, (∀ s ∈ m.nodes, s ∈ e.nodes) → ∀ pm m', parV b m = some (pm, m') →
      TE.val x S C ρ m = (if pm then V else 1) * UE.val U ρ' m' := fun m hm pm m' hs ↦
    parV_val x S C ρ ρ' b hSC hV0 m pm m' hs fun n hn n' hsn ↦ hρ'n n (hm n hn) n' hsn
  have harg : ∀ (f : TE → TE) (m : TE), (∀ s ∈ m.nodes, s ∈ (f m).nodes) → f m ∈ e.nodes →
      ∀ s ∈ m.nodes, s ∈ e.nodes := fun f m hf hn s hs ↦ TE.nodes_sub e _ hn s (hf s hs)
  have hσ_inv : ((if b then a⁻¹ else -a⁻¹ : ℚ) : E) = (σ : E)⁻¹ := by
    rw [hσ]; cases b <;> simp [inv_neg]
  have hval0 : UE.val U ρ' e₀ = φ * TE.val x S C ρ e := by
    rw [he₀]
    simp only [UE.val, hσ_inv]
    rw [hvsub e (fun _ hs ↦ hs) true g' hpv, if_pos rfl, hφ]
    field_simp [hσ0, hV0]
  have hval1 : UE.val U ρ' (shadowV e₀) = φ * TE.val x S C ρ e := by
    simp only [shadowV, UE.val, Rat.cast_zero, zero_mul, add_zero, hval0]
  have hn1 : ∀ n', n' ∈ (shadowV e₀).nodes ↔ n' ∈ g'.nodes ∨ n' = rootV := by
    intro n'; simp [shadowV, rootV, he₀, UE.nodes]
  have hR₁ : @UE.Realizes E _ _ (rescale dE φ) U ρ' (shadowV e₀) := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun k a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun c hn hcq P hP ↦ ?_⟩
    · rcases (hn1 _).mp hn with hn | h0
      · obtain ⟨n, hn, hsn⟩ := parV_nodes b e true g' hpv _ hn
        obtain ⟨m, rfl, hm₀⟩ := (parV_node hsn).2.1 k a' rfl
        have hv := hvsub m (harg (TE.root k) m
          (fun s hs ↦ List.mem_append_left _ hs) hn) false a' hm₀
        rw [if_neg Bool.false_ne_true, one_mul] at hv
        rw [hρ'n _ hn _ hsn, ← hv]; exact hRr k m hn
      · simp only [rootV, UE.root.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        rw [show UE.root 2 (.add (.cst 1) (.neg (.mul .x .x))) = rootV from rfl, hρ'V]
        simp only [UE.val]; push_cast; linear_combination hUV
    · rcases (hn1 _).mp hn with hn | h0
      · obtain ⟨n, hn, hsn⟩ := parV_nodes b e true g' hpv _ hn
        obtain ⟨m, rfl, hm₀⟩ := (parV_node hsn).2.2.1 a' rfl
        have hv := hvsub m (harg TE.exp m (fun s hs ↦ List.mem_append_left _ hs) hn) false a' hm₀
        rw [if_neg Bool.false_ne_true, one_mul] at hv
        rw [hρ'n _ hn _ hsn, ← hv, hd, hd]
        obtain ⟨h1, h2⟩ := hRe m hn; exact ⟨by rw [h1]; ring, h2⟩
      · simp [rootV] at h0
    · rcases (hn1 _).mp hn with hn | h0
      · obtain ⟨n, hn, hsn⟩ := parV_nodes b e true g' hpv _ hn
        obtain ⟨m, rfl, hm₀⟩ := (parV_node hsn).2.2.2.1 a' rfl
        have hv := hvsub m (harg TE.log m (fun s hs ↦ List.mem_append_left _ hs) hn) false a' hm₀
        rw [if_neg Bool.false_ne_true, one_mul] at hv
        rw [hρ'n _ hn _ hsn, ← hv, hd, hd]
        obtain ⟨h1, h2⟩ := hRl m hn; exact ⟨by rw [h1]; ring, h2⟩
      · simp [rootV] at h0
    · rcases (hn1 _).mp hn with hn | h0
      · obtain ⟨n, hn, hsn⟩ := parV_nodes b e true g' hpv _ hn
        obtain ⟨m, rfl, hm₀⟩ := (parV_node hsn).2.2.2.2 a' rfl
        have hv := hvsub m (harg TE.atan m (fun s hs ↦ List.mem_append_left _ hs) hn) false a' hm₀
        rw [if_neg Bool.false_ne_true, one_mul] at hv
        rw [hρ'n _ hn _ hsn, ← hv, hd, hd]
        obtain ⟨h1, h2⟩ := hRa m hn; exact ⟨by rw [h1]; ring, h2⟩
      · simp [rootV] at h0
    · rcases (hn1 _).mp hn with hn | h0
      · obtain ⟨n, hn, hsn⟩ := parV_nodes b e true g' hpv _ hn
        obtain ⟨m, rfl, hm₀⟩ := (parV_node hsn).2.2.2.1 _ rfl
        obtain rfl := (parV_node hm₀).1 c rfl
        rw [hρ'n _ hn _ hsn]; exact hRt c hn hcq P hP
      · simp [rootV] at h0
  refine ⟨g', U, V, φ, ρ', rfl, rfl, ha0, rfl, rfl, hV0, hUV, hφ0, hroots0, hroots1, hDU,
    hconst', hDA, hR₁, hval1, hval0, hρ'V, fun n hn ↦ ?_, hatan, h1q0⟩
  obtain ⟨n', hsn, hn'⟩ := parV_nodes_fwd b e true g' hpv n hn
  exact ⟨n', hsn, hn', hρ'n n hn n' hsn⟩

/-- **`sinCosSubG` elementary direction without `TE.Gen`** (for term-by-term splitting). -/
theorem sinCosSubG_hei {D : UE → Option Bool} (hD : UOK D) (b : Bool) (a : ℚ) (e : TE)
    (h : sinCosSubG D b a e = some true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) :
    HasElementaryIntegral (TE.val x S C ρ e) := by
  obtain ⟨e₀, hr, hans⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g', U, V, φ, ρ', -, he₀, -, -, -, -, -, hφ0, hroots0, -, hDU, hconst', hDA, hR₁, -,
    hval0, -, -, -, -⟩ :=
    sinCosRead_core b a e e₀ hr hC hconst x S C ρ hx hS hCd hSC hR
  have hsub0 : ∀ n ∈ e₀.nodes, n ∈ (shadowV e₀).nodes := fun n hn ↦ by
    simp [shadowV, UE.nodes, hn]
  have hR₀ : @UE.Realizes E _ _ (rescale dE φ) U ρ' e₀ :=
    @realizes_mono E _ (rescale dE φ) _ _ _ _ _ hsub0 hR₁
  have hhei := @hei_of_uok Kc E _ _ _ _ (rescale dE φ) hDA _ _ D hD e₀ hans hroots0 hC hconst' U ρ'
    hDU hR₀
  rw [hval0] at hhei
  exact (hasElementaryIntegral_rescale_iff dE φ _ hφ0).mp hhei

set_option maxHeartbeats 6400000 in
-- two subfield steps (root and arctangent) under the rescaled derivation
/-- **`sinCosSubG` is unconditionally correct** (`ans = true ↔ HasElementaryIntegral`) in every
differential field generated over its constants by `x` (`x′ = 1`), `S`, `C` with `S′ = a C`,
`C′ = −a S`, `S² + C² = 1`, and the values of the nodes. -/
theorem sinCosSubG_spec {D : UE → Option Bool} (hD : UOK D) (b : Bool) (a : ℚ) (e : TE)
    (ans : Bool) (h : sinCosSubG D b a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) := by
  classical
  obtain ⟨e₀, hr, hans⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g', U, V, φ, ρ', hpv, he₀, ha0, hU, hV, hV0, hUV, hφ0, hroots0, hroots1, hDU, hconst',
    hDA, hR₁, hval1, -, hρ'V, hfwd, hatan, h1q0⟩ :=
    sinCosRead_core b a e e₀ hr hC hconst x S C ρ hx hS hCd hSC hR
  set e₁ : UE := shadowV e₀ with he₁
  have hn1 : ∀ n', n' ∈ e₁.nodes ↔ n' ∈ g'.nodes ∨ n' = rootV := fun n' ↦ by
    simp [he₁, shadowV, rootV, he₀, UE.nodes]
  have hn0 : ∀ n', n' ∈ e₀.nodes ↔ n' ∈ g'.nodes := fun n' ↦ by simp [he₀, UE.nodes]
  have hD₁ : UOK (fun m ↦ if m = e₁ then some ans else none) := by
    intro m ans' hm K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ₁ hx' hR' hG'
    dsimp only at hm
    split_ifs at hm with hme; subst hme
    obtain rfl := Option.some.inj hm
    have hv : UE.val x' ρ₁ e₁ = UE.val x' ρ₁ e₀ := by simp [he₁, shadowV, UE.val]
    rw [hv]
    have hsub0 : ∀ n ∈ e₀.nodes, n ∈ e₁.nodes := fun n hn ↦
      (hn1 n).mpr (Or.inl ((hn0 n).mp hn))
    have hrt : ρ₁ rootV ^ 2 = 1 + -(x' * x') := by
      have := hR'.1 2 _ ((hn1 rootV).mpr (Or.inr rfl))
      rw [show rootV = UE.root 2 (.add (.cst 1) (.neg (.mul .x .x))) from rfl, this]
      simp [UE.val]
    have hxM : x' ∈ adjoin K' (insert x' (ρ₁ '' {s | s ∈ e₀.nodes})) :=
      subset_adjoin K' _ (Or.inl rfl)
    refine subG_spec e₀ ans (hD e₀ ans hans) hroots0 hC' hc' x' ρ₁ hx'
      (realizes_mono hsub0 hR') (ρ₁ rootV) (1 + -(x' * x'))
      (add_mem (one_mem _) (neg_mem (mul_mem hxM hxM)))
      (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨2, two_pos, hrt⟩) (fun z ↦ ?_)
    refine (adjoin_le_iff.mpr ?_) (hG' z)
    rintro w (rfl | ⟨n, hn, rfl⟩)
    · exact subset_adjoin K' _ (Or.inr (Or.inl rfl))
    · rcases (hn1 n).mp hn with hn | rfl
      · exact subset_adjoin K' _ (Or.inr (Or.inr ⟨n, (hn0 n).mpr hn, rfl⟩))
      · exact subset_adjoin K' _ (Or.inl rfl)
  set q : E := ((if b then 1 else -1 : ℚ) : E) * U * V⁻¹ with hq
  have hVM : V ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ e₁.nodes})) := by
    rw [← hρ'V]; exact subset_adjoin Kc _ (Or.inr ⟨rootV, (hn1 _).mpr (Or.inr rfl), rfl⟩)
  have hUM : U ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ e₁.nodes})) :=
    subset_adjoin Kc _ (Or.inl rfl)
  have hqM : q ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ e₁.nodes})) := by
    rw [hq]
    refine mul_mem (mul_mem ?_ hUM) (inv_mem hVM)
    cases b
    · simp [neg_mem, one_mem]
    · simp [one_mem]
  have key := @subG_spec Kc E _ _ _ _ (rescale dE φ) hDA _ _ e₁ ans
    (hD₁ e₁ ans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)) hroots1 hC hconst' U ρ' hDU hR₁
    ((a : E) * x) q hqM (Or.inr <| Or.inr <| Or.inl ⟨hatan, h1q0⟩)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      set M := adjoin Kc (insert ((a : E) * x) (insert U (ρ' '' {s | s ∈ e₁.nodes})))
      have hwM : (a : E) * x ∈ M := subset_adjoin Kc _ (Or.inl rfl)
      have hU2 : U ∈ M := subset_adjoin Kc _ (Or.inr (Or.inl rfl))
      have hV2 : V ∈ M := by
        rw [← hρ'V]
        exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨rootV, (hn1 _).mpr (Or.inr rfl), rfl⟩))
      intro w hw
      rcases hw with hw | hw | hw | ⟨n, hn, rfl⟩
      · rw [hw]
        have hmem : algebraMap Kc E (a⁻¹ : ℚ) * ((a : E) * x) ∈ M :=
          mul_mem (IntermediateField.algebraMap_mem M (a⁻¹ : ℚ)) hwM
        have hxa : algebraMap Kc E (a⁻¹ : ℚ) * ((a : E) * x) = x := by
          rw [map_ratCast]; push_cast; field_simp [Rat.cast_ne_zero.mpr ha0]
        rwa [hxa] at hmem
      · rw [hw]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hV; rwa [← hV]
        · simp only [↓reduceIte] at hU; rwa [← hU]
      · rw [hw]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hU; rwa [← hU]
        · simp only [↓reduceIte] at hV; rwa [← hV]
      · obtain ⟨n', _, hn', hρeq⟩ := hfwd n hn
        rw [← hρeq]
        exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨n', (hn1 n').mpr (Or.inl hn'), rfl⟩)))
  rw [hval1] at key
  exact key.trans (hasElementaryIntegral_rescale_iff dE φ _ hφ0)

set_option maxHeartbeats 6400000 in
-- rescaled derivation and five realization clauses
/-- Core setup of `t = S/C` (`tan(a x + b)`): the rescaled derivation `δ = (a⁻¹ C²) d/dx`, the
realization of `e₁ = e₀ + 0 · wU` in `(E, δ)`, and its value. -/
private lemma tanSubRead_core (a : ℚ) (e : TE) (e₀ : UE)
    (hr : tanSubRead a e = some e₀)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) :
    ∃ (e' : UE) (t φ : E) (ρ' : UE → E),
      parTan e = some (false, e') ∧
      e₀ = .mul (.cst a⁻¹) (tanE e') ∧
      a ≠ 0 ∧ C ≠ 0 ∧ t * C = S ∧ (1 + t * t) * (C * C) = 1 ∧ 1 + t ^ 2 ≠ 0 ∧ φ ≠ 0 ∧
      rootsPos e₀ = true ∧ rootsPos (.add e₀ (.mul (.cst 0) wU)) = true ∧
      (rescale dE φ).deriv t = 1 ∧
      (∀ z : E, (rescale dE φ).deriv z = 0 → z ∈ Set.range (algebraMap Kc E)) ∧
      @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) ∧
      @UE.Realizes E _ _ (rescale dE φ) t ρ' (.add e₀ (.mul (.cst 0) wU)) ∧
      UE.val t ρ' (.add e₀ (.mul (.cst 0) wU)) = φ * TE.val x S C ρ e ∧
      UE.val t ρ' e₀ = φ * TE.val x S C ρ e ∧
      ρ' wU = C ∧
      (∀ n ∈ e.nodes, ∃ n', parTan n = some (false, n') ∧ n' ∈ e'.nodes ∧ ρ' n' = ρ n) ∧
      (rescale dE φ).deriv ((a : E) * x) = (rescale dE φ).deriv t / (1 + t ^ 2) := by
  classical
  unfold tanSubRead at hr
  rcases hpt : parTan e with _ | ⟨p, e'⟩
  · rw [hpt] at hr; cases hr
  cases p
  · rw [hpt] at hr
    dsimp only at hr
    split_ifs at hr with hok
    obtain rfl := Option.some.inj hr
    set e₀ : UE := .mul (.cst a⁻¹) (tanE e') with he₀
    simp only [parTanOK, bne_iff_ne, ne_eq, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨ha0, hinj⟩, hnw⟩, hroots0⟩, hroots1⟩ := hok
    have haE0 : (a : E) ≠ 0 := Rat.cast_ne_zero.mpr ha0
    have hC0 : C ≠ 0 := by
      intro h0
      have hs0 : S = 0 := by
        have h2 : -((a : E) * S) = 0 := by rw [← hCd, h0, Derivation.map_zero]
        exact (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_left haE0
      rw [h0, hs0] at hSC; norm_num at hSC
    set t : E := S / C with htd
    have ht : t * C = S := by rw [htd]; field_simp
    have h1 : (1 + t * t) * (C * C) = 1 := by
      rw [htd]; field_simp; linear_combination hSC
    have h1t0 : 1 + t ^ 2 ≠ 0 := by
      rw [sq]; exact fun h0 ↦ by rw [h0, zero_mul] at h1; exact zero_ne_one h1
    have hinv : (1 + t * t)⁻¹ = C * C := (eq_inv_of_mul_eq_one_right h1).symm
    have ht' : t′ = (a : E) * (C * C)⁻¹ := by
      have hdiv : t′ = ((a : E) * C * C - S * (-((a : E) * S))) / C ^ 2 := by
        rw [htd, Derivation.leibniz_div, hS, hCd]
        simp only [smul_eq_mul]; field_simp [hC0]
      have hnum : (a : E) * C * C - S * (-((a : E) * S)) = (a : E) := by
        linear_combination (a : E) * hSC
      rw [hdiv, hnum, sq, div_eq_mul_inv]
    set φ : E := (a : E)⁻¹ * (C * C) with hφ
    have hφ0 : φ ≠ 0 := mul_ne_zero (inv_ne_zero haE0) (mul_ne_zero hC0 hC0)
    have hd : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun _ ↦ rfl
    have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) :=
      @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE φ) (fun k ↦ by
        change φ * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
        rw [deriv_algebraMap k, hC k, map_zero, mul_zero])
    have hconst' : ∀ z : E, (rescale dE φ).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
      fun z hz ↦ hconst z ((mul_eq_zero.mp hz).resolve_left hφ0)
    have hDt : (rescale dE φ).deriv t = 1 := by
      rw [hd, ht', hφ]; field_simp [haE0, hC0]
    have ha' : ((a : ℚ) : E)′ = 0 := Differential.deriv_ratCast_L a
    have hatanD : (rescale dE φ).deriv ((a : E) * x) =
        (rescale dE φ).deriv t / (1 + t ^ 2) := by
      have hax : ((a : E) * x)′ = (a : E) := by
        rw [Derivation.leibniz, ha', hx]; simp
      rw [hDt, hd, hax, hφ, sq, one_div, hinv]; field_simp [haE0]
    set ρ' : UE → E := parTanRho e C ρ with hρ'
    have hρ'w : ρ' wU = C := by rw [hρ', parTanRho, if_pos rfl]
    have hρ'n : ∀ n ∈ e.nodes, ∀ n', parTan n = some (false, n') → ρ' n' = ρ n := by
      intro n hn n' hsn
      have hne : n' ≠ wU := fun h0 ↦ hnw n hn (by rw [hsn, h0])
      rw [hρ', parTanRho, if_neg hne]
      have hfind : (e.nodes.find? fun m ↦ decide (parTan m = some (false, n'))).isSome := by
        rw [List.find?_isSome]; exact ⟨n, hn, by simp [hsn]⟩
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hfind
      rw [hm]
      have hmm := List.mem_of_find?_eq_some hm
      have hsm : parTan m = some (false, n') := by simpa using List.find?_some hm
      rw [hinj m hmm n hn (by rw [hsm, hsn])]
    have hvsub : ∀ m : TE, (∀ s ∈ m.nodes, s ∈ e.nodes) → ∀ pm m', parTan m = some (pm, m') →
        TE.val x S C ρ m = (if pm then C else 1) * UE.val t ρ' m' := fun m hm pm m' hs ↦
      parTan_val x S C t ρ ρ' hC0 ht h1 m pm m' hs fun n hn n' hsn ↦ hρ'n n (hm n hn) n' hsn
    have harg : ∀ (f : TE → TE) (m : TE), (∀ s ∈ m.nodes, s ∈ (f m).nodes) → f m ∈ e.nodes →
        ∀ s ∈ m.nodes, s ∈ e.nodes := fun f m hf hn s hs ↦ TE.nodes_sub e _ hn s (hf s hs)
    have hval0 : UE.val t ρ' e₀ = φ * TE.val x S C ρ e := by
      rw [he₀]
      simp only [tanE, dxdt, onePlusSq, UE.val, Rat.cast_inv, Rat.cast_one, hinv]
      have hve := hvsub e (fun _ hs ↦ hs) false e' hpt
      rw [if_neg Bool.false_ne_true, one_mul] at hve
      rw [hve, hφ]; ring
    have hval1 : UE.val t ρ' (.add e₀ (.mul (.cst 0) wU)) = φ * TE.val x S C ρ e := by
      simp only [UE.val, Rat.cast_zero, zero_mul, add_zero, hval0]
    have hn1 : ∀ n' ∈ (UE.add e₀ (.mul (.cst 0) wU)).nodes,
        n' = wU ∨ ∃ n ∈ e.nodes, parTan n = some (false, n') := by
      intro n' hn'
      simp only [he₀, UE.nodes, tanE_nodes, List.nil_append] at hn'
      rcases List.mem_append.mp hn' with hn' | hn'
      · exact Or.inr (parTan_nodes e false e' hpt n' hn')
      · exact Or.inl (List.mem_singleton.mp hn')
    have hR₁ : @UE.Realizes E _ _ (rescale dE φ) t ρ' (.add e₀ (.mul (.cst 0) wU)) := by
      obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
      refine ⟨fun k a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
        fun c hn hcq P hP ↦ ?_⟩
      · rcases hn1 _ hn with h0 | ⟨n, hn, hsn⟩
        · unfold wU at h0
          injection h0 with h1' h2'; subst h1' h2'
          rw [show UE.root 2 (.inv onePlusSq) = wU from rfl, hρ'w]
          simp only [onePlusSq, UE.val, Rat.cast_one, hinv]; ring
        · obtain ⟨m, rfl, hm₀⟩ := (parTan_node hsn).2.1 k a' rfl
          have hv := hvsub m (harg (TE.root k) m
            (fun s hs ↦ List.mem_append_left _ hs) hn) false a' hm₀
          rw [if_neg Bool.false_ne_true, one_mul] at hv
          rw [hρ'n _ hn _ hsn, ← hv]; exact hRr k m hn
      · rcases hn1 _ hn with h0 | ⟨n, hn, hsn⟩
        · cases h0
        · obtain ⟨m, rfl, hm₀⟩ := (parTan_node hsn).2.2.1 a' rfl
          have hv := hvsub m (harg TE.exp m (fun s hs ↦ List.mem_append_left _ hs) hn) false a' hm₀
          rw [if_neg Bool.false_ne_true, one_mul] at hv
          rw [hρ'n _ hn _ hsn, ← hv, hd, hd]
          obtain ⟨h1', h2'⟩ := hRe m hn; exact ⟨by rw [h1']; ring, h2'⟩
      · rcases hn1 _ hn with h0 | ⟨n, hn, hsn⟩
        · cases h0
        · obtain ⟨m, rfl, hm₀⟩ := (parTan_node hsn).2.2.2.1 a' rfl
          have hv := hvsub m (harg TE.log m (fun s hs ↦ List.mem_append_left _ hs) hn) false a' hm₀
          rw [if_neg Bool.false_ne_true, one_mul] at hv
          rw [hρ'n _ hn _ hsn, ← hv, hd, hd]
          obtain ⟨h1', h2'⟩ := hRl m hn; exact ⟨by rw [h1']; ring, h2'⟩
      · rcases hn1 _ hn with h0 | ⟨n, hn, hsn⟩
        · cases h0
        · obtain ⟨m, rfl, hm₀⟩ := (parTan_node hsn).2.2.2.2 a' rfl
          have hv := hvsub m (harg TE.atan m (fun s hs ↦ List.mem_append_left _ hs) hn) false a' hm₀
          rw [if_neg Bool.false_ne_true, one_mul] at hv
          rw [hρ'n _ hn _ hsn, ← hv, hd, hd]
          obtain ⟨h1', h2'⟩ := hRa m hn; exact ⟨by rw [h1']; ring, h2'⟩
      · rcases hn1 _ hn with h0 | ⟨n, hn, hsn⟩
        · cases h0
        · obtain ⟨m, rfl, hm₀⟩ := (parTan_node hsn).2.2.2.1 _ rfl
          obtain rfl := (parTan_node hm₀).1 c rfl
          rw [hρ'n _ hn _ hsn]; exact hRt c hn hcq P hP
    refine ⟨e', t, φ, ρ', rfl, rfl, ha0, hC0, ht, h1, h1t0, hφ0, hroots0, hroots1, hDt, hconst',
      hDA, hR₁, hval1, hval0, hρ'w, fun n hn ↦ ?_, hatanD⟩
    obtain ⟨n', hsn, hn'⟩ := parTan_nodes_fwd e false e' hpt n hn
    exact ⟨n', hsn, hn', hρ'n n hn n' hsn⟩
  · simp [hpt] at hr

/-- **`tanSubG` elementary direction without `TE.Gen`** (for term-by-term splitting). -/
theorem tanSubG_hei {D : UE → Option Bool} (hD : UOK D) (a : ℚ) (e : TE)
    (h : tanSubG D a e = some true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) :
    HasElementaryIntegral (TE.val x S C ρ e) := by
  obtain ⟨e₀, hr, hans⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', t, φ, ρ', -, -, -, -, -, -, -, hφ0, hroots0, -, hDt, hconst', hDA, hR₁, -, hval0,
    -, -, -⟩ :=
    tanSubRead_core a e e₀ hr hC hconst x S C ρ hx hS hCd hSC hR
  have hsub0 : ∀ n ∈ e₀.nodes, n ∈ (UE.add e₀ (.mul (.cst 0) wU)).nodes := fun n hn ↦ by
    simp [UE.nodes, hn]
  have hR₀ : @UE.Realizes E _ _ (rescale dE φ) t ρ' e₀ :=
    @realizes_mono E _ (rescale dE φ) _ _ _ _ _ hsub0 hR₁
  have hhei := @hei_of_uok Kc E _ _ _ _ (rescale dE φ) hDA _ _ D hD e₀ hans hroots0 hC hconst' t ρ'
    hDt hR₀
  rw [hval0] at hhei
  exact (hasElementaryIntegral_rescale_iff dE φ _ hφ0).mp hhei

set_option maxHeartbeats 6400000 in
-- two subfield steps (root and arctangent) under the rescaled derivation
/-- **`tanSubG` is unconditionally correct** (`ans = true ↔ HasElementaryIntegral`) in every
differential field generated over its constants by `x` (`x′ = 1`), `S`, `C` with `S′ = a C`,
`C′ = −a S`, `S² + C² = 1`, and the values of the nodes. -/
theorem tanSubG_spec {D : UE → Option Bool} (hD : UOK D) (a : ℚ) (e : TE)
    (ans : Bool) (h : tanSubG D a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) := by
  classical
  obtain ⟨e₀, hr, hans⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', t, φ, ρ', hpt, he₀, ha0, hC0, ht, h1, h1t0, hφ0, hroots0, hroots1, hDt, hconst',
    hDA, hR₁, hval1, -, hρ'w, hfwd, hatanD⟩ :=
    tanSubRead_core a e e₀ hr hC hconst x S C ρ hx hS hCd hSC hR
  set e₁ : UE := .add e₀ (.mul (.cst 0) wU) with he₁
  have hn1 : ∀ n', n' ∈ e₁.nodes ↔ n' ∈ e'.nodes ∨ n' = wU := fun n' ↦ by
    simp [he₁, he₀, tanE_nodes, wU, onePlusSq, UE.nodes]
  have hn0 : ∀ n', n' ∈ e₀.nodes ↔ n' ∈ e'.nodes := fun n' ↦ by
    simp [he₀, tanE_nodes, UE.nodes]
  have hD₁ : UOK (fun m ↦ if m = e₁ then some ans else none) := by
    intro m ans' hm K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ₁ hx' hR' hG'
    dsimp only at hm
    split_ifs at hm with hme; subst hme
    obtain rfl := Option.some.inj hm
    have hv : UE.val x' ρ₁ e₁ = UE.val x' ρ₁ e₀ := by simp [he₁, UE.val]
    rw [hv]
    have hsub0 : ∀ n ∈ e₀.nodes, n ∈ e₁.nodes := fun n hn ↦
      (hn1 n).mpr (Or.inl ((hn0 n).mp hn))
    have hwmem : wU ∈ e₁.nodes := (hn1 wU).mpr (Or.inr rfl)
    have hw2 : ρ₁ wU ^ 2 = UE.val x' ρ₁ (.inv onePlusSq) := hR'.1 2 _ hwmem
    refine subG_spec e₀ ans (hD e₀ ans hans) hroots0 hC' hc' x' ρ₁ hx'
      (realizes_mono hsub0 hR') (ρ₁ wU) (UE.val x' ρ₁ (.inv onePlusSq))
      (UE.val_mem_of_nodes x' ρ₁ _ (subset_adjoin _ _ (Or.inl rfl)) _ (by
        intro n hn; simp [onePlusSq, UE.nodes] at hn))
      (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨2, two_pos, hw2⟩) (fun z ↦ ?_)
    refine (adjoin_le_iff.mpr ?_) (hG' z)
    rintro w (rfl | ⟨n, hn, rfl⟩)
    · exact subset_adjoin K' _ (Or.inr (Or.inl rfl))
    · rcases (hn1 n).mp hn with hn | rfl
      · exact subset_adjoin K' _ (Or.inr (Or.inr ⟨n, (hn0 n).mpr hn, rfl⟩))
      · exact subset_adjoin K' _ (Or.inl rfl)
  have hwmem : wU ∈ e₁.nodes := (hn1 wU).mpr (Or.inr rfl)
  have key := @subG_spec Kc E _ _ _ _ (rescale dE φ) hDA _ _ e₁ ans
    (hD₁ e₁ ans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)) hroots1 hC hconst' t ρ' hDt hR₁
    ((a : E) * x) t (subset_adjoin Kc _ (Or.inl rfl))
    (Or.inr <| Or.inr <| Or.inl ⟨hatanD, h1t0⟩)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      set M := adjoin Kc (insert ((a : E) * x) (insert t (ρ' '' {s | s ∈ e₁.nodes})))
      have hwM : (a : E) * x ∈ M := subset_adjoin Kc _ (Or.inl rfl)
      have htM : t ∈ M := subset_adjoin Kc _ (Or.inr (Or.inl rfl))
      have hCM : C ∈ M := subset_adjoin Kc _ (Or.inr (Or.inr ⟨wU, hwmem, hρ'w⟩))
      intro w hw
      rcases hw with hw | hw | hw | ⟨n, hn, rfl⟩
      · rw [hw]
        have hmem : algebraMap Kc E (a⁻¹ : ℚ) * ((a : E) * x) ∈ M :=
          mul_mem (IntermediateField.algebraMap_mem M (a⁻¹ : ℚ)) hwM
        have hxa : algebraMap Kc E (a⁻¹ : ℚ) * ((a : E) * x) = x := by
          rw [map_ratCast]; push_cast; field_simp [Rat.cast_ne_zero.mpr ha0]
        rwa [hxa] at hmem
      · rw [hw, ← ht]; exact mul_mem htM hCM
      · rw [hw]; exact hCM
      · obtain ⟨n', _, hn', hρeq⟩ := hfwd n hn
        rw [← hρeq]
        exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨n', (hn1 n').mpr (Or.inl hn'), rfl⟩)))
  rw [hval1] at key
  exact key.trans (hasElementaryIntegral_rescale_iff dE φ _ hφ0)

theorem trigSingleG_hei {D : UE → Option Bool} (hD : UOK D) (a : ℚ) (e : TE)
    (h : trigSingleG D a e = some true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) :
    HasElementaryIntegral (TE.val x S C ρ e) := by
  unfold trigSingleG at h
  rcases h1 : sinCosSubG D true a e with _ | b1
  · rw [h1, Option.orElse_none] at h
    rcases h2 : sinCosSubG D false a e with _ | b2
    · rw [h2, Option.orElse_none] at h
      exact tanSubG_hei hD a e h hC hconst x S C ρ hx hS hCd hSC hR
    · rw [h2, Option.orElse_some] at h
      obtain rfl := Option.some.inj h
      exact sinCosSubG_hei hD false a e h2 hC hconst x S C ρ hx hS hCd hSC hR
  · rw [h1, Option.orElse_some, Option.orElse_some] at h
    obtain rfl := Option.some.inj h
    exact sinCosSubG_hei hD true a e h1 hC hconst x S C ρ hx hS hCd hSC hR

theorem trigSingleG_spec {D : UE → Option Bool} (hD : UOK D) (a : ℚ) (e : TE) (ans : Bool)
    (h : trigSingleG D a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) := by
  unfold trigSingleG at h
  rcases h1 : sinCosSubG D true a e with _ | b1
  · rw [h1, Option.orElse_none] at h
    rcases h2 : sinCosSubG D false a e with _ | b2
    · rw [h2, Option.orElse_none] at h
      exact tanSubG_spec hD a e ans h hC hconst x S C ρ hx hS hCd hSC hR hG
    · rw [h2, Option.orElse_some] at h
      obtain rfl := Option.some.inj h
      exact sinCosSubG_spec hD false a e b2 h2 hC hconst x S C ρ hx hS hCd hSC hR hG
  · rw [h1, Option.orElse_some, Option.orElse_some] at h
    obtain rfl := Option.some.inj h
    exact sinCosSubG_spec hD true a e b1 h1 hC hconst x S C ρ hx hS hCd hSC hR hG

private lemma hei_list_sum : ∀ (l : List E), (∀ z ∈ l, HasElementaryIntegral z) →
    HasElementaryIntegral l.sum
  | [], _ => by simpa using hasElementaryIntegral_of_deriv (0 : E)
  | z :: zs, hl =>
    (hl z (List.mem_cons_self ..)).add
      (hei_list_sum zs fun w hw ↦ hl w (List.mem_cons_of_mem _ hw))

/-- **`trigSinCosTanG` is unconditionally correct** (`ans = true ↔ HasElementaryIntegral`). -/
theorem trigSinCosTanG_spec {D : UE → Option Bool} (hD : UOK D) (a : ℚ) (e : TE) (ans : Bool)
    (h : trigSinCosTanG D a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) := by
  unfold trigSinCosTanG at h
  rcases h1 : trigSingleG D a e with _ | b1
  · rw [h1, Option.orElse_none] at h
    dsimp only at h
    split_ifs at h with htc hts
    obtain rfl := Option.some.inj h
    simp only [true_iff]
    rw [← TE.splitTermsTE_val x S C ρ e]
    refine hei_list_sum _ ?_
    intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
    have hts_all := List.all_eq_true.mp hts.2 t ht
    rw [beq_iff_eq] at hts_all
    exact trigSingleG_hei hD a t hts_all hC hconst x S C ρ hx hS hCd hSC
      (TE.realizes_mono (TE.splitTermsTE_nodes e t ht) hR)
  · rw [h1, Option.orElse_some] at h
    obtain rfl := Option.some.inj h
    exact trigSingleG_spec hD a e b1 h1 hC hconst x S C ρ hx hS hCd hSC hR hG

end Proofs

/-- Combined `UE` decider after `sin` / `cos` / `tan` substitution: `chebDecide`, `bqPartD`
(`uDecideKA`, `uDecideORX`), `uDecideKX`, and denominator clearing inside radicals (`RSQ.sqRun`). -/
def trigSubUD (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  let base : UE → Option Bool := fun e ↦
    ((chebDecide search cert e).orElse fun _ ↦ bqPartD e).orElse fun _ ↦ uDecideKX search cert e
  fun e ↦ (base e).orElse fun _ ↦ RSQ.sqRun base e

theorem trigSubUD_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (trigSubUD search cert) := by
  have hcheb : UOK (chebDecide search cert) :=
    fun e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      chebDecide_spec search cert e ans h hC hc x ρ hx hR hG
  have hkx : UOK (uDecideKX search cert) :=
    fun e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideKX_spec search cert e ans h hC hc x ρ hx hR hG
  have hbase : UOK (fun e ↦
      ((chebDecide search cert e).orElse fun _ ↦ bqPartD e).orElse fun _ ↦
        uDecideKX search cert e) :=
    UOK.orElse (UOK.orElse hcheb bqPartD_ok) hkx
  exact UOK.orElse hbase (RSQ.sqRun_ok _ hbase)

/-- **The `sin(a x + b)` / `cos(a x + b)` / `tan(a x + b)` decider** with `trigSubUD`. -/
def trigSinCosTan (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (a : ℚ) (e : TE) : Option Bool :=
  trigSinCosTanG (trigSubUD search cert) a e

/-- **`trigSinCosTan` is unconditionally correct**, for every search and every certificate
function. -/
theorem trigSinCosTan_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE))
    (a : ℚ) (e : TE) (ans : Bool) (h : trigSinCosTan search cert a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) :=
  trigSinCosTanG_spec (trigSubUD_ok search cert) a e ans h hC hconst x S C ρ hx hS hCd hSC hR hG

end Uni
