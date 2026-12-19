import RischTragerBronstein.Mixed.TrigSinSub
import RischTragerBronstein.Mixed.UnifiedBudget

/-!
# Sums mixing the two parities under `u = sin(a x + b)` / `u = cos(a x + b)` (a177)

`Mixed/TrigSinSub.lean` reads a term odd in the complementary function `V` (`V² = 1 − U²`) as
`V · g₁(U)` and decides `±a⁻¹ g₁(u)` after the change of variable; a sum of terms of both
parities was decided only when every term was elementary. Here the whole sum
`V g₁(U) + g₂(U)` is read at once:

  `∫ (V g₁(U) + g₂(U)) dx = ±a⁻¹ ∫ (g₁(u) + g₂(u) √(1 − u²)/(1 − u²)) du`,

an expression in `u`, the nodes of `g₁`, `g₂` and the node `rootV = √(1 − u²)`, which the
decider of unified expressions decides in its own field (`mixRead_spec`, `trigMixG_spec`: an
equivalence, so *not elementary* answers pass). The independence of the two parity pieces — the
eigenspaces of `√(1 − u²) ↦ −√(1 − u²)` over the field of the nodes of `g₁`, `g₂`
(`Differential.hasElementaryIntegral_quadratic_split`, `KumBiquad.split_sub`) — is used by the
decider of the image where it holds (`runBiquadU`, the certificates of `uRun`), and is not assumed
where it fails (`√(1 − u²)` in the field of the other nodes: `√(cos² x)` among the radicals).

The field of the image is the field of the sum without `a x`, an arctangent over it
(`subG_spec`), with the derivation `(±a V)⁻¹ d/dx` (`hasElementaryIntegral_rescale_iff`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open TE

open private sinCosRead_core from RischTragerBronstein.Mixed.TrigSinSub

namespace TE

/-- A list of terms as a sum (no trailing zero). -/
def sumTE : List TE → TE
  | [] => .cst 0
  | [t] => t
  | t :: s :: r => .add t (sumTE (s :: r))

lemma sumTE_val {E : Type*} [Field E] (x S C : E) (ρ : TE → E) :
    ∀ l : List TE, TE.val x S C ρ (sumTE l) = (l.map (TE.val x S C ρ)).sum
  | [] => by simp [sumTE, TE.val]
  | [t] => by simp [sumTE]
  | t :: s :: r => by
    rw [sumTE, TE.val, sumTE_val x S C ρ (s :: r)]; simp

lemma sumTE_nodes : ∀ (l : List TE) (n : TE), n ∈ (sumTE l).nodes ↔ ∃ t ∈ l, n ∈ t.nodes
  | [], n => by simp [sumTE, TE.nodes]
  | [t], n => by simp [sumTE]
  | t :: s :: r, n => by
    rw [sumTE, TE.nodes, List.mem_append, sumTE_nodes (s :: r) n]; simp

lemma splitTermsTE_ne_nil : ∀ e : TE, splitTermsTE e ≠ []
  | .add a c => by simp [splitTermsTE, splitTermsTE_ne_nil a]
  | .neg a => by simp [splitTermsTE, splitTermsTE_ne_nil a]
  | .mul a c => by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (splitTermsTE_ne_nil a)
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (splitTermsTE_ne_nil c)
    intro h
    have : TE.mul u v ∈ splitTermsTE (.mul a c) :=
      List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
    rw [h] at this; cases this
  | .x | .cst _ | .sin | .cos | .inv _ | .root _ _ | .exp _ | .log _ | .atan _ => by
    simp [splitTermsTE]

/-- Every node of the expression is a node of one of its terms. -/
lemma splitTermsTE_nodes_rev : ∀ (e n : TE), n ∈ e.nodes → ∃ t ∈ splitTermsTE e, n ∈ t.nodes
  | .add a c, n, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨t, ht, h⟩ := splitTermsTE_nodes_rev a n hn
      exact ⟨t, List.mem_append_left _ ht, h⟩
    · obtain ⟨t, ht, h⟩ := splitTermsTE_nodes_rev c n hn
      exact ⟨t, List.mem_append_right _ ht, h⟩
  | .neg a, n, hn => by
    obtain ⟨t, ht, h⟩ := splitTermsTE_nodes_rev a n hn
    exact ⟨.neg t, List.mem_map.mpr ⟨t, ht, rfl⟩, h⟩
  | .mul a c, n, hn => by
    obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil _ (splitTermsTE_ne_nil a)
    obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil _ (splitTermsTE_ne_nil c)
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨t, ht, h⟩ := splitTermsTE_nodes_rev a n hn
      exact ⟨.mul t v₀, List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨v₀, hv₀, rfl⟩⟩,
        List.mem_append_left _ h⟩
    · obtain ⟨t, ht, h⟩ := splitTermsTE_nodes_rev c n hn
      exact ⟨.mul u₀ t, List.mem_flatMap.mpr ⟨u₀, hu₀, List.mem_map.mpr ⟨t, ht, rfl⟩⟩,
        List.mem_append_right _ h⟩
  | .x, n, hn | .cst _, n, hn | .sin, n, hn | .cos, n, hn => by simp [TE.nodes] at hn
  | .inv a, n, hn => ⟨_, List.mem_singleton.mpr rfl, hn⟩
  | .root _ _, n, hn => ⟨_, List.mem_singleton.mpr rfl, hn⟩
  | .exp _, n, hn => ⟨_, List.mem_singleton.mpr rfl, hn⟩
  | .log _, n, hn => ⟨_, List.mem_singleton.mpr rfl, hn⟩
  | .atan _, n, hn => ⟨_, List.mem_singleton.mpr rfl, hn⟩

lemma sum_filter_add {R : Type*} [AddCommMonoid R] (p : TE → Bool) (f : TE → R) :
    ∀ l : List TE, ((l.filter p).map f).sum + ((l.filter fun t ↦ !p t).map f).sum = (l.map f).sum
  | [] => by simp
  | t :: r => by
    have ih := sum_filter_add p f r
    cases hp : p t
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.map_cons, List.sum_cons]
      rw [← ih]; abel
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.map_cons, List.sum_cons]
      rw [← ih]; abel

end TE

/-- The complementary function `V` of `U = sin` (`b = true`) or `U = cos` (`b = false`). -/
def vTE (b : Bool) : TE := if b then .cos else .sin

/-- A term odd in `V`. -/
def isOddV (b : Bool) (t : TE) : Bool :=
  match parV b t with
  | some (true, _) => true
  | _ => false

/-- The terms of `e` (sums distributed over products) odd in `V`, and the others. -/
def mixParts (b : Bool) (e : TE) : TE × TE :=
  (sumTE ((splitTermsTE e).filter (isOddV b)),
    sumTE ((splitTermsTE e).filter fun t ↦ !isOddV b t))

/-- `±a⁻¹ (g₁ + g₂ √(1 − u²)/(1 − u²))`. -/
def mixImg (b : Bool) (a : ℚ) (g₁ g₂ : UE) : UE :=
  .mul (.cst (if b then a⁻¹ else -a⁻¹)) (.add g₁ (.mul g₂ (.mul rootV (.inv oneMinusSqU))))

/-- **The image of `o + ev`**, `o = V g₁(U)` odd and `ev = g₂(U)` even in `V`:
`±a⁻¹ (g₁(u) + g₂(u) √(1 − u²)/(1 − u²))`. The checks of `sinCosRead` (the nodes read
injectively, none read as `√(1 − u²)`, `a ≠ 0`) are those of the odd expression `o + V ev`. -/
def mixRead (b : Bool) (a : ℚ) (o ev : TE) : Option UE :=
  match sinCosRead b a (.add o (.mul (vTE b) ev)), parV b o, parV b ev with
  | some _, some (true, g₁), some (false, g₂) =>
    if rootsPos (mixImg b a g₁ g₂) then some (mixImg b a g₁ g₂) else none
  | _, _, _ => none

/-- Decision of a sum of both parities by `u = sin(a x + b)` (`b = true`) or `cos(a x + b)`. -/
def trigMixG (D : UE → Option Bool) (b : Bool) (a : ℚ) (e : TE) : Option Bool :=
  if termCountTE e ≤ 16 then
    (mixRead b a (mixParts b e).1 (mixParts b e).2).bind D
  else none

/-- Both substitutions in turn. -/
def trigMixBoth (D : UE → Option Bool) (a : ℚ) (e : TE) : Option Bool :=
  (trigMixG D true a e).orElse fun _ ↦ trigMixG D false a e

section Proofs

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the core of `sinCosRead` on `o + V ev`, then one arctangent step
/-- **`mixRead` is an equivalence**: in every differential field generated over its constants by
`x` (`x′ = 1`), `S`, `C` (`S′ = a C`, `C′ = −a S`, `S² + C² = 1`) and the nodes of `o + ev`, a
decision of the image by a correct decider of unified expressions is one of `o + ev`. -/
theorem mixRead_spec {D : UE → Option Bool} (hD : UOK D) (b : Bool) (a : ℚ) (o ev : TE)
    (em : UE) (ans : Bool) (hr : mixRead b a o ev = some em) (hans : D em = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ (.add o ev))
    (hG : TE.Gen Kc x S C ρ (.add o ev)) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ o + TE.val x S C ρ ev) := by
  classical
  unfold mixRead at hr
  rcases hsr : sinCosRead b a (.add o (.mul (vTE b) ev)) with _ | e₀
  · simp [hsr] at hr
  rcases hpo : parV b o with _ | ⟨po, g₁⟩
  · simp [hsr, hpo] at hr
  rcases hpe : parV b ev with _ | ⟨pe, g₂⟩
  · cases po <;> simp [hsr, hpo, hpe] at hr
  cases po
  · simp [hsr, hpo, hpe] at hr
  cases pe
  swap
  · simp [hsr, hpo, hpe] at hr
  simp only [hsr, hpo, hpe] at hr
  by_cases hrp : rootsPos (mixImg b a g₁ g₂) = true
  swap
  · rw [ite_cond_eq_false _ _ (eq_false hrp)] at hr; cases hr
  rw [ite_cond_eq_true _ _ (eq_true hrp)] at hr
  obtain rfl := Option.some.inj hr
  have hnst : ∀ n, n ∈ (TE.add o (.mul (vTE b) ev)).nodes ↔ n ∈ (TE.add o ev).nodes := by
    intro n; cases b <;> simp [TE.nodes, vTE]
  have hRs : TE.Realizes x S C ρ (.add o (.mul (vTE b) ev)) :=
    TE.realizes_mono (fun n hn ↦ (hnst n).mp hn) hR
  obtain ⟨g', U, V, φ, ρ', hpv, he₀, ha0, hU, hV, hV0, hUV, hφ0, -, hroots1, hDU, hconst',
    hDA, hR₁, -, -, hρ'V, hfwd, hatan, h1q0⟩ :=
    sinCosRead_core b a _ e₀ hsr hC hconst x S C ρ hx hS hCd hSC hRs
  have hg' : g' = .add g₁ (.mul (.cst 1) g₂) := by
    have h1 : parV b (.add o (.mul (vTE b) ev)) = some (true, .add g₁ (.mul (.cst 1) g₂)) := by
      cases b <;> simp [parV, vTE, hpo, hpe]
    rw [h1] at hpv
    exact (Prod.mk.inj (Option.some.inj hpv)).2.symm
  set em : UE := mixImg b a g₁ g₂ with hem
  have hnm : ∀ n', n' ∈ em.nodes ↔ n' ∈ g₁.nodes ∨ n' ∈ g₂.nodes ∨ n' = rootV := fun n' ↦ by
    simp [hem, mixImg, rootV, oneMinusSqU, UE.nodes]
  have hn1 : ∀ n', n' ∈ (shadowV e₀).nodes ↔ n' ∈ g₁.nodes ∨ n' ∈ g₂.nodes ∨ n' = rootV :=
    fun n' ↦ by simp [shadowV, rootV, he₀, hg', UE.nodes]
  have hRm : @UE.Realizes E _ _ (rescale dE φ) U ρ' em :=
    @realizes_mono E _ (rescale dE φ) _ _ _ _ _ (fun n hn ↦ (hn1 n).mpr ((hnm n).mp hn)) hR₁
  -- the values
  have hρ : ∀ n ∈ (TE.add o (.mul (vTE b) ev)).nodes, ∀ n', parV b n = some (false, n') →
      ρ' n' = ρ n := by
    intro n hn n' hsn
    obtain ⟨n'', hsn', -, hρe⟩ := hfwd n hn
    rw [hsn] at hsn'
    obtain rfl := (Prod.mk.inj (Option.some.inj hsn')).2
    exact hρe
  have hV0' : (if b then C else S) ≠ 0 := by rw [← hV]; exact hV0
  have hvo := parV_val x S C ρ ρ' b hSC hV0' o true g₁ hpo
    (fun n hn ↦ hρ n ((hnst n).mpr (List.mem_append_left _ hn)))
  have hve := parV_val x S C ρ ρ' b hSC hV0' ev false g₂ hpe
    (fun n hn ↦ hρ n ((hnst n).mpr (List.mem_append_right _ hn)))
  rw [← hV, ← hU] at hvo
  rw [← hU] at hve
  simp only [↓reduceIte, Bool.false_eq_true, one_mul] at hvo hve
  have haE0 : (a : E) ≠ 0 := Rat.cast_ne_zero.mpr ha0
  have hφU : φ * U′ = 1 := hDU
  have hU' : U′ = ((if b then a else -a : ℚ) : E) * V := by
    rw [hU, hV]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, hCd]; push_cast; ring
    · simp only [↓reduceIte, hS]
  have hφV : φ * V = ((if b then a⁻¹ else -a⁻¹ : ℚ) : E) := by
    rw [hU'] at hφU
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hφU ⊢
      push_cast at hφU ⊢
      have h : φ * V * (a : E) = -1 := by linear_combination -hφU
      have h2 : φ * V = φ * V * (a : E) * (a : E)⁻¹ := by field_simp
      rw [h2, h]; ring
    · simp only [↓reduceIte] at hφU ⊢
      push_cast
      have h : φ * V * (a : E) = 1 := by linear_combination hφU
      have h2 : φ * V = φ * V * (a : E) * (a : E)⁻¹ := by field_simp
      rw [h2, h]; ring
  have h1U : (1 : E) + -(U * U) = V * V := by linear_combination -hUV
  have hvalm : UE.val U ρ' em = φ * (TE.val x S C ρ o + TE.val x S C ρ ev) := by
    rw [hem, mixImg]
    simp only [UE.val, oneMinusSqU, Rat.cast_one, h1U, hvo, hve, ← hφV]
    rw [show UE.val U ρ' rootV = ρ' rootV from rfl, hρ'V]
    field_simp
  -- the arctangent step `a x`
  set q : E := ((if b then 1 else -1 : ℚ) : E) * U * V⁻¹ with hq
  have hVM : V ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ em.nodes})) := by
    rw [← hρ'V]
    exact subset_adjoin Kc _ (Or.inr ⟨rootV, (hnm _).mpr (Or.inr (Or.inr rfl)), rfl⟩)
  have hUM : U ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ em.nodes})) :=
    subset_adjoin Kc _ (Or.inl rfl)
  have hqM : q ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ em.nodes})) := by
    rw [hq]
    refine mul_mem (mul_mem ?_ hUM) (inv_mem hVM)
    cases b
    · simp [one_mem]
    · simp [one_mem]
  have key := @subG_spec Kc E _ _ _ _ (rescale dE φ) hDA _ _ em ans
    (hD em ans hans) hrp hC hconst' U ρ' hDU hRm
    ((a : E) * x) q hqM (Or.inr <| Or.inr <| Or.inl ⟨hatan, h1q0⟩)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      set M := adjoin Kc (insert ((a : E) * x) (insert U (ρ' '' {s | s ∈ em.nodes})))
      have hwM : (a : E) * x ∈ M := subset_adjoin Kc _ (Or.inl rfl)
      have hU2 : U ∈ M := subset_adjoin Kc _ (Or.inr (Or.inl rfl))
      have hV2 : V ∈ M := by
        rw [← hρ'V]
        exact subset_adjoin Kc _
          (Or.inr (Or.inr ⟨rootV, (hnm _).mpr (Or.inr (Or.inr rfl)), rfl⟩))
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
      · obtain ⟨n', _, hn', hρeq⟩ := hfwd n ((hnst n).mpr hn)
        rw [← hρeq]
        rw [hg'] at hn'
        have hn'' : n' ∈ g₁.nodes ∨ n' ∈ g₂.nodes := by
          simpa [UE.nodes] using hn'
        exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨n', (hnm n').mpr
          (hn''.elim Or.inl fun h ↦ Or.inr (Or.inl h)), rfl⟩)))
  rw [hvalm] at key
  exact key.trans (hasElementaryIntegral_rescale_iff dE φ _ hφ0)

/-- **`trigMixG` is unconditionally correct** (`ans = true ↔ HasElementaryIntegral`): the sum of
the terms odd in `V` and the sum of the others, read together. -/
theorem trigMixG_spec {D : UE → Option Bool} (hD : UOK D) (b : Bool) (a : ℚ) (e : TE)
    (ans : Bool) (h : trigMixG D b a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) := by
  unfold trigMixG at h
  split_ifs at h with htc
  obtain ⟨em, hr, hans⟩ := Option.bind_eq_some_iff.mp h
  have hnodes : ∀ n, n ∈ (TE.add (mixParts b e).1 (mixParts b e).2).nodes ↔ n ∈ e.nodes := by
    intro n
    simp only [TE.nodes, mixParts, List.mem_append, TE.sumTE_nodes, List.mem_filter]
    constructor
    · rintro (⟨t, ⟨ht, -⟩, hn⟩ | ⟨t, ⟨ht, -⟩, hn⟩) <;> exact TE.splitTermsTE_nodes e t ht n hn
    · intro hn
      obtain ⟨t, ht, hnt⟩ := TE.splitTermsTE_nodes_rev e n hn
      cases hp : isOddV b t
      · exact Or.inr ⟨t, ⟨ht, by simp [hp]⟩, hnt⟩
      · exact Or.inl ⟨t, ⟨ht, hp⟩, hnt⟩
  have hval : TE.val x S C ρ (mixParts b e).1 + TE.val x S C ρ (mixParts b e).2 =
      TE.val x S C ρ e := by
    simp only [mixParts, TE.sumTE_val]
    rw [TE.sum_filter_add, TE.splitTermsTE_val]
  have hG' : TE.Gen Kc x S C ρ (.add (mixParts b e).1 (mixParts b e).2) := by
    intro z
    have hset : {t | t ∈ (TE.add (mixParts b e).1 (mixParts b e).2).nodes} =
        {t | t ∈ e.nodes} := Set.ext fun n ↦ hnodes n
    rw [hset]; exact hG z
  have key := mixRead_spec hD b a _ _ em ans hr hans hC hconst x S C ρ hx hS hCd hSC
    (TE.realizes_mono (fun n hn ↦ (hnodes n).mp hn) hR) hG'
  rwa [hval] at key

theorem trigMixBoth_spec {D : UE → Option Bool} (hD : UOK D) (a : ℚ) (e : TE)
    (ans : Bool) (h : trigMixBoth D a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) := by
  unfold trigMixBoth at h
  rcases h1 : trigMixG D true a e with _ | b1
  · rw [h1, Option.orElse_none] at h
    exact trigMixG_spec hD false a e ans h hC hconst x S C ρ hx hS hCd hSC hR hG
  · rw [h1, Option.orElse_some] at h
    obtain rfl := Option.some.inj h
    exact trigMixG_spec hD true a e b1 h1 hC hconst x S C ρ hx hS hCd hSC hR hG

end Proofs

/-- The decider of the image: `trigSubUD` (`chebDecide`, `bqPartD`, `uDecideKX`, denominators
taken out of radicals), then the first answer of a certificate of the search (`uSearchAns`). -/
def trigMixUD (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  fun e ↦ (trigSubUD search cert e).orElse fun _ ↦ uSearchAns (search e) e

theorem trigMixUD_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (trigMixUD search cert) :=
  UOK.orElse (trigSubUD_ok search cert)
    (fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uSearchAns_spec (search e) e ans h hC hc x ρ hx hR hG)

/-- **Sums of both parities in `sin(a x + b)`, `cos(a x + b)`** decided by one substitution. -/
def trigMix (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (a : ℚ) (e : TE) : Option Bool :=
  trigMixBoth (trigMixUD search cert) a e

/-- **`trigMix` is unconditionally correct**, for every search and every certificate function. -/
theorem trigMix_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE))
    (a : ℚ) (e : TE) (ans : Bool) (h : trigMix search cert a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) :=
  trigMixBoth_spec (trigMixUD_ok search cert) a e ans h hC hconst x S C ρ hx hS hCd hSC hR hG

end Uni
