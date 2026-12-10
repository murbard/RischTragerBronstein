import RischTragerBronstein.Mixed.Tan4RouteX
import RischTragerBronstein.Mixed.UnifiedPairExp
import RischTragerBronstein.Mixed.UnifiedExpSumBase2

/-!
# Two arguments in a denominator: sums of parts (a112)

`t4DecideX` decides `B/D` when the residue at the factor `sd` of `D` in the top exponential is
not constant (*not elementary*) or when the integrand is exactly `c D′/D`. A sum
`c D′/D + g` with `g` free of denominators in the two exponentials (`D′/D + 1`, `D′/D + cos x`,
`D′/D + cos x/x`), or a sum over several denominators (`D₁′/D₁ + D₂′/D₂`), has no answer there.

Here the summands of the reading are grouped by their denominators in the two exponentials
(`dkey`, untrusted); each group, padded with `0 · n` for the four nodes `i`, `v`, `τ₁`, `τ₂` so
that it generates the same field (`zsum`), is decided on its own: by `t4DecideX` when it has
such a denominator, by the deciders of sums of exponentials over `ℚ(i)(x)(v)` otherwise
(`t4Rest`: `xbDecideC2`, `xbDecide`, `xbDecideU`). The integral of the sum is elementary when
every part is, and not elementary when exactly one part is not (`combL_spec`:
`HasElementaryIntegral.add/.sub`). When a part is not elementary and the parts give no answer
(two parts not elementary), the whole is tried by `t4DecideX` (a non-constant residue of one
part is a residue of the sum), when the other summands have only monomial denominators
(`wholeOK`, a gate for the time: the search on the whole grows with them).

* `t4Sum`, `t4Sum_ok : UOK t4Sum`; `tDecideT4S = runTrigN t4Sum`, `tDecideT4S_spec`,
  `tDecideT4S_tok`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace T4S

/-! ### Summands, groups -/

/-- The summands of a tree (sums and negations flattened). -/
def adds : UE → List UE
  | .add a b => adds a ++ adds b
  | .neg a => (adds a).map .neg
  | .x => [.x]
  | .cst q => [.cst q]
  | .mul a b => [.mul a b]
  | .inv a => [.inv a]
  | .root n a => [.root n a]
  | .exp a => [.exp a]
  | .log a => [.log a]
  | .atan a => [.atan a]

/-- `t₀ + (t₁ + … + 0)`. -/
def sumT4 : List UE → UE
  | [] => .cst 0
  | t :: ts => .add t (sumT4 ts)

section Vals

variable {F : Type*} [Field F] (x : F) (ρ : UE → F)

lemma sum_map_negU : ∀ l : List UE,
    ((l.map UE.neg).map (UE.val x ρ)).sum = -((l.map (UE.val x ρ)).sum)
  | [] => by simp
  | t :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_negU l, UE.val]
    ring

lemma adds_val : ∀ e : UE, ((adds e).map (UE.val x ρ)).sum = UE.val x ρ e
  | .add a b => by simp [adds, UE.val, adds_val a, adds_val b]
  | .neg a => by rw [adds, sum_map_negU, adds_val a, UE.val]
  | .x => by simp [adds]
  | .cst _ => by simp [adds]
  | .mul _ _ => by simp [adds]
  | .inv _ => by simp [adds]
  | .root _ _ => by simp [adds]
  | .exp _ => by simp [adds]
  | .log _ => by simp [adds]
  | .atan _ => by simp [adds]

lemma sumT4_val : ∀ l : List UE, UE.val x ρ (sumT4 l) = (l.map (UE.val x ρ)).sum
  | [] => by simp [sumT4, UE.val]
  | t :: l => by simp [sumT4, UE.val, sumT4_val l]

end Vals

lemma adds_nodes : ∀ e : UE, ∀ t ∈ adds e, ∀ s ∈ t.nodes, s ∈ e.nodes
  | .add a b, t, ht, s, hs => by
    simp only [adds, List.mem_append] at ht
    simp only [UE.nodes, List.mem_append]
    rcases ht with ht | ht
    · exact Or.inl (adds_nodes a t ht s hs)
    · exact Or.inr (adds_nodes b t ht s hs)
  | .neg a, t, ht, s, hs => by
    simp only [adds, List.mem_map] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    exact adds_nodes a t' ht' s hs
  | .x, t, ht, s, hs => by simp only [adds, List.mem_singleton] at ht; subst ht; exact hs
  | .cst _, t, ht, s, hs => by simp only [adds, List.mem_singleton] at ht; subst ht; exact hs
  | .mul _ _, t, ht, s, hs => by simp only [adds, List.mem_singleton] at ht; subst ht; exact hs
  | .inv _, t, ht, s, hs => by simp only [adds, List.mem_singleton] at ht; subst ht; exact hs
  | .root _ _, t, ht, s, hs => by simp only [adds, List.mem_singleton] at ht; subst ht; exact hs
  | .exp _, t, ht, s, hs => by simp only [adds, List.mem_singleton] at ht; subst ht; exact hs
  | .log _, t, ht, s, hs => by simp only [adds, List.mem_singleton] at ht; subst ht; exact hs
  | .atan _, t, ht, s, hs => by simp only [adds, List.mem_singleton] at ht; subst ht; exact hs

lemma sumT4_nodes : ∀ (l : List UE), ∀ s ∈ (sumT4 l).nodes, ∃ t ∈ l, s ∈ t.nodes
  | [], s, hs => by simp [sumT4, UE.nodes] at hs
  | t :: l, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · exact ⟨t, List.mem_cons_self .., h⟩
    · obtain ⟨t', ht', h'⟩ := sumT4_nodes l s h
      exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩

/-- The nodes of a node are nodes. -/
lemma nodes_closed : ∀ (w s : UE), s ∈ w.nodes → ∀ r ∈ s.nodes, r ∈ w.nodes
  | .x, s, h, _, _ => by simp [UE.nodes] at h
  | .cst _, s, h, _, _ => by simp [UE.nodes] at h
  | .add a b, s, h, r, hr => by
    simp only [UE.nodes, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (nodes_closed a s h r hr)
    · exact Or.inr (nodes_closed b s h r hr)
  | .mul a b, s, h, r, hr => by
    simp only [UE.nodes, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (nodes_closed a s h r hr)
    · exact Or.inr (nodes_closed b s h r hr)
  | .neg a, s, h, r, hr => by
    simp only [UE.nodes] at h ⊢
    exact nodes_closed a s h r hr
  | .inv a, s, h, r, hr => by
    simp only [UE.nodes] at h ⊢
    exact nodes_closed a s h r hr
  | .root k a, s, h, r, hr => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (nodes_closed a s h r hr)
    · simp only [UE.nodes, List.mem_append, List.mem_singleton] at hr
      exact hr
  | .exp a, s, h, r, hr => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (nodes_closed a s h r hr)
    · simp only [UE.nodes, List.mem_append, List.mem_singleton] at hr
      exact hr
  | .log a, s, h, r, hr => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (nodes_closed a s h r hr)
    · simp only [UE.nodes, List.mem_append, List.mem_singleton] at hr
      exact hr
  | .atan a, s, h, r, hr => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (nodes_closed a s h r hr)
    · simp only [UE.nodes, List.mem_append, List.mem_singleton] at hr
      exact hr

lemma mem_zsum_nodes : ∀ (ns : List UE) (n : UE), n ∈ ns → ∀ s ∈ n.nodes, s ∈ (zsum ns).nodes
  | [], n, hn, _, _ => by simp at hn
  | m :: ns, n, hn, s, hs => by
    simp only [zsum, UE.nodes, List.mem_append, List.nil_append]
    rcases List.mem_cons.mp hn with rfl | hn
    · exact Or.inr hs
    · exact Or.inl (mem_zsum_nodes ns n hn s hs)

/-- **The groups** (not trusted): the summands with the key of the first one, then the others,
grouped in the same way (`fuel` the number of summands). -/
def grpF (key : UE → List UE) : ℕ → List UE → List (List UE)
  | _, [] => []
  | 0, t :: ts => [t :: ts]
  | n + 1, t :: ts =>
    (t :: ts.filter fun s ↦ key s == key t) :: grpF key n (ts.filter fun s ↦ !(key s == key t))

lemma sum_filter_split {F : Type*} [Field F] (f : UE → F) (p : UE → Bool) : ∀ l : List UE,
    ((l.filter p).map f).sum + ((l.filter fun s ↦ !p s).map f).sum = (l.map f).sum
  | [] => by simp
  | t :: l => by
    have ih := sum_filter_split f p l
    cases hp : p t <;> simp [List.filter_cons, hp] <;> linear_combination ih

lemma grpF_sum {F : Type*} [Field F] (f : UE → F) (key : UE → List UE) : ∀ (n : ℕ) (l : List UE),
    ((grpF key n l).map fun g ↦ (g.map f).sum).sum = (l.map f).sum
  | _, [] => by simp [grpF]
  | 0, t :: ts => by simp [grpF]
  | n + 1, t :: ts => by
    rw [grpF, List.map_cons, List.sum_cons, grpF_sum f key n, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons, ← sum_filter_split f (fun s ↦ key s == key t) ts]
    ring

lemma grpF_mem (key : UE → List UE) : ∀ (n : ℕ) (l : List UE), ∀ g ∈ grpF key n l, ∀ t ∈ g, t ∈ l
  | _, [], g, hg, _, _ => by simp [grpF] at hg
  | 0, t :: ts, g, hg, s, hs => by
    simp only [grpF, List.mem_singleton] at hg
    subst hg
    exact hs
  | n + 1, t :: ts, g, hg, s, hs => by
    rw [grpF, List.mem_cons] at hg
    rcases hg with rfl | hg
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_filter.mp hs).1
    · exact List.mem_cons_of_mem _ (List.mem_filter.mp (grpF_mem key n _ g hg s hs)).1

/-! ### Combining the decisions of the parts -/

/-- Two decisions: elementary and `b` is `b`; not elementary and elementary is not
elementary. -/
def comb2 : Option Bool → Option Bool → Option Bool
  | some true, some b => some b
  | some false, some true => some false
  | _, _ => none

section Comb

variable {F : Type*} [Field F] [Differential F] [CharZero F]

lemma hei_zero : HasElementaryIntegral (0 : F) := by
  have h := hasElementaryIntegral_of_deriv (0 : F)
  rwa [map_zero] at h

/-- **The decisions of the parts are the decision of the sum.** -/
theorem combL_spec : ∀ (l : List (Option Bool × F)) (ans : Bool),
    (l.map Prod.fst).foldr comb2 (some true) = some ans →
    (∀ p ∈ l, ∀ b, p.1 = some b → (b = true ↔ HasElementaryIntegral p.2)) →
    (ans = true ↔ HasElementaryIntegral (l.map Prod.snd).sum)
  | [], ans, h, _ => by
    simp only [List.map_nil, List.foldr_nil, Option.some.injEq] at h
    subst h
    simp only [List.map_nil, List.sum_nil, true_iff]
    exact hei_zero
  | (r, v) :: l, ans, h, hp => by
    simp only [List.map_cons, List.foldr_cons, List.sum_cons] at h ⊢
    have hp0 := hp (r, v) List.mem_cons_self
    have hpl : ∀ p ∈ l, ∀ b, p.1 = some b → (b = true ↔ HasElementaryIntegral p.2) :=
      fun p hm ↦ hp p (List.mem_cons_of_mem _ hm)
    generalize hrest : (l.map Prod.fst).foldr comb2 (some true) = rr at h
    match r, rr, h with
    | some true, some b, h =>
      simp only [comb2, Option.some.injEq] at h
      subst h
      have hv := (hp0 true rfl).mp rfl
      rw [combL_spec l b hrest hpl]
      refine ⟨fun h2 ↦ hv.add h2, fun h2 ↦ ?_⟩
      have := h2.sub hv
      rwa [add_sub_cancel_left] at this
    | some false, some true, h =>
      simp only [comb2, Option.some.injEq] at h
      subst h
      have hl := (combL_spec l true hrest hpl).mp rfl
      refine ⟨fun h0 ↦ Bool.noConfusion h0, fun h2 ↦ ?_⟩
      have := h2.sub hl
      rw [add_sub_cancel_right] at this
      exact Bool.noConfusion ((hp0 false rfl).mpr this)
    | some true, none, h => simp [comb2] at h
    | some false, some false, h => simp [comb2] at h
    | some false, none, h => simp [comb2] at h
    | none, _, h => simp [comb2] at h

end Comb

end T4S

open T4S

/-! ### The decider -/

/-- The inverses of a tree. -/
def t4Invs : UE → List UE
  | .inv a => a :: t4Invs a
  | .add a b => t4Invs a ++ t4Invs b
  | .mul a b => t4Invs a ++ t4Invs b
  | .neg a => t4Invs a
  | _ => []

/-- A constant multiple of one of the two exponentials (`c · τ`, the reading of `τ⁻¹`). -/
def monoN (n₁ n₂ : UE) : UE → Bool
  | .mul (.cst _) a => monoN n₁ n₂ a
  | .mul a (.cst _) => monoN n₁ n₂ a
  | a => decide (a = n₁) || decide (a = n₂)

/-- **The key of a summand** (not trusted): its denominators with one of the two exponentials,
other than constant multiples of the exponentials themselves. -/
def dkey (n₁ n₂ t : UE) : List UE :=
  ((t4Invs t).filter fun a ↦ (decide (n₁ ∈ a.nodes) || decide (n₂ ∈ a.nodes)) &&
    !monoN n₁ n₂ a).dedup

/-- A product of constants, `i` and the two exponentials (a denominator that is a monomial). -/
def monoK (n₁ n₂ : UE) : UE → Bool
  | .cst _ => true
  | .mul a b => monoK n₁ n₂ a && monoK n₁ n₂ b
  | a => decide (a = UT.kap) || decide (a = n₁) || decide (a = n₂)

/-- The gate of the whole (not trusted): the summands without a denominator in the two
exponentials have only monomial denominators (the search on the whole grows with the other
denominators: `x/(2 + cos(eˣ) cos x) + cos x/x` takes `14` s). -/
def wholeOK (n₁ n₂ e : UE) : Bool :=
  (adds e).all fun t ↦ !(dkey n₁ n₂ t).isEmpty || (t4Invs t).all (monoK n₁ n₂)

/-- **The remainder**: sums of exponentials over `ℚ(i)(x)(v)` (`xbDecideC2`, `xbDecide`,
`xbDecideU`). -/
def t4Rest (e : UE) : Option Bool :=
  ((xbDecideC2 e).orElse fun _ ↦ xbDecide e).orElse fun _ ↦ xbDecideU e

theorem t4Rest_ok : UOK t4Rest := (xbDecideC2_ok.orElse xbDecide_ok).orElse xbDecideU_ok

/-- **One part**: `t4DecideX` with a denominator in the two exponentials, `t4Rest` without. -/
def partDec (n₁ n₂ P : UE) : Option Bool :=
  if (dkey n₁ n₂ P).isEmpty then t4Rest P else t4DecideX P

theorem partDec_ok (n₁ n₂ : UE) : UOK (partDec n₁ n₂) := by
  intro e ans h
  unfold partDec at h
  split_ifs at h
  · exact t4Rest_ok e ans h
  · exact t4DecideX_ok e ans h

/-- **Sums with two arguments in a denominator**: the reading of `t4Decide`; the summands
grouped by their denominators in the two exponentials; one group: `t4DecideX`; several: each
group, padded with the four nodes, by `partDec`, the decisions combined (`comb2`); when a
group is not elementary and the groups give no answer, `t4DecideX` on the whole (`wholeOK`). -/
def t4Sum (e : UE) : Option Bool :=
  match baseNodes e with
  | [.exp a1] =>
    match xbNs a1 e with
    | [n₁, n₂] =>
      if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.exp a1) ||
            decide (s = n₁) || decide (s = n₂)) &&
          decide (UT.kap ∈ e.nodes) && decide (UE.exp a1 ∈ e.nodes) then
        let gs := grpF (dkey n₁ n₂) (adds e).length (adds e)
        if gs.length ≤ 1 then t4DecideX e
        else
          let rs := gs.map fun g ↦ partDec n₁ n₂ (.add (sumT4 g) (zsum [UT.kap, UE.exp a1, n₁, n₂]))
          (rs.foldr comb2 (some true)).orElse fun _ ↦
            if rs.contains (some false) && wholeOK n₁ n₂ e then t4DecideX e else none
      else none
    | _ => none
  | _ => none

set_option maxHeartbeats 1600000 in
-- the parts: their nodes, their values, `combL_spec`
theorem t4Sum_ok : UOK t4Sum := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold t4Sum at h
  split at h
  · rename_i a1 _
    split at h
    · rename_i n₁ n₂ hns
      split at h
      swap
      · cases h
      rename_i hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        at hok
      obtain ⟨⟨hall, hκm⟩, hbm⟩ := hok
      have hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.exp a1 ∨ s = n₁ ∨ s = n₂ := by
        intro s hs
        have := hall s hs
        tauto
      have hnsm : ∀ N ∈ xbNs a1 e, N ∈ e.nodes := fun N hN ↦ by
        rw [xbNs] at hN
        have h1 := (List.mem_filter.mp hN).1
        rw [expNodes, List.mem_dedup] at h1
        exact (List.mem_filter.mp h1).1
      have h1m : n₁ ∈ e.nodes := hnsm n₁ (by rw [hns]; simp)
      have h2m : n₂ ∈ e.nodes := hnsm n₂ (by rw [hns]; simp)
      set pad := zsum [UT.kap, UE.exp a1, n₁, n₂] with hpad
      have hpadm : ∀ n ∈ [UT.kap, UE.exp a1, n₁, n₂], n ∈ e.nodes := by
        intro n hn
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl <;> assumption
      set gs := grpF (dkey n₁ n₂) (adds e).length (adds e) with hgs
      have hparts : (gs.map fun g ↦ partDec n₁ n₂ (.add (sumT4 g) pad)).foldr comb2 (some true) =
          some ans → (ans = true ↔ HasElementaryIntegral (UE.val x ρ e)) := by
        intro h
        have hsub : ∀ g ∈ gs, ∀ s ∈ (UE.add (sumT4 g) pad).nodes, s ∈ e.nodes := by
          intro g hg s hs
          rcases List.mem_append.mp hs with hs | hs
          · obtain ⟨t, ht, hst⟩ := sumT4_nodes g s hs
            exact adds_nodes e t (grpF_mem _ _ _ g hg t ht) s hst
          · obtain ⟨n, hn, hsn⟩ := zsum_nodes _ s hs
            exact nodes_closed e n (hpadm n hn) s hsn
        have hsup : ∀ g ∈ gs, ∀ s ∈ e.nodes, s ∈ (UE.add (sumT4 g) pad).nodes := by
          intro g _ s hs
          refine List.mem_append_right _ (mem_zsum_nodes _ s ?_ s (self_mem_nodesU e s hs))
          rcases hnodes s hs with rfl | rfl | rfl | rfl <;> simp
        set l : List (Option Bool × F') := gs.map fun g ↦
          (partDec n₁ n₂ (.add (sumT4 g) pad), UE.val x ρ (sumT4 g)) with hl
        have hfst : l.map Prod.fst =
            gs.map fun g ↦ partDec n₁ n₂ (.add (sumT4 g) pad) := by
          rw [hl, List.map_map]
          rfl
        have hsnd : (l.map Prod.snd).sum = UE.val x ρ e := by
          rw [hl, List.map_map, ← adds_val x ρ e,
            ← grpF_sum (UE.val x ρ) (dkey n₁ n₂) (adds e).length (adds e)]
          congr 1
          refine List.map_congr_left fun g _ ↦ ?_
          simp only [Function.comp_apply, sumT4_val]
        rw [← hfst] at h
        rw [← hsnd]
        refine combL_spec l ans h ?_
        intro p hp b hb
        rw [hl, List.mem_map] at hp
        obtain ⟨g, hg, rfl⟩ := hp
        have hv : UE.val x ρ (.add (sumT4 g) pad) = UE.val x ρ (sumT4 g) := by
          rw [UE.val, hpad, zsum_val, add_zero]
        rw [← hv]
        exact partDec_ok n₁ n₂ _ b hb K' F' hC hconst x ρ hx
          (realizes_mono (hsub g hg) hR) (gen_sub hG (hsup g hg))
      dsimp only at h
      split_ifs at h with hlen hc
      · exact t4DecideX_ok e ans h K' F' hC hconst x ρ hx hR hG
      · rcases orElse_some_T h with h | h
        · exact hparts h
        · exact t4DecideX_ok e ans h K' F' hC hconst x ρ hx hR hG
      · rcases orElse_some_T h with h | h
        · exact hparts h
        · cases h
    · cases h
  · cases h

/-- `runTrigN` with `t4Sum`. -/
def tDecideT4S (bs : List UE) (e : UTN) : Option Bool := runTrigN t4Sum bs e

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Sines and cosines of two arguments in a denominator, sums of parts**: an answer of
`tDecideT4S` is the decision, in every differential field generated over its constants by `x`,
the values `S j`, `C j` of the sines and the cosines of the arguments `bⱼ`
(`Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`) and the values of the other nodes. -/
theorem tDecideT4S_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideT4S bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : UE.Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigN_spec t4Sum t4Sum_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Spec

theorem tDecideT4S_tok : TOK tDecideT4S :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideT4S_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
