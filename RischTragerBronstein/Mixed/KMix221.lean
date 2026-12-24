import RischTragerBronstein.Mixed.KRed212
import RischTragerBronstein.Mixed.KProj221
import RischTragerBronstein.Mixed.OneRadX

/-!
# (a221) A sum of eigen-terms on `yⁿ = G` with several non-elementary classes

a212's `uDecideKMix` splits a class decided *elementary* off a sum `∑ Rⱼ(x) yʲ` and decides the
rest; a sum with two non-elementary classes was left open: it needs "the sum elementary ⇒ the
class elementary". That is `Uni.KR221.proj_elem` (`Mixed/KProj221.lean`): under the data
`EigCurve.Hyp` of the curve (which make `1, y, …, yⁿ⁻¹` independent over `C(x)` for every field of
constants `C`), for `d ∣ n` the trace from `C(x, y)` down to `C(x, y^d)` of a Liouville form is a
Liouville form, and the trace of `∑ Rⱼ yʲ` is `d` times its part `∑_{d ∣ j} Rⱼ yʲ`.

* `projRead d e`: the part `∑_{d ∣ j} Rⱼ yʲ` of `e`, as an expression with the node of `e`
  (`none` unless `hypOK` holds for the radicand, `d ∣ n`);
* `projN D d e`: `some false` when `D` decides the part "not elementary";
  **`projN_ok : UOK D → UOK (projN D d)`**;
* `uDecideKN D k` (**`uDecideKN_ok`**): `uDecideKMix D 6`, else the parts for the divisors `d` of
  `n`, decided in the same way (`k` levels);
* `krInner2 search cert` (**`krInner2_ok`**): a212's inner decider with the one-radical deciders
  over `ℚ` (`uDecideORX`) before the Möbius/Kummer front end;
* `uDecideKRN search cert` (**`uDecideKRN_ok`**, `uDecideKRN_correct`): the decider of the tool,
  `uDecideKN (krInner2 search cert) 2`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Biquad EigU

namespace KR221

open KR212

/-- **The part `∑_{d ∣ j} Rⱼ yʲ`** of a sum `e = ∑ Rⱼ(x) yʲ`, `y = root(n, g)` its only node,
`g` a polynomial with the data `EigCurve.Hyp` (`hypOK`), `d ∣ n`. -/
def projRead (d : ℕ) (e : UE) : Option UE :=
  match e.nodes.head? with
  | some (.root n g) =>
    if nodesIn e [.root n g] = true then
      (polyOf g).bind fun p ↦
        if isZero p || n == 0 then none
        else (readAll (n, g) (summands e)).bind fun ts0 ↦
          (mkData n p [1] [1]).bind fun dat ↦
            if hypOK n p dat.P dat.Θ dat.fs && decide (0 < d) && decide (d ∣ n) &&
                (ts0.map (normT n p)).any (fun t ↦ decide (d ∣ t.1)) &&
                (ts0.map (normT n p)).any (fun t ↦ !decide (d ∣ t.1)) then
              some (.add (sumU (((ts0.map (normT n p)).filter fun t ↦ decide (d ∣ t.1)).map
                  (termU (.root n g))))
                (.mul (.cst 0) (.root n g)))
            else none
    else none
  | _ => none

/-- **"Not elementary" from a part**: `some false` when `D` decides the part
`∑_{d ∣ j} Rⱼ yʲ` not elementary. -/
def projN (D : UE → Option Bool) (d : ℕ) (e : UE) : Option Bool :=
  (projRead d e).bind fun e' ↦ if D e' = some false then some false else none

set_option maxHeartbeats 1600000 in
-- the part as an expression, its value, `proj_elem`
/-- **`projN` is correct**: a sum whose part `∑_{d ∣ j} Rⱼ yʲ` has no elementary integral has
none (`proj_elem`). -/
theorem projN_ok {D : UE → Option Bool} (hD : UOK D) (d : ℕ) : UOK (projN D d) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  classical
  obtain ⟨e', he', hD'⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at hD' with hf
  obtain rfl := Option.some.inj hD'
  unfold projRead at he'
  split at he'
  · next n g hhead =>
    split_ifs at he' with hN
    obtain ⟨p, hp, he'⟩ := Option.bind_eq_some_iff.mp he'
    split_ifs at he' with hc
    obtain ⟨ts0, hts0, he'⟩ := Option.bind_eq_some_iff.mp he'
    obtain ⟨dat, hdat, he'⟩ := Option.bind_eq_some_iff.mp he'
    split_ifs at he' with hok
    obtain rfl := Option.some.inj he'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hH, hd⟩, hdn⟩, -⟩, -⟩ := hok
    simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hc
    obtain ⟨hp0, hn⟩ := hc
    obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
    have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦
      Curves.MT.Front.P_ne_zero hC x hx q hq
    have hy : ρ (.root n g) ^ n = P x p :=
      (hR.1 _ _ (hmem _ (List.mem_singleton.mpr rfl))).trans (polyOf_val x ρ _ p hp)
    have hy0 : ρ (.root n g) ≠ 0 := fun h0 ↦ hP p hp0 (by rw [← hy, h0, zero_pow hn])
    obtain ⟨w, hwdef⟩ : ∃ w : UE, w = UE.root n g := ⟨_, rfl⟩
    rw [← hwdef] at hf
    have hwe : w ∈ e.nodes := by rw [hwdef]; exact hmem _ (List.mem_singleton.mpr rfl)
    have hww : w ∈ w.nodes := self_mem_nodesU e w hwe
    obtain ⟨ts, htsdef⟩ : ∃ ts : List (ℕ × CPoly ℚ × CPoly ℚ), ts = ts0.map (normT n p) :=
      ⟨_, rfl⟩
    rw [← htsdef] at hf
    set e' := UE.add (sumU ((ts.filter fun t ↦ decide (d ∣ t.1)).map (termU w)))
      (.mul (.cst 0) w) with he'def
    have hnodes : ∀ s ∈ e'.nodes, s ∈ e.nodes := by
      intro s hs
      simp only [he'def, UE.nodes, List.mem_append, List.nil_append] at hs
      rcases hs with hs | hs
      · obtain ⟨t, ht, hst⟩ := sumU_nodes _ s hs
        obtain ⟨t', -, rfl⟩ := List.mem_map.mp ht
        exact nodes_sub e w hwe s (termU_nodes w t' s hst)
      · exact nodes_sub e w hwe s hs
    have hwmem : w ∈ e'.nodes := by
      simp only [he'def, UE.nodes, List.mem_append, List.nil_append]
      exact Or.inr hww
    have hR' : Realizes x ρ e' := realizes_mono hnodes hR
    have hG' : Gen Kc x ρ e' := fun z ↦
      gen_mono hG _ (fun s hs ↦ by rw [List.mem_singleton.mp (hsub s hs), ← hwdef]; exact hwmem)
        (insert x (ρ '' {t | t ∈ e'.nodes})) (Set.mem_insert _ _)
        (fun s hs ↦ Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩) z
    have key := hD e' false hf Kc E hC hconst x ρ hx hR' hG'
    have hne : ¬ HasElementaryIntegral (UE.val x ρ e') := fun h ↦ by simpa using key.mpr h
    refine ⟨fun h ↦ (by cases h), fun hel ↦ absurd ?_ hne⟩
    have hw : UE.val x ρ w = ρ (.root n g) := by rw [hwdef]; rfl
    have hval : UE.val x ρ e = (ts.map fun t ↦ fr x t.2 * ρ (.root n g) ^ t.1).sum := by
      rw [summands_val x ρ e, readAll_val x ρ hP (n, g) hy0 _ ts0 hts0, htsdef,
        ← norm_sum x (ρ (.root n g)) n hn p hy hy0 ts0]
    have hval' : UE.val x ρ e' = ((ts.filter fun t ↦ decide (d ∣ t.1)).map
        fun t ↦ fr x t.2 * ρ (.root n g) ^ t.1).sum := by
      rw [he'def]
      simp only [UE.val, Rat.cast_zero, zero_mul, add_zero]
      rw [sumU_val, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
      change UE.val x ρ (termU w t) = _
      rw [termU_val, hw]
    have hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮ρ (.root n g)⟯ := fun z ↦ by
      have hz : z ∈ adjoin Kc ({x} ∪ {ρ (.root n g)} : Set E) :=
        gen_mono hG [.root n g] hsub _ (Or.inl rfl)
          (fun s hs ↦ Or.inr (by rw [List.mem_singleton.mp hs]; rfl)) z
      rw [← adjoin_adjoin_left] at hz
      exact hz
    have hxm : x ∈ Kc⟮x⟯ := mem_adjoin_simple_self Kc x
    have hpe := proj_elem hC x (ρ (.root n g)) hx (hypOK_sound hH) hy hgen d hd hdn
      (ts.map fun t ↦ (t.1, fr x t.2))
      (fun t ht ↦ by
        obtain ⟨t', -, rfl⟩ := List.mem_map.mp ht
        exact div_mem (Curves.MT.Front.P_mem _ x hxm _) (Curves.MT.Front.P_mem _ x hxm _))
      (by
        rw [List.map_map]
        rw [hval] at hel
        exact hel)
    rw [hval']
    rw [List.filter_map, List.map_map] at hpe
    exact hpe
  · cases he'

/-- The divisors `d` of `n` with `1 < d < n`, `n` the order of the radical of `e` (not trusted:
`projN_ok` holds for every `d`). -/
def projDs (e : UE) : List ℕ :=
  match e.nodes.head? with
  | some (.root n _) => (List.range n).filter fun d ↦ decide (1 < d) && decide (d ∣ n)
  | _ => []

/-- **Sums with several non-elementary classes**: `uDecideKMix D 6`, else "not elementary" from
a part `∑_{d ∣ j} Rⱼ yʲ` decided in the same way (`k` levels). -/
def uDecideKN (D : UE → Option Bool) : ℕ → UE → Option Bool
  | 0 => uDecideKMix D 6
  | k + 1 => orD193 (uDecideKMix D 6) fun e ↦
      (projDs e).findSome? fun d ↦ projN (uDecideKN D k) d e

theorem uDecideKN_ok {D : UE → Option Bool} (hD : UOK D) : ∀ k : ℕ, UOK (uDecideKN D k)
  | 0 => uDecideKMix_ok hD 6
  | k + 1 => orD193_ok (uDecideKMix_ok hD 6) fun e ans h ↦ by
      obtain ⟨d, -, hd⟩ := List.exists_of_findSome?_eq_some h
      exact projN_ok (uDecideKN_ok hD k) d e ans hd

/-- **The inner decider of the tool**: a189/a193's eigen deciders, then the one-radical deciders
over `ℚ` (`uDecideORX`: the residue-free class, a square root with one pole at a time over the
field of the point; it decides `x(x + 1)(x⁵ + x + 1) √((x + 1)(x⁵ + x + 1))/(x² + 3)`, genus 2
with poles, in 0.6 s, where a212's `krInner` runs for 10 s without a decision), then a212's
`krInner` (`mobInnerD`, `uDecideRQM`). -/
def krInner2 (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  ((eigD e).orElse fun _ ↦ uDecideORX e).orElse fun _ ↦ krInner search cert e

theorem krInner2_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (krInner2 search cert) :=
  (eigD_ok.orElse uDecideORX_ok).orElse (krInner_ok search cert)

/-- **The decision of the tool**: a212's `uDecideKMix` with the inner decider `krInner2`, then
the parts (`2` levels). -/
def uDecideKRN (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  uDecideKN (krInner2 search cert) 2

theorem uDecideKRN_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (uDecideKRN search cert) :=
  uDecideKN_ok (krInner2_ok search cert) 2

/-- `uDecideKRN` in the shape of `UCorrect` (`radDecideD_spec`: the `where` form). -/
theorem uDecideKRN_correct (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UCorrect.{0} (uDecideKRN search cert) :=
  fun e ans h Kc E _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKRN_ok search cert e ans h Kc E hC hc x ρ hx hR hG

/-- The divisor `d` whose part decides (for the text; not trusted), with the part. -/
def projTrace (D : UE → Option Bool) (k : ℕ) (e : UE) : Option (ℕ × UE) :=
  (projDs e).findSome? fun d ↦
    (projRead d e).bind fun e' ↦ if uDecideKN D k e' = some false then some (d, e') else none

end KR221

end Uni
