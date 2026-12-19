import RischTragerBronstein.Mixed.UnifiedTrigEPLog

/-!
# An arctangent as the primitive beside exponentials and sines (a177)

`Mixed/UnifiedTrigEPLog.lean` (a173) proves the character splitting of sums of exponentials over
the primitive base `C(x)(v)` for `v = log u` **and** `v = atan u` (`hom_primBase`,
`hasElementaryIntegral_term_of_sum_primBase`, `prim_deriv` for both), but its decider `xlPFor`
reads the coefficients with `toMEn` of `Mixed/UnifiedExpSumLog.lean`, which has no case for an
arctangent node: `exp(2x) sin(3x) atan x` was refused by the reader, not by the certificates of
`Tower.Tower3Spec.expPrim` (`rationalCheck` is Hermite's reduction, valid over `ℚ(i)` for
`Ed = 1 + x²` as for any denominator: the residues of `v′` are never computed).

This file is the same decider with the reader `toMEnA` (the base may be `atan u`), and the same
proofs: `xlAFor_spec`, `xlADecide_ok : UOK xlADecide`, `tDecideXLA_tok`, `tDecideEALog1_spec`,
`tDecideRtEALog_spec`, `tDecideRtXAN_tok`. The declarations are those of the two files with the
reader replaced (a one-line change of `toMEn` and of `xparN` in `UnifiedExpSumLog.lean` would
make this file unnecessary; it was not made there to leave that file and its dependents
untouched).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### Coefficients: expressions in `x`, `i` and the base node -/

/-- The tree of a coefficient over the atoms `0 ↦ x`, `1 ↦ base`, `3 ↦ i`. -/
def toMEnA (base : UE) : UE → Option ME
  | .x => some (ME.atom 0)
  | .cst q => some (ME.cst q)
  | .add a b => (toMEnA base a).bind fun a' ↦ (toMEnA base b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b => (toMEnA base a).bind fun a' ↦ (toMEnA base b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toMEnA base a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEnA base a).bind fun a' ↦ some (ME.inv a')
  | .root n a => if UE.root n a = UT.kap then some (ME.atom 3) else none
  | .exp a => if UE.exp a = base then some (ME.atom 1) else none
  | .log a => if UE.log a = base then some (ME.atom 1) else none
  | .atan a => if UE.atan a = base then some (ME.atom 1) else none

lemma toMEnA_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (base : UE) (g : ℕ → E)
    (h0 : g 0 = x) (h1 : g 1 = ρ base) (h3 : g 3 = ρ UT.kap) :
    ∀ (e : UE) (t : ME), toMEnA base e = some t → t.ev g = UE.val x ρ e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    exact h0
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEnA_val x ρ base g h0 h1 h3 a a' h₁, toMEnA_val x ρ base g h0 h1 h3 b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEnA_val x ρ base g h0 h1 h3 a a' h₁, toMEnA_val x ρ base g h0 h1 h3 b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEnA_val x ρ base g h0 h1 h3 a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEnA_val x ρ base g h0 h1 h3 a a' h₁]
  | .root n a, t, h => by
    by_cases hr : UE.root n a = UT.kap
    · rw [toMEnA, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, hr, h3]
    · rw [toMEnA, if_neg hr] at h
      cases h
  | .exp a, t, h => by
    by_cases hr : UE.exp a = base
    · rw [toMEnA, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, hr, h1]
    · rw [toMEnA, if_neg hr] at h
      cases h
  | .log a, t, h => by
    by_cases hr : UE.log a = base
    · rw [toMEnA, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, hr, h1]
    · rw [toMEnA, if_neg hr] at h
      cases h
  | .atan a, t, h => by
    by_cases hr : UE.atan a = base
    · rw [toMEnA, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, hr, h1]
    · rw [toMEnA, if_neg hr] at h
      cases h

lemma toMEnA_RXV {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (base : UE) (hκ : (ρ UT.kap)′ = 0) :
    ∀ (c : UE) (t : ME), toMEnA base c = some t →
      UE.val x ρ c ∈ Differential.XB.RXV x (ρ base)
  | .x, t, _ => Subfield.subset_closure (Set.mem_insert _ _)
  | .cst q, t, _ => by
    exact SubfieldClass.ratCast_mem (Differential.XB.RXV x (ρ base)) q
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, -⟩ := Option.bind_eq_some_iff.mp h
    exact add_mem (toMEnA_RXV x ρ base hκ a a' h₁) (toMEnA_RXV x ρ base hκ b b' h₂)
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, -⟩ := Option.bind_eq_some_iff.mp h
    exact mul_mem (toMEnA_RXV x ρ base hκ a a' h₁) (toMEnA_RXV x ρ base hκ b b' h₂)
  | .neg a, t, h => by
    obtain ⟨a', h₁, -⟩ := Option.bind_eq_some_iff.mp h
    exact neg_mem (toMEnA_RXV x ρ base hκ a a' h₁)
  | .inv a, t, h => by
    obtain ⟨a', h₁, -⟩ := Option.bind_eq_some_iff.mp h
    exact inv_mem (toMEnA_RXV x ρ base hκ a a' h₁)
  | .root n a, t, h => by
    by_cases hr : UE.root n a = UT.kap
    · change ρ (.root n a) ∈ Differential.XB.RXV x (ρ base)
      rw [hr]
      exact Subfield.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hκ))
    · rw [toMEnA, if_neg hr] at h
      cases h
  | .exp a, t, h => by
    by_cases hr : UE.exp a = base
    · change ρ (.exp a) ∈ Differential.XB.RXV x (ρ base)
      rw [hr]
      exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rw [toMEnA, if_neg hr] at h
      cases h
  | .log a, t, h => by
    by_cases hr : UE.log a = base
    · change ρ (.log a) ∈ Differential.XB.RXV x (ρ base)
      rw [hr]
      exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rw [toMEnA, if_neg hr] at h
      cases h
  | .atan a, t, h => by
    by_cases hr : UE.atan a = base
    · change ρ (.atan a) ∈ Differential.XB.RXV x (ρ base)
      rw [hr]
      exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rw [toMEnA, if_neg hr] at h
      cases h

/-! ### The Laurent polynomial in the exponential nodes other than the base -/

/-- **The Laurent polynomial** in the generators `ns`. -/
def xparNA (base : UE) (ns : List UE) : UE → Option (List XT)
  | .x => some [(List.replicate ns.length 0, .x)]
  | .cst q => some [(List.replicate ns.length 0, .cst q)]
  | .add a b =>
    if (toMEnA base (.add a b)).isSome then some [(List.replicate ns.length 0, .add a b)]
    else (xparNA base ns a).bind fun la ↦ (xparNA base ns b).map fun lb ↦ la ++ lb
  | .mul a b =>
    if (toMEnA base (.mul a b)).isSome then some [(List.replicate ns.length 0, .mul a b)]
    else (xparNA base ns a).bind fun la ↦ (xparNA base ns b).map fun lb ↦
      la.flatMap fun s ↦ lb.map fun t ↦ (List.zipWith (· + ·) s.1 t.1, UE.mul s.2 t.2)
  | .neg a =>
    if (toMEnA base (.neg a)).isSome then some [(List.replicate ns.length 0, .neg a)]
    else (xparNA base ns a).map fun l ↦ l.map fun s ↦ (s.1, UE.neg s.2)
  | .inv a =>
    if (toMEnA base (.inv a)).isSome then some [(List.replicate ns.length 0, .inv a)]
    else
      match xparNA base ns a with
      | some [s] => some [(s.1.map Neg.neg, UE.inv s.2)]
      | _ => none
  | .root n a =>
    if UE.root n a = UT.kap then some [(List.replicate ns.length 0, .root n a)] else none
  | .exp a =>
    if UE.exp a = base then some [(List.replicate ns.length 0, .exp a)]
    else (uvec ns (.exp a)).map fun u ↦ [(u, .cst 1)]
  | .log a =>
    if UE.log a = base then some [(List.replicate ns.length 0, .log a)] else none
  | .atan a =>
    if UE.atan a = base then some [(List.replicate ns.length 0, .atan a)] else none

/-- The invariant of the terms. -/
def XOKNA (base : UE) (ns : List UE) (s : XT) : Prop :=
  s.1.length = ns.length ∧ ∃ t, toMEnA base s.2 = some t

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (base : UE)

lemma xcoefNA_spec (ns : List UE) (c : UE) (hc : (toMEnA base c).isSome = true) :
    (∀ s ∈ [((List.replicate ns.length 0, c) : XT)], XOKNA base ns s) ∧
      UE.val x ρ c = (([((List.replicate ns.length 0, c) : XT)]).map (tvx x ρ ns)).sum := by
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · rw [List.mem_singleton.mp hs]
    exact ⟨by simp, Option.isSome_iff_exists.mp hc⟩
  · have := monoV_zero (ns.map ρ)
    simp only [List.length_map] at this
    simp [tvx, this]

/-- **The value of the Laurent polynomial.** -/
theorem xparNA_spec (ns : List UE) (hns : ∀ N ∈ ns, ρ N ≠ 0) :
    ∀ (e : UE) (l : List XT), xparNA base ns e = some l →
      (∀ s ∈ l, XOKNA base ns s) ∧ UE.val x ρ e = (l.map (tvx x ρ ns)).sum
  | .x, l, h => by
    obtain rfl := Option.some.inj h
    exact xcoefNA_spec x ρ base ns .x rfl
  | .cst q, l, h => by
    obtain rfl := Option.some.inj h
    exact xcoefNA_spec x ρ base ns (.cst q) rfl
  | .add a b, l, h => by
    rw [xparNA] at h
    split_ifs at h with hc
    · obtain rfl := Option.some.inj h
      exact xcoefNA_spec x ρ base ns _ hc
    · obtain ⟨la, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨lb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ia1, ia2⟩ := xparNA_spec ns hns a la ha
      obtain ⟨ib1, ib2⟩ := xparNA_spec ns hns b lb hb
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact ia1 s hs
        · exact ib1 s hs
      · rw [UE.val, ia2, ib2, List.map_append, List.sum_append]
  | .mul a b, l, h => by
    rw [xparNA] at h
    split_ifs at h with hc
    · obtain rfl := Option.some.inj h
      exact xcoefNA_spec x ρ base ns _ hc
    · obtain ⟨la, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨lb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ia1, ia2⟩ := xparNA_spec ns hns a la ha
      obtain ⟨ib1, ib2⟩ := xparNA_spec ns hns b lb hb
      have hvs : ∀ v ∈ ns.map ρ, v ≠ 0 := fun v hv ↦ by
        obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hv
        exact hns N hN
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · obtain ⟨s₁, hs₁, hs⟩ := List.mem_flatMap.mp hs
        obtain ⟨s₂, hs₂, rfl⟩ := List.mem_map.mp hs
        obtain ⟨h1, t1, h2⟩ := ia1 s₁ hs₁
        obtain ⟨h3, t2, h4⟩ := ib1 s₂ hs₂
        exact ⟨by simp [h1, h3], ME.mul t1 t2, by simp [toMEnA, h2, h4]⟩
      · rw [UE.val, ia2, ib2]
        refine (sum_flatMap_mul' la lb (tvx x ρ ns) _ fun s₁ hs₁ s₂ hs₂ ↦ ?_).symm
        obtain ⟨h1, -⟩ := ia1 s₁ hs₁
        obtain ⟨h3, -⟩ := ib1 s₂ hs₂
        simp only [tvx, UE.val]
        rw [monoV_add _ _ _ (by simpa using h1) (by simpa using h3) hvs]
        ring
  | .neg a, l, h => by
    rw [xparNA] at h
    split_ifs at h with hc
    · obtain rfl := Option.some.inj h
      exact xcoefNA_spec x ρ base ns _ hc
    · obtain ⟨la, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ia1, ia2⟩ := xparNA_spec ns hns a la ha
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hs
        obtain ⟨h1, t1, h2⟩ := ia1 s₁ hs₁
        exact ⟨h1, ME.neg t1, by simp [toMEnA, h2]⟩
      · rw [UE.val, ia2, List.map_map]
        clear ia1 ia2 ha h
        induction la with
        | nil => simp
        | cons s la ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, neg_add, ih]
          congr 1
          simp only [tvx, UE.val]
          ring
  | .inv a, l, h => by
    rw [xparNA] at h
    split_ifs at h with hc
    · obtain rfl := Option.some.inj h
      exact xcoefNA_spec x ρ base ns _ hc
    · split at h
      · rename_i s ha
        obtain rfl := Option.some.inj h
        obtain ⟨ia1, ia2⟩ := xparNA_spec ns hns a [s] ha
        obtain ⟨h1, t1, h2⟩ := ia1 s (List.mem_singleton_self _)
        refine ⟨fun s' hs' ↦ ?_, ?_⟩
        · rw [List.mem_singleton.mp hs']
          exact ⟨by simpa using h1, ME.inv t1, by simp [toMEnA, h2]⟩
        · rw [UE.val, ia2]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tvx,
            monoV_neg, mul_inv, UE.val]
      · cases h
  | .root n a, l, h => by
    rw [xparNA] at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    exact xcoefNA_spec x ρ base ns _ (by simp [toMEnA, hr])
  | .exp a, l, h => by
    rw [xparNA] at h
    split_ifs at h with hb
    · obtain rfl := Option.some.inj h
      exact xcoefNA_spec x ρ base ns _ (by simp [toMEnA, hb])
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h1, h2⟩ := uvec_spec ρ ns _ u hu
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rw [List.mem_singleton.mp hs]
      exact ⟨h1, ME.cst 1, rfl⟩
    · simp [tvx, h2, UE.val]
  | .log a, l, h => by
    rw [xparNA] at h
    split_ifs at h with hb
    obtain rfl := Option.some.inj h
    exact xcoefNA_spec x ρ base ns _ (by simp [toMEnA, hb])
  | .atan a, l, h => by
    rw [xparNA] at h
    split_ifs at h with hb
    obtain rfl := Option.some.inj h
    exact xcoefNA_spec x ρ base ns _ (by simp [toMEnA, hb])

lemma insXNA_spec (ns : List UE) (s : XT) (hs : XOKNA base ns s) :
    ∀ l : List XT, (∀ t ∈ l, XOKNA base ns t) → (l.map Prod.fst).Nodup →
      (∀ t ∈ insX s l, XOKNA base ns t) ∧ ((insX s l).map Prod.fst).Nodup ∧
      ((insX s l).map (tvx x ρ ns)).sum = tvx x ρ ns s + (l.map (tvx x ρ ns)).sum ∧
      ∀ k ∈ (insX s l).map Prod.fst, k ∈ l.map Prod.fst ∨ k = s.1
  | [], _, _ => by
    refine ⟨by simpa [insX] using hs, by simp [insX], by simp [insX], by simp [insX]⟩
  | t :: l, hl, hnd => by
    have ht := hl t (List.mem_cons_self ..)
    by_cases hts : t.1 = s.1
    · simp only [insX, if_pos hts]
      refine ⟨fun r hr ↦ ?_, by simpa only [List.map_cons] using hnd, ?_,
        fun k hk ↦ Or.inl (by simpa only [List.map_cons] using hk)⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · obtain ⟨h1, t1, h2⟩ := ht
          obtain ⟨-, t2, h4⟩ := hs
          exact ⟨h1, ME.add t1 t2, by simp [toMEnA, h2, h4]⟩
        · exact hl r (List.mem_cons_of_mem _ hr)
      · simp only [List.map_cons, List.sum_cons, tvx, UE.val, hts]
        ring
    · simp only [insX, if_neg hts]
      obtain ⟨i1, i2, i3, i4⟩ := insXNA_spec ns s hs l (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr))
        (List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)).2
      have hnd' := List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)
      refine ⟨fun r hr ↦ ?_, ?_, ?_, fun k hk ↦ ?_⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ht
        · exact i1 r hr
      · rw [List.map_cons]
        refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, i2⟩
        rcases i4 _ hm with h | h
        · exact hnd'.1 h
        · exact hts h
      · simp only [List.map_cons, List.sum_cons, i3]
        ring
      · rw [List.map_cons] at hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inl (List.mem_cons_self ..)
        · rcases i4 k hk with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h

lemma grpXNA_spec (ns : List UE) : ∀ l : List XT, (∀ t ∈ l, XOKNA base ns t) →
    (∀ t ∈ grpX l, XOKNA base ns t) ∧ ((grpX l).map Prod.fst).Nodup ∧
      ((grpX l).map (tvx x ρ ns)).sum = (l.map (tvx x ρ ns)).sum
  | [], _ => by simp [grpX]
  | s :: l, hl => by
    obtain ⟨g1, g2, g3⟩ := grpXNA_spec ns l fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)
    obtain ⟨i1, i2, i3, -⟩ := insXNA_spec x ρ base ns s (hl s (List.mem_cons_self ..)) (grpX l) g1 g2
    refine ⟨i1, i2, ?_⟩
    simp only [grpX, i3, g3, List.map_cons, List.sum_cons]

end Val

/-! ### The decision -/

section Dec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The decision for one term `c · t^v` of non-zero character. -/
def termDecLA (En Ed : CPoly (NFC.NF f)) (base : UE) (ps : List (CPoly (NFC.NF f))) (s : XT) :
    Option Bool :=
  (toMEnA base s.2).bind fun t ↦ gDecL f En Ed ps s.1 (ME.mul t (ME.atom 2))

/-- The decision for a coefficient alone, in the field of `x`, the primitive and one of the
exponentials. -/
def zDecLA (En Ed : CPoly (NFC.NF f)) (base : UE) (ps : List (CPoly (NFC.NF f))) (c : UE) :
    Option Bool :=
  (toMEnA base c).bind fun t ↦ (units ps.length).findSome? fun u ↦ gDecL f En Ed ps u t

/-- The decision for one term: its coefficient alone when the monomial is a constant. -/
def decTLA (En Ed : CPoly (NFC.NF f)) (base : UE) (ps : List (CPoly (NFC.NF f))) (s : XT) :
    Option Bool :=
  if zeroCh f ps s then zDecLA f En Ed base ps s.2 else termDecLA f En Ed base ps s

end Dec

/-- **Sums of exponentials of polynomials over `ℚ(i)(x)(v)`, `v = log u` or `atan u` for any
rational `u ∈ ℚ(x)` whose rational integral has a non-zero logarithmic part.** -/
def xlAFor (atan : Bool) (u e : UE) : Option Bool :=
  let pN := primNodeU atan u
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = pN) ||
          decide (s ∈ expNodes e)) &&
        decide (UT.kap ∈ e.nodes) && decide (pN ∈ e.nodes) then
      (primED atan u).bind fun ED ↦
        let Iη := CPoly.integrateRational ED.1 ED.2
        if primChk atan u ED.1 ED.2 && !isZero ED.2 && CPoly.rationalCheck ED.1 ED.2 Iη &&
            !isZero Iη.r then
          (polys fIae (expNodes e)).bind fun ps ↦
            (xparNA pN (expNodes e) e).bind fun l ↦
              clsAns fIae ps ((grpX l).map fun s ↦
                (s, decTLA fIae (castNF fIae ED.1) (castNF fIae ED.2) pN ps s))
        else none
    else none
  else none

/-- **Sums of exponentials of polynomials over `ℚ(i)(x)(v)`** (`v` one `log u` or `atan u`). -/
def xlADecide (e : UE) : Option Bool :=
  match primNodes e with
  | [(isAt, u)] => xlAFor isAt u e
  | _ => none

/-- **Sines and cosines of several polynomial arguments, with exponentials of polynomials, over a
logarithm or arctangent `log u` / `atan u`, `u ∈ ℚ(x)`**: `runTrigN` with `xlADecide`. -/
def tDecideXLA (bs : List UE) (e : UTN) : Option Bool :=
  if xcount (e.read bs) ≤ 256 then runTrigN xlADecide bs e else none

/-- **Single-argument trigonometric expression with `exp(P(x))` and `log(R(x))` / `atan(R(x))`**:
`runTrigG xlADecide`. -/
def tDecideEALog1 (b : UE) (e : UT) : Option Bool :=
  if xcount (e.read b) ≤ 256 then runTrigG xlADecide b e else none

section SpecP

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the number field ℚ(i) as a field of constants, the primitive base, then the terms one by one
/-- **`xlAFor` is correct** (the shape of `uDecideS_spec`). -/
theorem xlAFor_spec (atan : Bool) (u e : UE) (ans : Bool) (h : xlAFor atan u e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xlAFor at h
  dsimp only at h
  set pN := primNodeU atan u
  split_ifs at h with hf hN
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  rw [Bool.and_eq_true, Bool.and_eq_true] at hN
  obtain ⟨⟨hnodes0, hκm⟩, hbm⟩ := hN
  have hκm : UT.kap ∈ e.nodes := of_decide_eq_true hκm
  have hbm : pN ∈ e.nodes := of_decide_eq_true hbm
  obtain ⟨ED, -, h⟩ := Option.bind_eq_some_iff.mp h
  set Iη := CPoly.integrateRational ED.1 ED.2
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨hpc, hEd⟩, hrc⟩, hr0⟩ := hchk
  obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ns, hnsdef⟩ : ∃ ns : List UE, ns = expNodes e := ⟨_, rfl⟩
  rw [← hnsdef] at hnodes0 hps hl
  have hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = pN ∨ s ∈ ns := fun s hs ↦ by
    have h1 := List.all_eq_true.mp hnodes0 s hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    tauto
  have hnsm : ∀ N ∈ ns, N ∈ e.nodes := fun N hN ↦ by
    rw [hnsdef, expNodes, List.mem_dedup] at hN
    exact (List.mem_filter.mp hN).1
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]
    push_cast at hκn
    linear_combination hκn
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  obtain ⟨v, hvdef⟩ : ∃ v : E, v = ρ pN := ⟨_, rfl⟩
  have hpd : v′ = P x ED.1 / P x ED.2 := by
    rw [hvdef]
    cases atan <;> exact prim_deriv _ u ED.1 ED.2 hpc hC x ρ hx e hR hbm
  have hvι : v′ = eval₂ ι x (toPoly (castNF fIae ED.1)) /
      eval₂ ι x (toPoly (castNF fIae ED.2)) := by
    rw [eval₂_castNF, eval₂_castNF]; exact hpd
  have hpm := polys_mem fIae x ρ ι hιg ns ps hps
  have hlin := polys_lin fIae x ρ ι hιg hιc hx ns ps hps
  have hnode : ∀ N ∈ ns, ρ N ≠ 0 ∧ ∃ Q : (NFC.NF fIae)[X],
      (ρ N)′ = eval₂ ι x (derivative Q) * ρ N := fun N hN ↦ by
    obtain ⟨a, p, rfl, hv⟩ := hpm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    exact ⟨h2, toPoly p, by rw [h1, hv, deriv_eval₂_const ι hιc x hx]⟩
  have hns0 : ∀ N ∈ ns, ρ N ≠ 0 := fun N hN ↦ (hnode N hN).1
  obtain ⟨gs, hgsdef⟩ : ∃ gs : List (E × E), gs = gsOf x ρ ns := ⟨_, rfl⟩
  have hgs1 : gs.map Prod.fst = ns.map ρ := by
    rw [hgsdef, gsOf, List.map_map]; rfl
  have hgsP : Differential.XP.GenP x gs := by
    intro g hg
    rw [hgsdef] at hg
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hg
    obtain ⟨a, p, rfl, hv⟩ := hpm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    refine ⟨h2, h1, ?_, UE.val x ρ a, ?_, rfl⟩
    · show (UE.val x ρ a)′ ∈ _
      rw [hv, deriv_eval₂_const ι hιc x hx]
      exact eval₂_mem_PX ι hιc x _
    · rw [hv]
      exact eval₂_mem_PX ι hιc x _
  have hgs2 : ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 := fun g hg ↦
    ⟨(hgsP g hg).1, (hgsP g hg).2.1⟩
  have gen : ∀ z : E, z ∈ Subfield.closure
      (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · exact Subfield.subset_closure (Or.inr hκ')
      · rw [← hvdef]
        exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
      · refine Subfield.subset_closure (Or.inl (Or.inr (Or.inr ?_)))
        rw [hgs1]
        exact List.mem_map_of_mem hs'
  have genT : ∀ t : E, ∀ z : E, z ∈ adjoin Kc (({x, v, t} : Set E) ∪ {u | u ∈ ns.map ρ}) := by
    intro t z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · obtain ⟨k, hk⟩ := hconst _ hκ'
        rw [← hk]
        exact IntermediateField.algebraMap_mem _ k
      · rw [← hvdef]
        exact subset_adjoin Kc _ (Or.inl (Or.inr (Or.inl rfl)))
      · exact subset_adjoin Kc _ (Or.inr (List.mem_map_of_mem hs'))
  have hts : ∀ u ∈ ns.map ρ, u ≠ 0 ∧ ∃ Q : (NFC.NF fIae)[X],
      u′ = eval₂ ι x (derivative Q) * u := fun u hu ↦ by
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu
    exact hnode N hN
  obtain ⟨x1, x2⟩ := xparNA_spec x ρ pN ns hns0 e l hl
  obtain ⟨g1, g2, g3⟩ := grpXNA_spec x ρ pN ns l x1
  obtain ⟨l', hl'def⟩ : ∃ l' : List XT, l' = grpX l := ⟨_, rfl⟩
  rw [← hl'def] at g1 g2 g3 h
  have hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum := by rw [x2, g3]
  have htv : ∀ s : XT, Differential.XP.termVal' gs (s.1, UE.val x ρ s.2) = tvx x ρ ns s :=
    fun s ↦ by rw [Differential.XP.termVal', tvx, hgsdef, mono_gsOf]
  have hchar : ∀ c : List ℤ, Differential.lin gs c =
      eval₂ ι x (toPoly (CPoly.deriv (qcomb ps c))) := fun c ↦ by
    rw [hgsdef, hlin c, toPoly_deriv]
  have hm0 : ∀ c : List ℤ, Differential.mono gs c ≠ 0 := fun c ↦ by
    rw [hgsdef, mono_gsOf]
    exact monoV_ne_zero _ _ fun u hu ↦ (hts u hu).1
  have hmd : ∀ c : List ℤ, (Differential.mono gs c)′ =
      eval₂ ι x (derivative (toPoly (qcomb ps c))) * Differential.mono gs c := fun c ↦ by
    rw [Differential.XP.mono_deriv' gs c hgs2, hgsdef, hlin]
  have hvc : ∀ (c : UE) (t : ME) (t₂ : E), toMEnA pN c = some t →
      t.ev (Tower.envEE ι x v t₂ (fun _ ↦ NFC.mk fIae [0, 1])) = UE.val x ρ c :=
    fun c t t₂ ht ↦ by
      rw [hvdef]
      exact toMEnA_val x ρ pN _ rfl rfl hιg c t ht
  have hGD : ∀ (c : List ℤ) (t : ME) (b' : Bool),
      gDecL fIae (castNF fIae ED.1) (castNF fIae ED.2) ps c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold gDecL at hb'
    split_ifs at hb' with hcert
    obtain rfl := Option.some.inj hb'
    exact Tower.decide3_expPrim_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (fun _ ↦ rfl) _ _ _ (qcomb ps c) (fun _ ↦ NFC.mk fIae [0, 1]) hcert
      hC hconst ι x v (Differential.mono gs c) hιc hx hvι (hmd c) (hm0 c) (ns.map ρ) hts
      (genT _) t
  have hZ : ∀ (c : UE) (bz : Bool),
      zDecLA fIae (castNF fIae ED.1) (castNF fIae ED.2) pN ps c = some bz →
      (HasElementaryIntegral (UE.val x ρ c) ↔ bz = true) := by
    intro c bz hbz
    unfold zDecLA at hbz
    obtain ⟨t, ht, hbz⟩ := Option.bind_eq_some_iff.mp hbz
    obtain ⟨w, -, hw⟩ := List.exists_of_findSome?_eq_some hbz
    have key := hGD w t bz hw
    rw [hvc c t _ ht] at key
    exact key
  have hT : ∀ s ∈ l', ∀ b' : Bool,
      decTLA fIae (castNF fIae ED.1) (castNF fIae ED.2) pN ps s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s _ b' hb'
    unfold decTLA at hb'
    split_ifs at hb' with hz
    · have hz' : derivative (toPoly (qcomb ps s.1)) = 0 := by
        rw [← toPoly_deriv]
        exact (CPoly.isZero_iff _).mp hz
      have hK' : (Differential.mono gs s.1)′ = 0 := by
        rw [hmd, hz', eval₂_zero, zero_mul]
      have hval : tvx x ρ ns s = Differential.mono gs s.1 * UE.val x ρ s.2 := by
        rw [tvx, hgsdef, mono_gsOf, mul_comm]
      rw [hval, ← hZ s.2 b' hb']
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1.const_mul _ hK'⟩
      have h3 := h1.const_mul (Differential.mono gs s.1)⁻¹ (by
        rw [Derivation.leibniz_inv, hK', smul_zero])
      rwa [← mul_assoc, inv_mul_cancel₀ (hm0 s.1), one_mul] at h3
    · unfold termDecLA at hb'
      obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
      have key := hGD s.1 (ME.mul t (ME.atom 2)) b' hb'
      have hv' : (ME.mul t (ME.atom 2)).ev (Tower.envEE ι x v (Differential.mono gs s.1)
          (fun _ ↦ NFC.mk fIae [0, 1])) = tvx x ρ ns s := by
        rw [ME.ev, hvc s.2 t _ ht, tvx, hgsdef, mono_gsOf]; rfl
      rw [hv'] at key
      exact key
  obtain ⟨dT, hdT⟩ : ∃ dT : XT → Option Bool,
      dT = decTLA fIae (castNF fIae ED.1) (castNF fIae ED.2) pN ps := ⟨_, rfl⟩
  rw [← hdT] at h hT
  have hds : ∀ s ∈ l', (s, dT s) ∈ l'.map fun s ↦ (s, dT s) :=
    fun s hs ↦ List.mem_map.mpr ⟨s, hs, rfl⟩
  unfold clsAns at h
  split_ifs at h with hall hbt hany
  · obtain rfl := Option.some.inj h
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rw [hvale]
    refine hei_list_sum _ l' fun s hs ↦ ?_
    have h1 := List.all_eq_true.mp hbt _ (hds s hs)
    rw [beq_iff_eq] at h1
    exact (hT s hs true h1).mpr rfl
  · obtain rfl := Option.some.inj h
    refine ⟨fun h0 ↦ (by cases h0), fun hE ↦ ?_⟩
    exfalso
    obtain ⟨sd, hsd, hs'⟩ := List.any_eq_true.mp hany
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsd
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs'
    obtain ⟨⟨hsd', hsz⟩, hsing⟩ := hs'
    have hsz' : Differential.lin gs s.1 ≠ 0 := by
      rw [hchar]
      intro h0
      have h1 := eval₂_x_inj ι hιc x hx _ h0
      rw [zeroCh, (CPoly.isZero_iff _).mpr h1] at hsz
      cases hsz
    have hmain := Differential.XB.hei_term_of_class (Differential.XB.RXV x v)
      (fun c hc ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc)))
      gs hgs2
      (fun G c1 c2 w hw hw0 hEG ↦
        Differential.XB.hasElementaryIntegral_term_of_sum_primBase x hx v ED.1 ED.2 Iη hEd hrc hr0
          hpd gs hgsP gen G c2 c1 w hw hw0 hEG)
      (l'.map fun s : XT ↦ (s.1, UE.val x ρ s.2))
      (fun q hq ↦ by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hq
        obtain ⟨-, t, ht⟩ := g1 s' hs'
        rw [hvdef]
        exact toMEnA_RXV x ρ pN hκ' s'.2 t ht)
      (by rw [List.map_map]; exact g2)
      (s.1, UE.val x ρ s.2) (List.mem_map.mpr ⟨s, hs, rfl⟩) hsz'
      (fun q hq hne hc ↦ by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hq
        rw [htv]
        have h1 := List.all_eq_true.mp hsing _ (hds s' hs')
        rw [Bool.or_eq_true, beq_iff_eq] at h1
        rcases h1 with h1 | h1
        · exfalso
          rw [otherCh, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
          rcases h1 with h1 | h1
          · have := List.inj_on_of_nodup_map g2 hs' hs h1
            rw [this] at hne
            exact hne rfl
          · simp only at hc
            rw [hchar, hchar] at hc
            have h2 : eval₂ ι x (toPoly (CPoly.sub (CPoly.deriv (qcomb ps s'.1))
                (CPoly.deriv (qcomb ps s.1)))) = 0 := by
              rw [toPoly_sub, eval₂_sub, hc, sub_self]
            have h3 := eval₂_x_inj ι hιc x hx _ h2
            rw [(CPoly.isZero_iff _).mpr h3] at h1
            cases h1
        · exact (hT s' hs' true h1).mpr rfl)
      (by
        rw [List.map_map]
        have h1 : (l'.map (Differential.XP.termVal' gs ∘ fun s : XT ↦ (s.1, UE.val x ρ s.2))) =
            l'.map (tvx x ρ ns) := List.map_congr_left fun s' _ ↦ htv s'
        rw [h1, ← hvale]
        exact hE)
    rw [htv] at hmain
    have := (hT s hs false hsd').mp hmain
    cases this

/-- **`xlADecide` is correct** (the shape of `uDecideS_spec`). -/
theorem xlADecide_spec (e : UE) (ans : Bool) (h : xlADecide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xlADecide at h
  split at h
  · exact xlAFor_spec _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

theorem xlADecide_ok : UOK xlADecide :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    xlADecide_spec e₀ ans h hC hconst x ρ hx hR hG

/-- **`tDecideXLA` is correct.** -/
theorem tDecideXLA_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideXLA bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXLA at h
  split_ifs at h
  exact runTrigN_spec xlADecide xlADecide_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

/-- **`tDecideEALog1` is correct** (the shape of `tDecide_spec`). -/
theorem tDecideEALog1_spec (b : UE) (e : UT) (ans : Bool)
    (h : tDecideEALog1 b e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideEALog1 at h
  split_ifs at h
  exact runTrigG_spec xlADecide xlADecide_ok b e ans h hC x ρ S C hx hR hS hCd hSC hG

end SpecP

theorem tDecideXLA_tok : TOK tDecideXLA :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideXLA_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

/-! ### `w = root(k, α x + β)` with `tDecideEALog1` and multi-argument `UTN` -/

/-- Single-argument trig + `{exp, log/atan}` after `w = root(k, α x + β)` (`r = x` or linear). -/
def tDecideTEAL (b : UE) (e : UT) : Option Bool :=
  (tDecideTE b e).orElse fun _ ↦ tDecideEALog1 b e

theorem tDecideTEAL_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (b : UE) (e : UT) (ans : Bool) (h : tDecideTEAL b e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideTEAL at h
  rcases orElse_some_T h with h | h
  · exact tDecideTE_spec b e ans h hC x ρ S C hx hR hS hCd hSC hG
  · exact tDecideEALog1_spec b e ans h hC x ρ S C hx hR hS hCd hSC hG

/-- **`tDecideRtLG` with `tDecide`, `tDecideEP` and `tDecideEALog1`** on `root(r, k)` (`r` linear,
including `r = x`). Decides `exp(√(x + 2)) cos(√(x + 2)) log x`, `exp(√x) sin(√x) log x`, etc. -/
def tDecideRtEALog (k : ℕ) (r : UE) (b : UE) (e : UT) : Option Bool :=
  (linOf r).bind fun (βα : ℚ × ℚ) ↦ tDecideRtLG tDecideTEAL r k βα.2 βα.1 b e

theorem tDecideRtEALog_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (k : ℕ) (r : UE) (b : UE) (e : UT) (ans : Bool) (h : tDecideRtEALog k r b e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideRtEALog at h
  obtain ⟨⟨β, α⟩, hlin, h⟩ := Option.bind_eq_some_iff.mp h
  exact tDecideRtLG_spec tDecideTEAL
    (fun b₀ e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' x' ρ' S' C' hx' hR' hS' hC'' hSC' hG' ↦
      tDecideTEAL_spec b₀ e₀ ans h hC' x' ρ' S' C' hx' hR' hS' hC'' hSC' hG')
    r k α β b e ans h hlin hC x ρ S C hx hR hS hCd hSC hG

/-- Multi-argument trig + `{exp, log/atan}` after `w = root(k, α x + β)`: tries `tDecideXLA`,
`tDecideXPP`, and `tDecideN`. -/
def tDecideRtXAN (k : ℕ) (r : UE) : List UE → UTN → Option Bool :=
  tDecideRtLGN (fun bs e ↦ ((tDecideXLA bs e).orElse fun _ ↦ tDecideXPP bs e).orElse fun _ ↦
    tDecideN bs e) k r

theorem tDecideRtXAN_tok (k : ℕ) (r : UE) : TOK (tDecideRtXAN k r) := by
  refine tDecideRtLGN_tok
    (fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦ ?_) k r
  rcases orElse_some_T h with h | h
  · rcases orElse_some_T h with h | h
    · exact tDecideXLA_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG
    · exact tDecideXPP_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG
  · exact tDecideN_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

theorem tDecideRtXAN_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (k : ℕ) (r : UE) (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideRtXAN k r bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  tDecideRtXAN_tok k r bs e ans h Kc E hC x ρ S C hx hR hS hCd hSC hG

end Uni
