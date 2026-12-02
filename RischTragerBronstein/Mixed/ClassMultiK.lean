import RischTragerBronstein.Mixed.UnifiedClassMulti

/-!
# A class of several terms of one character: the answer from a linear relation between the
constants

`multiRule` (`UnifiedClassMulti.lean`) merges a class on a pivot `s`,
`(a_s + ∑_u K_u a_u) m_s` with the constants `K_u = m_u/m_s`, and answers *not elementary* when
no constants make the merged term elementary. Here the test of the base gives instead a linear
relation `c₀ + ∑ c_u K_u = 0` (`c ∈ ℚ(i)`) that every choice of constants making the merged term
elementary satisfies. For the realized constants the class is then not elementary unless
`W = c₀ + ∑ c_u m_u/m_s` vanishes: the answer is *not elementary* under the hypothesis `W ≠ 0`
(`some (some W)`), and without hypothesis when the relation is `c₀ = 0` with `c₀ ≠ 0` (no
constants at all, `some none`). When the exponents of the monomials of `W` differ pairwise by
nonzero constants of `ℚ(i)` (the gate `lw` of the base), `W` is a combination of exponentials of
distinct algebraic numbers with coefficients in `ℚ(i)`, not zero by the Lindemann–Weierstrass
theorem; the theorems take `W ≠ 0` as a hypothesis.

* `Uni.multiRuleK` (**`multiRuleK_spec`**, for any base);
* over `R(x)`: `Uni.relQ` (**`rel_of_relQ`**): `c₀ + ∑ c_j K_j = 0` for every solution of
  `y′ + χ y = ∑_j K_j A_j/D` (`K₀ = 1`), checked by the parametric Risch equation with several
  parameters on the hyperplane `c₀ K₀ + ∑ c_j K_j = 1` (no solution there; the solutions form a
  vector space, so they lie in the hyperplane `… = 0`);
* `Uni.resRows`, `Uni.rrefAux`, `Uni.relCands`: the candidates for the relations, from the
  residuals of the elimination loop (a proposal only: `relQ` checks it).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### The rule -/

/-- The constant `W = c₀ + ∑ c_u m_u/m_s` (the terms with `c_u = 0` left out). -/
def relW (ns : List UE) (s : XT) (c₀ : ℚ × ℚ) (Rc : List (XT × (ℚ × ℚ))) : UE :=
  sumU ((if c₀ = (0, 0) then [] else [cstU c₀.1 c₀.2]) ++
    Rc.map fun uc ↦ .mul (cstU uc.2.1 uc.2.2) (.mul (monoU ns uc.1.1) (.inv (monoU ns s.1))))

/-- The answer for a relation `(c₀, c)` of the pivot `s` with the class-mates `R`: none when the
relation is trivial or `W` fails the gate `lw`; `some none` when it is `c₀ = 0`, `c₀ ∈ ℚ^×`,
or `c K_u = 0`, `c ∈ ℚ^×` (`K_u = m_u/m_s` is not zero); `some (some W)` otherwise. -/
def relOut (lw : XT → XT → Bool) (ns : List UE) (s : XT) (R : List XT)
    (c : (ℚ × ℚ) × List (ℚ × ℚ)) : Option (Option UE) :=
  if c.2.length = R.length then
    if ((R.zip c.2).filter fun uc ↦ !decide (uc.2 = (0, 0))).isEmpty then
      if c.1.2 = 0 ∧ c.1.1 ≠ 0 then some none else none
    else if c.1 = (0, 0) ∧ ((R.zip c.2).filter fun uc ↦ !decide (uc.2 = (0, 0))).length = 1 ∧
        ((R.zip c.2).filter fun uc ↦ !decide (uc.2 = (0, 0))).all (fun uc ↦ decide (uc.2.2 = 0))
        then some none
    else if ((R.zip c.2).filter fun uc ↦ !decide (uc.2 = (0, 0))).all (fun uc ↦ lw uc.1 s) &&
        ((R.zip c.2).filter fun uc ↦ !decide (uc.2 = (0, 0))).all (fun uc ↦
          ((R.zip c.2).filter fun uc ↦ !decide (uc.2 = (0, 0))).all fun uc' ↦
            decide (uc.1.1 = uc'.1.1) || lw uc.1 uc'.1) then
      some (some (relW ns s c.1 ((R.zip c.2).filter fun uc ↦ !decide (uc.2 = (0, 0)))))
    else none
  else none

/-- The gate of a pivot: non-zero character, not decided elementary, every term of its
character or of another, at least `k` other class-mates not decided elementary. -/
def multiPiv (k : ℕ) (nz : List ℤ → Bool) (same diff : List ℤ → List ℤ → Bool)
    (ds : List (XT × Option Bool)) (sd : XT × Option Bool) : Bool :=
  nz sd.1.1 && sd.2 != some true && (ds.all fun ud ↦ same ud.1.1 sd.1.1 || diff ud.1.1 sd.1.1) &&
    decide (k ≤ (multiR same sd.1 ds).length)

/-- The answers of the pivots. -/
def multiOuts (k : ℕ) (nz : List ℤ → Bool) (same diff : List ℤ → List ℤ → Bool)
    (lw : XT → XT → Bool) (relM : XT → List XT → Option ((ℚ × ℚ) × List (ℚ × ℚ)))
    (ns : List UE) (ds : List (XT × Option Bool)) : List (Option UE) :=
  ds.filterMap fun sd ↦
    if multiPiv k nz same diff ds sd then
      (relM sd.1 (multiR same sd.1 ds)).bind (relOut lw ns sd.1 (multiR same sd.1 ds))
    else none

/-- **The rule**: an answer without hypothesis when a pivot has one, otherwise the first
answer under a hypothesis. -/
def multiRuleK (k : ℕ) (nz : List ℤ → Bool) (same diff : List ℤ → List ℤ → Bool)
    (lw : XT → XT → Bool) (relM : XT → List XT → Option ((ℚ × ℚ) × List (ℚ × ℚ)))
    (ns : List UE) (ds : List (XT × Option Bool)) : Option (Option UE) :=
  if (multiOuts k nz same diff lw relM ns ds).any (·.isNone) then some none
  else (multiOuts k nz same diff lw relM ns ds).head?

section Spec

variable {E : Type} [Field E] [Differential E] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the class merged on the pivot, the elementary members removed (the proof of `multiRule_spec`)
/-- **The merged class of a pivot is elementary when the sum is**, with the constants
`K_u = m_u/m_s`. -/
theorem merged_hei (x : E) (ρ : UE → E) (ns : List UE)
    (hgs2 : ∀ g ∈ gsOf x ρ ns, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1)
    (l' : List XT) (g2 : (l'.map Prod.fst).Nodup)
    (S : Subfield E) (hS : ∀ c : E, c′ = 0 → c ∈ S) (hcoef : ∀ s ∈ l', UE.val x ρ s.2 ∈ S)
    (split : ∀ G : List (List ℤ × E),
      (G.map fun p ↦ Differential.lin (gsOf x ρ ns) p.1).Nodup → (∀ g ∈ G, g.2 ∈ S) →
      ∀ w ∈ G, Differential.lin (gsOf x ρ ns) w.1 ≠ 0 →
      HasElementaryIntegral ((G.map (Differential.XP.termVal' (gsOf x ρ ns))).sum) →
        HasElementaryIntegral (Differential.XP.termVal' (gsOf x ρ ns) w))
    (same diff : List ℤ → List ℤ → Bool)
    (hsame : ∀ s ∈ l', ∀ t ∈ l', same t.1 s.1 = true →
      Differential.lin (gsOf x ρ ns) t.1 = Differential.lin (gsOf x ρ ns) s.1)
    (hdiff : ∀ s ∈ l', ∀ t ∈ l', diff t.1 s.1 = true →
      Differential.lin (gsOf x ρ ns) t.1 ≠ Differential.lin (gsOf x ρ ns) s.1)
    (dT : XT → Option Bool)
    (hT : ∀ (s : XT) (b' : Bool), dT s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true))
    (e : UE) (hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum)
    (s : XT) (hs : s ∈ l') (hs0 : Differential.lin (gsOf x ρ ns) s.1 ≠ 0)
    (hds : (dT s != some true) = true)
    (hsd' : ((l'.map fun s ↦ (s, dT s)).all fun ud ↦ same ud.1.1 s.1 || diff ud.1.1 s.1) = true)
    (hE : HasElementaryIntegral (UE.val x ρ e)) :
    (∀ u ∈ multiR same s (l'.map fun s ↦ (s, dT s)), u ∈ l') ∧
    (∀ u ∈ multiR same s (l'.map fun s ↦ (s, dT s)),
      (monoV (ns.map ρ) u.1 / monoV (ns.map ρ) s.1)′ = 0) ∧
    HasElementaryIntegral ((UE.val x ρ s.2 + ((multiR same s (l'.map fun s ↦ (s, dT s))).map
      fun u ↦ monoV (ns.map ρ) u.1 / monoV (ns.map ρ) s.1 * UE.val x ρ u.2).sum) *
        monoV (ns.map ρ) s.1) := by
  classical
  obtain ⟨gs, hgsdef⟩ : ∃ gs : List (E × E), gs = gsOf x ρ ns := ⟨_, rfl⟩
  rw [← hgsdef] at hgs2 split hsame hdiff hs0
  have hmg : ∀ v : List ℤ, Differential.mono gs v = monoV (ns.map ρ) v := fun v ↦ by
    rw [hgsdef, mono_gsOf]
  have hm0 : ∀ v : List ℤ, Differential.mono gs v ≠ 0 := fun v ↦
    Differential.XP.mono_ne_zero' gs v fun g hg ↦ (hgs2 g hg).1
  have hsd2 : ∀ u ∈ l', same u.1 s.1 = true ∨ diff u.1 s.1 = true := fun u hu ↦ by
    have h1 := List.all_eq_true.mp hsd' (u, dT u) (List.mem_map.mpr ⟨u, hu, rfl⟩)
    simpa only [Bool.or_eq_true] using h1
  have hlinsame : ∀ u ∈ l', (Differential.lin gs u.1 = Differential.lin gs s.1 ↔
      same u.1 s.1 = true) := fun u hu ↦ by
    rcases hsd2 u hu with h1 | h1
    · exact ⟨fun _ ↦ h1, fun _ ↦ hsame s hs u hu h1⟩
    · exact ⟨fun h2 ↦ absurd h2 (hdiff s hs u hu h1),
        fun h2 ↦ absurd (hsame s hs u hu h2) (hdiff s hs u hu h1)⟩
  have hinj : ∀ u ∈ l', ∀ u' ∈ l', u.1 = u'.1 → u = u' := fun u hu u' hu' h1 ↦
    List.inj_on_of_nodup_map g2 hu hu' h1
  -- the terms
  obtain ⟨T, hTdef⟩ : ∃ T : List (List ℤ × E),
      T = l'.map fun s : XT ↦ (s.1, UE.val x ρ s.2) := ⟨_, rfl⟩
  have hTS : ∀ q ∈ T, q.2 ∈ S := fun q hq ↦ by
    rw [hTdef] at hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
    exact hcoef s hs
  have hTnd : (T.map Prod.fst).Nodup := by
    rw [hTdef, List.map_map]
    exact g2
  have hsumT : (T.map (Differential.XP.termVal' gs)).sum = UE.val x ρ e := by
    rw [hTdef, List.map_map, hvale]
    congr 1
    refine List.map_congr_left fun s _ ↦ ?_
    simp only [Function.comp, Differential.XP.termVal', tvx, hmg]
  obtain ⟨p, hpdef⟩ : ∃ p : List ℤ × E → Bool,
      p = fun q ↦ decide (Differential.lin gs q.1 ≠ Differential.lin gs s.1) := ⟨_, rfl⟩
  have hp : ∀ q, p q = true ↔ Differential.lin gs q.1 ≠ Differential.lin gs s.1 := fun q ↦ by
    rw [hpdef]
    simp
  obtain ⟨q, hqdef⟩ : ∃ q : List ℤ × E → Bool, q = fun t ↦
      match l'.find? (fun u ↦ decide (u.1 = t.1)) with
      | some u => dT u != some true
      | none => false := ⟨_, rfl⟩
  have hqv : ∀ u ∈ l', q (u.1, UE.val x ρ u.2) = (dT u != some true) := fun u hu ↦ by
    rw [hqdef]
    simp only
    cases hf : l'.find? (fun u' ↦ decide (u'.1 = u.1)) with
    | none =>
      have h1 := List.find?_eq_none.mp hf u hu
      simp at h1
    | some u' =>
      have h1 := List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      rw [hinj u' h2 u hu (of_decide_eq_true h1)]
  have key := Differential.XB.hei_class_red S hS gs hgs2 split T hTS hTnd (s.1, UE.val x ρ s.2)
    (by rw [hTdef]; exact List.mem_map.mpr ⟨s, hs, rfl⟩) hs0 p hp q
    (fun t ht hlin hqt ↦ by
      rw [hTdef] at ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      rw [hqv u hu] at hqt
      have h1 : dT u = some true := by
        simpa using hqt
      have h2 := (hT u true h1).mpr rfl
      simpa [Differential.XP.termVal', tvx, hmg] using h2)
    (by rw [hsumT]; exact hE)
  -- the merged coefficient
  obtain ⟨c, hcdef⟩ : ∃ c : XT → Bool, c = fun u ↦ same u.1 s.1 && dT u != some true :=
    ⟨_, rfl⟩
  have hcs : c s = true := by
    rw [hcdef]
    simp only [Bool.and_eq_true]
    refine ⟨(hlinsame s hs).mp rfl, hds⟩
  have hR : multiR same s (l'.map fun s ↦ (s, dT s)) =
      l'.filter fun u ↦ !decide (u.1 = s.1) && c u := by
    rw [multiR, List.filter_map, List.map_map]
    have : (Prod.fst ∘ fun s : XT ↦ (s, dT s)) = id := rfl
    rw [this, List.map_id]
    refine List.filter_congr fun u _ ↦ ?_
    rw [hcdef]
    simp [Bool.and_assoc]
  have hval : ((T.filter fun a ↦ !p a && q a).map fun u ↦
      u.2 * (Differential.mono gs u.1 / Differential.mono gs s.1)).sum =
      UE.val x ρ s.2 + ((multiR same s (l'.map fun s ↦ (s, dT s))).map fun u ↦
        monoV (ns.map ρ) u.1 / monoV (ns.map ρ) s.1 * UE.val x ρ u.2).sum := by
    rw [hTdef, sum_filter_map']
    have hf : (l'.filter fun a ↦ !p (a.1, UE.val x ρ a.2) && q (a.1, UE.val x ρ a.2)) =
        l'.filter c := List.filter_congr fun u hu ↦ by
      rw [hqv u hu, hcdef]
      have h1 : (!p (u.1, UE.val x ρ u.2)) = same u.1 s.1 := by
        by_cases h2 : same u.1 s.1 = true
        · have h3 := (hlinsame u hu).mpr h2
          have h4 : p (u.1, UE.val x ρ u.2) = false := by
            cases h5 : p (u.1, UE.val x ρ u.2)
            · rfl
            · exact absurd h3 ((hp _).mp h5)
          simp [h2, h4]
        · have h3 : Differential.lin gs u.1 ≠ Differential.lin gs s.1 :=
            fun h4 ↦ h2 ((hlinsame u hu).mp h4)
          have h4 : p (u.1, UE.val x ρ u.2) = true := (hp _).mpr h3
          simp [Bool.eq_false_iff.mpr h2, h4]
      rw [h1]
    rw [hf, sum_filter_pivot s c _ l' g2 hs hcs, hR, div_self (hm0 s.1), mul_one]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun u _ ↦ ?_)
    rw [hmg, hmg]
    ring
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · rw [hR] at hu
    exact (List.mem_filter.mp hu).1
  · rw [hR] at hu
    obtain ⟨hul, hu2⟩ := List.mem_filter.mp hu
    rw [hcdef] at hu2
    simp only [Bool.and_eq_true] at hu2
    have hlin := (hlinsame u hul).mpr hu2.2.1
    rw [← hmg, ← hmg, Derivation.leibniz_div, Differential.XP.mono_deriv' gs _ hgs2,
      Differential.XP.mono_deriv' gs _ hgs2, hlin]
    simp only [smul_eq_mul]
    ring
  · rw [← hval, ← hmg]
    exact key

/-- The value of `W`. -/
lemma relW_val (x : E) (ρ : UE → E) (ns : List UE) (hnsv : ∀ N ∈ ns, UE.val x ρ N = ρ N)
    (s : XT) (c₀ : ℚ × ℚ) (R : List XT) (cs : List (ℚ × ℚ)) :
    UE.val x ρ (relW ns s c₀ ((R.zip cs).filter fun uc ↦ !decide (uc.2 = (0, 0)))) =
      UE.val x ρ (cstU c₀.1 c₀.2) + ((R.zip cs).map fun uc ↦
        UE.val x ρ (cstU uc.2.1 uc.2.2) * (monoV (ns.map ρ) uc.1.1 / monoV (ns.map ρ) s.1)).sum := by
  have h0 : ∀ q : ℚ × ℚ, q = (0, 0) → UE.val x ρ (cstU q.1 q.2) = 0 := fun q hq ↦ by
    subst hq
    simp [cstU, UE.val]
  rw [relW, sumU_val, List.map_append, List.sum_append]
  congr 1
  · split_ifs with hc
    · rw [h0 c₀ hc]
      simp
    · simp
  · rw [List.map_map, ← sum_filter_of_zero (fun uc : XT × (ℚ × ℚ) ↦ !decide (uc.2 = (0, 0))) _
      (R.zip cs) (fun uc _ hq ↦ by
        have : uc.2 = (0, 0) := by simpa using hq
        rw [h0 _ this, zero_mul])]
    congr 1
    refine List.map_congr_left fun uc _ ↦ ?_
    simp only [Function.comp, UE.val, monoU_val x ρ ns _ hnsv, div_eq_mul_inv]

set_option maxHeartbeats 1600000 in
/-- **`multiRuleK` is correct**, for any base: the context of `FindOK`, and a test `relM` whose
relations hold for every choice of constants that makes the merged class elementary. -/
theorem multiRuleK_spec (x : E) (ρ : UE → E) (ns : List UE)
    (hnsv : ∀ N ∈ ns, UE.val x ρ N = ρ N)
    (hgs2 : ∀ g ∈ gsOf x ρ ns, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1)
    (l' : List XT) (g2 : (l'.map Prod.fst).Nodup)
    (S : Subfield E) (hS : ∀ c : E, c′ = 0 → c ∈ S) (hcoef : ∀ s ∈ l', UE.val x ρ s.2 ∈ S)
    (split : ∀ G : List (List ℤ × E),
      (G.map fun p ↦ Differential.lin (gsOf x ρ ns) p.1).Nodup → (∀ g ∈ G, g.2 ∈ S) →
      ∀ w ∈ G, Differential.lin (gsOf x ρ ns) w.1 ≠ 0 →
      HasElementaryIntegral ((G.map (Differential.XP.termVal' (gsOf x ρ ns))).sum) →
        HasElementaryIntegral (Differential.XP.termVal' (gsOf x ρ ns) w))
    (k : ℕ) (nz : List ℤ → Bool) (same diff : List ℤ → List ℤ → Bool)
    (hnz : ∀ s ∈ l', nz s.1 = true → Differential.lin (gsOf x ρ ns) s.1 ≠ 0)
    (hsame : ∀ s ∈ l', ∀ t ∈ l', same t.1 s.1 = true →
      Differential.lin (gsOf x ρ ns) t.1 = Differential.lin (gsOf x ρ ns) s.1)
    (hdiff : ∀ s ∈ l', ∀ t ∈ l', diff t.1 s.1 = true →
      Differential.lin (gsOf x ρ ns) t.1 ≠ Differential.lin (gsOf x ρ ns) s.1)
    (dT : XT → Option Bool)
    (hT : ∀ (s : XT) (b' : Bool), dT s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true))
    (lw : XT → XT → Bool) (relM : XT → List XT → Option ((ℚ × ℚ) × List (ℚ × ℚ)))
    (hrel : ∀ s ∈ l', ∀ R : List XT, (∀ u ∈ R, u ∈ l') → ∀ c, relM s R = some c →
      c.2.length = R.length → Differential.lin (gsOf x ρ ns) s.1 ≠ 0 →
      ∀ K : XT → E, (∀ u ∈ R, (K u)′ = 0) →
      HasElementaryIntegral ((UE.val x ρ s.2 + (R.map fun u ↦ K u * UE.val x ρ u.2).sum) *
        monoV (ns.map ρ) s.1) →
      UE.val x ρ (cstU c.1.1 c.1.2) +
        ((R.zip c.2).map fun uc ↦ UE.val x ρ (cstU uc.2.1 uc.2.2) * K uc.1).sum = 0)
    (e : UE) (hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum) (r : Option UE)
    (h : multiRuleK k nz same diff lw relM ns (l'.map fun s ↦ (s, dT s)) = some r)
    (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  intro hE
  -- a pivot with its answer
  obtain ⟨s, hs, hpiv, c, hc, r', hr', hrr⟩ : ∃ s ∈ l',
      multiPiv k nz same diff (l'.map fun s ↦ (s, dT s)) (s, dT s) = true ∧
      ∃ c, relM s (multiR same s (l'.map fun s ↦ (s, dT s))) = some c ∧
      ∃ r', relOut lw ns s (multiR same s (l'.map fun s ↦ (s, dT s))) c = some r' ∧
        (r' = none ∨ r' = r) := by
    have hmem : ∀ r' ∈ multiOuts k nz same diff lw relM ns (l'.map fun s ↦ (s, dT s)),
        ∃ s ∈ l', multiPiv k nz same diff (l'.map fun s ↦ (s, dT s)) (s, dT s) = true ∧
          ∃ c, relM s (multiR same s (l'.map fun s ↦ (s, dT s))) = some c ∧
          relOut lw ns s (multiR same s (l'.map fun s ↦ (s, dT s))) c = some r' := by
      intro r' hr'
      obtain ⟨sd, hsd, hf⟩ := List.mem_filterMap.mp hr'
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsd
      split_ifs at hf with hp
      obtain ⟨c, hc, hf⟩ := Option.bind_eq_some_iff.mp hf
      exact ⟨s, hs, hp, c, hc, hf⟩
    unfold multiRuleK at h
    split_ifs at h with hany
    · obtain ⟨r', hr', hn⟩ := List.any_eq_true.mp hany
      obtain ⟨s, hs, hp, c, hc, hf⟩ := hmem r' hr'
      exact ⟨s, hs, hp, c, hc, r', hf, Or.inl (Option.isNone_iff_eq_none.mp hn)⟩
    · obtain ⟨s, hs, hp, c, hc, hf⟩ := hmem r (List.mem_of_head? h)
      exact ⟨s, hs, hp, c, hc, r, hf, Or.inr rfl⟩
  simp only [multiPiv, Bool.and_eq_true, decide_eq_true_eq] at hpiv
  obtain ⟨⟨⟨hnzs, hds⟩, hsd'⟩, -⟩ := hpiv
  have hs0 := hnz s hs hnzs
  obtain ⟨hRl, hK, hM⟩ := merged_hei x ρ ns hgs2 l' g2 S hS hcoef split same diff hsame hdiff dT hT
    e hvale s hs hs0 hds hsd' hE
  obtain ⟨R, hRdef⟩ : ∃ R, R = multiR same s (l'.map fun s ↦ (s, dT s)) := ⟨_, rfl⟩
  rw [← hRdef] at hRl hK hM hc hr'
  unfold relOut at hr'
  split_ifs at hr' with hlen hemp hc0 hc1 hlw
  · -- no constants: `c₀ = 0`
    obtain rfl := Option.some.inj hr'
    have hrel0 := hrel s hs R hRl c hc hlen hs0 _ hK hM
    have hz : ((R.zip c.2).map fun uc ↦ UE.val x ρ (cstU uc.2.1 uc.2.2) *
        (monoV (ns.map ρ) uc.1.1 / monoV (ns.map ρ) s.1)).sum = 0 := by
      rw [← sum_filter_of_zero (fun uc : XT × (ℚ × ℚ) ↦ !decide (uc.2 = (0, 0))) _ (R.zip c.2)
        (fun uc _ hq ↦ by
          have : uc.2 = (0, 0) := by simpa using hq
          simp [this, cstU, UE.val])]
      rw [List.isEmpty_iff.mp hemp]
      simp
    rw [hz, add_zero] at hrel0
    obtain ⟨h2, h1⟩ := hc0
    simp only [cstU, UE.val, h2] at hrel0
    simp at hrel0
    exact h1 hrel0
  · -- one constant alone: `c K_u = 0`, `K_u = m_u/m_s ≠ 0`
    obtain rfl := Option.some.inj hr'
    obtain ⟨hc0', hone, hreal⟩ := hc1
    have hrel0 := hrel s hs R hRl c hc hlen hs0 _ hK hM
    obtain ⟨uc, huc⟩ := List.length_eq_one_iff.mp hone
    have hz : ((R.zip c.2).map fun uc ↦ UE.val x ρ (cstU uc.2.1 uc.2.2) *
        (monoV (ns.map ρ) uc.1.1 / monoV (ns.map ρ) s.1)).sum =
        UE.val x ρ (cstU uc.2.1 uc.2.2) * (monoV (ns.map ρ) uc.1.1 / monoV (ns.map ρ) s.1) := by
      rw [← sum_filter_of_zero (fun uc : XT × (ℚ × ℚ) ↦ !decide (uc.2 = (0, 0))) _ (R.zip c.2)
        (fun uc _ hq ↦ by
          have : uc.2 = (0, 0) := by simpa using hq
          simp [this, cstU, UE.val]), huc]
      simp
    have hucm : uc ∈ (R.zip c.2).filter fun uc ↦ !decide (uc.2 = (0, 0)) := by
      rw [huc]
      exact List.mem_singleton_self _
    have hne : uc.2 ≠ (0, 0) := by simpa using (List.mem_filter.mp hucm).2
    have hr2 : uc.2.2 = 0 := by
      have := List.all_eq_true.mp hreal uc hucm
      simpa using this
    have hr1 : uc.2.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 hr2)
    rw [hz, hc0'] at hrel0
    have hm0 : ∀ v : List ℤ, monoV (ns.map ρ) v ≠ 0 := fun v ↦ by
      rw [← mono_gsOf]
      exact Differential.XP.mono_ne_zero' _ v fun g hg ↦ (hgs2 g hg).1
    simp only [cstU, UE.val, hr2, Rat.cast_zero, zero_mul, add_zero, zero_add] at hrel0
    rcases mul_eq_zero.mp hrel0 with h1 | h1
    · exact hr1 (by exact_mod_cast h1)
    · exact div_ne_zero (hm0 _) (hm0 _) h1
  · -- under the hypothesis `W ≠ 0`
    obtain rfl := Option.some.inj hr'
    rcases hrr with h1 | h1
    · cases h1
    subst h1
    refine hw _ rfl ?_
    rw [relW_val x ρ ns hnsv]
    exact hrel s hs R hRl c hc hlen hs0 _ hK hM

end Spec

/-! ### Relations over `R(x)` -/

section Rel

variable {R : Type} [Field R] [DecidableEq R] [CharZero R]

/-- The first entry with a nonzero coefficient. -/
def relSplit : List (R × CPoly R) →
    Option (List (R × CPoly R) × (R × CPoly R) × List (R × CPoly R))
  | [] => none
  | p :: L => if p.1 = 0 then (relSplit L).map fun t ↦ (p :: t.1, t.2.1, t.2.2)
    else some ([], p, L)

lemma relSplit_spec : ∀ (L : List (R × CPoly R)) (pre : List (R × CPoly R)) (p : R × CPoly R)
    (suf : List (R × CPoly R)), relSplit L = some (pre, p, suf) →
      L = pre ++ p :: suf ∧ p.1 ≠ 0
  | [], _, _, _, h => by cases h
  | q :: L, pre, p, suf, h => by
    unfold relSplit at h
    split_ifs at h with hq
    · obtain ⟨⟨a, b, c⟩, ht, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨h1, h2⟩ := relSplit_spec L a b c ht
      exact ⟨by rw [h1]; rfl, h2⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, hq⟩

/-- **`∑ c_j K_j = 0` for every solution of `y′ + (Gn) y = ∑ K_j A_j/D`**: on the hyperplane
`∑ c_j K_j = 1` (solved for the first `K_j` with `c_j ≠ 0`) the parametric equation with
several parameters has no solution. -/
def relQ (Gn D : CPoly R) (L : List (R × CPoly R)) : Bool :=
  match relSplit L with
  | some (pre, p, suf) => !CPoly.prdeRationalM Gn [1] (CPoly.smul p.1⁻¹ p.2)
      ((pre ++ suf).map fun q ↦ CPoly.sub q.2 (CPoly.smul (q.1 / p.1) p.2)) D
  | none => false

variable {E : Type} [Field E] [Differential E] [CharZero E]

lemma sumKA_zip (ι : R →+* E) (x : E) (D : CPoly R) : ∀ (ks : List E) (As : List (CPoly R)),
    Differential.XB.sumKA ι x D ks As =
      ((ks.zip As).map fun p ↦ p.1 * (eval₂ ι x (toPoly p.2) / eval₂ ι x (toPoly D))).sum
  | k :: ks, A :: As => by
    rw [Differential.XB.sumKA, sumKA_zip ι x D ks As, List.zip_cons_cons, List.map_cons,
      List.sum_cons]
  | [], _ => by simp [Differential.XB.sumKA]
  | _ :: _, [] => by simp [Differential.XB.sumKA]

lemma sum_rel_trans (ι : R →+* E) (x : E) (D : CPoly R) (p₁ : R) (hp : ι p₁ ≠ 0) (A : CPoly R)
    (t : E) : ∀ (ks : List E) (L : List (R × CPoly R)),
    (((ks.map (· / t)).zip (L.map fun q ↦ CPoly.sub q.2 (CPoly.smul (q.1 / p₁) A))).map
      fun p ↦ p.1 * (eval₂ ι x (toPoly p.2) / eval₂ ι x (toPoly D))).sum =
    (((ks.zip L).map fun kp ↦ kp.1 * (eval₂ ι x (toPoly kp.2.2) / eval₂ ι x (toPoly D))).sum -
      ((ks.zip L).map fun kp ↦ kp.1 * ι kp.2.1).sum *
        (eval₂ ι x (toPoly A) / eval₂ ι x (toPoly D)) / ι p₁) / t
  | k :: ks, q :: L => by
    rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.zip_cons_cons, List.map_cons,
      List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      sum_rel_trans ι x D p₁ hp A t ks L, toPoly_sub, toPoly_smul, eval₂_sub, eval₂_mul, eval₂_C,
      map_div₀]
    field_simp
    ring
  | [], _ => by simp
  | _ :: _, [] => by simp

lemma sum_rel_deriv (ι : R →+* E) (hι : ∀ r, (ι r)′ = 0) : ∀ (ks : List E) (L : List (R × CPoly R)),
    (∀ k ∈ ks, k′ = 0) → (((ks.zip L).map fun kp ↦ kp.1 * ι kp.2.1).sum)′ = 0
  | k :: ks, q :: L, h => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, map_add, Derivation.leibniz,
      h k (List.mem_cons_self ..), hι, sum_rel_deriv ι hι ks L fun k' hk' ↦
        h k' (List.mem_cons_of_mem _ hk')]
    simp
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp

set_option maxHeartbeats 1600000 in
/-- **The relation holds for every solution**: if `relQ` accepts `L = [(c_j, A_j)]`, every
solution `y ∈ C(x)` of `y′ + Gn y = ∑ K_j A_j/D` with constants `K_j` has `∑ c_j K_j = 0`. -/
theorem rel_of_relQ (ι : R →+* E) (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1)
    (Gn D : CPoly R) (L : List (R × CPoly R)) (hq : relQ Gn D L = true)
    (hGn : toPoly Gn ≠ 0) (hD0 : toPoly D ≠ 0)
    (ks : List E) (hlen : ks.length = L.length) (hks : ∀ k ∈ ks, k′ = 0)
    (y : E) (hy : y ∈ Fl x [])
    (heq : y′ + eval₂ ι x (toPoly Gn) * y = ((ks.zip L).map fun kp ↦
      kp.1 * (eval₂ ι x (toPoly kp.2.2) / eval₂ ι x (toPoly D))).sum) :
    ((ks.zip L).map fun kp ↦ kp.1 * ι kp.2.1).sum = 0 := by
  classical
  unfold relQ at hq
  split at hq
  swap
  · cases hq
  rename_i pre p suf hsp
  obtain ⟨rfl, hp0⟩ := relSplit_spec _ _ _ _ hsp
  simp only [Bool.not_eq_true'] at hq
  have hιp : ι p.1 ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hp0
  by_contra ht
  have ht' := sum_rel_deriv ι hι ks (pre ++ p :: suf) hks
  -- the constants split as the list
  obtain ⟨kpre, k, ksuf, rfl, hl1, hl2⟩ : ∃ kpre k ksuf, ks = kpre ++ k :: ksuf ∧
      kpre.length = pre.length ∧ ksuf.length = suf.length := by
    refine ⟨ks.take pre.length, ks.getD pre.length 0, ks.drop (pre.length + 1), ?_, ?_, ?_⟩
    · have h1 : pre.length < ks.length := by simp [hlen]
      rw [List.getD_eq_getElem _ _ h1, ← List.drop_eq_getElem_cons h1, List.take_append_drop]
    · simp [hlen]
    · simp only [List.length_drop, hlen, List.length_append, List.length_cons]
      omega
  obtain ⟨t, htdef⟩ : ∃ t, t = ((kpre.zip pre).map fun kp ↦ kp.1 * ι kp.2.1).sum + k * ι p.1 +
      ((ksuf.zip suf).map fun kp ↦ kp.1 * ι kp.2.1).sum := ⟨_, rfl⟩
  have hsplitR : ((kpre ++ k :: ksuf).zip (pre ++ p :: suf)).map (fun kp ↦ kp.1 * ι kp.2.1) =
      (kpre.zip pre).map (fun kp ↦ kp.1 * ι kp.2.1) ++ (k * ι p.1 ::
        (ksuf.zip suf).map fun kp ↦ kp.1 * ι kp.2.1) := by
    rw [List.zip_append hl1, List.zip_cons_cons, List.map_append, List.map_cons]
  rw [hsplitR, List.sum_append, List.sum_cons, ← add_assoc, ← htdef] at ht ht'
  rw [List.zip_append hl1, List.zip_cons_cons, List.map_append, List.map_cons, List.sum_append,
    List.sum_cons] at heq
  -- the solution scaled to the hyperplane
  refine Differential.XB.no_rde_of_prdeM ι hι x hx Gn _ D _ hGn hD0 hq
    ((kpre ++ ksuf).map (· / t)) (fun k' hk' ↦ ?_) (by simp [hl1, hl2]) (y / t)
    (div_mem hy (const_mem_Fl x [] ht')) ?_
  · obtain ⟨k'', hk'', rfl⟩ := List.mem_map.mp hk'
    rw [Derivation.leibniz_div, ht', hks k'' (List.mem_append.mpr (by
      rcases List.mem_append.mp hk'' with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)))]
    simp
  · rw [sumKA_zip, sum_rel_trans ι x D p.1 hιp p.2 t (kpre ++ ksuf),
      List.zip_append hl1, List.map_append, List.map_append,
      List.sum_append, List.sum_append, Derivation.leibniz_div, ht']
    simp only [toPoly_smul, eval₂_mul, eval₂_C, map_inv₀, smul_eq_mul, mul_zero, sub_zero]
    have hd : eval₂ ι x (toPoly D) ≠ 0 := fun h0 ↦ hD0 (eval₂_x_inj ι hι x hx _ h0)
    simp only at heq
    rw [eq_sub_of_add_eq heq]
    generalize (List.map (fun kp ↦ kp.1 * (eval₂ ι x (toPoly kp.2.2) / eval₂ ι x (toPoly D)))
      (kpre.zip pre)).sum = S1
    generalize (List.map (fun kp ↦ kp.1 * (eval₂ ι x (toPoly kp.2.2) / eval₂ ι x (toPoly D)))
      (ksuf.zip suf)).sum = S2
    generalize (List.map (fun kp ↦ kp.1 * ι kp.2.1) (kpre.zip pre)).sum = T1 at htdef ⊢
    generalize (List.map (fun kp ↦ kp.1 * ι kp.2.1) (ksuf.zip suf)).sum = T2 at htdef ⊢
    subst htdef
    field_simp
    ring

end Rel

/-! ### The candidates (a proposal: `relQ` checks them) -/

section Cand

variable {R : Type} [Field R] [DecidableEq R]

/-- Gauss–Jordan elimination on the first `ncol` columns: the pivot rows, reduced. -/
def rrefAux (ncol : ℕ) (col : ℕ) (done rows : List (List R)) : List (List R) :=
  if col < ncol then
    match rows.find? (fun r ↦ !decide (r.getD col 0 = 0)) with
    | none => rrefAux ncol (col + 1) done rows
    | some pr =>
      rrefAux ncol (col + 1)
        ((done.map fun r ↦ List.zipWith (fun a b ↦ a - r.getD col 0 * b) r
          (pr.map (· / pr.getD col 0))) ++ [pr.map (· / pr.getD col 0)])
        ((rows.erase pr).map fun r ↦ List.zipWith (fun a b ↦ a - r.getD col 0 * b) r
          (pr.map (· / pr.getD col 0)))
  else done
termination_by ncol - col

/-- The residuals of the elimination loop of `prdeRationalM Gn [1] A₀ As D`, as rows
`(R_{1,i}, …, R_{m,i}, R_{0,i})`. -/
def resRows [CharZero R] (Gn A₀ : CPoly R) (As : List (CPoly R)) (D : CPoly R) :
    List (List R) :=
  let P₁ := CPoly.mul [1] D
  let P₀ := CPoly.sub (CPoly.mul Gn D) (CPoly.mul [1] (CPoly.deriv D))
  let B₀ := CPoly.mul (CPoly.mul A₀ D) [1]
  let Bs := As.map fun A ↦ CPoly.mul (CPoly.mul A D) [1]
  let N := max (CPoly.degL B₀ Bs - odeDg P₁ P₀) ((trim D).length - 1) + 1
  let rm := fun B ↦ (odeLoopGen P₁ P₀ (odeDg P₁ P₀) (odePiv P₁ P₀) N ⟨[], B, none⟩).Rm
  let Rs := Bs.map rm
  let R0 := rm B₀
  let len := (R0 :: Rs).foldr (fun r m ↦ max r.length m) 0
  (List.range len).map fun i ↦ Rs.map (·.getD i 0) ++ [R0.getD i 0]

/-- The candidate relations `(c₀, c₁, …, c_m)` from rows `(c₁, …, c_m, c₀)`: the reduced rows
with a nonzero part in the parameters, `c₀` normalized to `1` when it is not zero; the rows
with fewer nonzero entries first. -/
def relCands (rows : List (List R)) (m : ℕ) : List (R × List R) :=
  let red := (rrefAux (m + 1) 0 [] rows).filter fun r ↦ (r.take m).any fun a ↦ !decide (a = 0)
  let nrm := red.map fun r ↦
    if r.getD m 0 = 0 then (r.getD m 0, r.take m)
    else (1, (r.take m).map (· / r.getD m 0))
  (nrm.mergeSort fun a b ↦ decide ((a.2.filter fun c ↦ c ≠ 0).length ≤
    (b.2.filter fun c ↦ c ≠ 0).length))

end Cand

end Uni
