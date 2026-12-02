import RischTragerBronstein.Mixed.ExpSumPair
import RischTragerBronstein.Mixed.UnifiedTrigNK
import RischTragerBronstein.Mixed.UnifiedExpPolyParam

/-!
# Two terms of one character: the answer from the decisions of the terms, for any base

The deciders for sums of exponentials (`xpDecideP`, `xbDecideC`, `xlDecide`) give no answer when
a class of terms of one character has two members that are not elementary: the class is
`(a_s + K a_t) m_s` with a constant `K = m_t/m_s ≠ 0` that the equations of the nodes do not
determine. `pairFind` looks for a pair `(s, t)` of one non-zero character whose other
class-mates are elementary, and answers *not elementary*

* without hypothesis (`some none`) when a test `unc s t` given by the base excludes
  `(a_s + K a_t) m_s` elementary for **every** constant `K`;
* under the hypothesis `w ≠ 0` (`some (some w)`), `w = m_t/m_s + c`, when `t` is not elementary
  and `(a_s − c a_t) m_s` is elementary for a constant `c ∈ ℚ(i)` proposed by `cand` (the class
  is then elementary exactly when `m_t/m_s = −c`: a statement about the value of a constant such
  as `e^{i}`).

* `Uni.monoU` (`monoU_val`): the monomial of an exponent vector as an expression;
* `Uni.pairFind`, **`Uni.pairFind_spec`**: the statement for any base, from a splitting theorem
  over a subfield `S` of coefficients, the decisions of the terms, and the soundness of the
  tests of characters and of `unc`;
* `Uni.evQi`, `Uni.candE`: the candidate `c = a_s/a_t` from the values at a rational point (a
  proposal: the decision of `(a_s − c a_t) m_s` checks it).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- `t^k`, `k ∈ ℤ`. -/
def zpwU (t : UE) (k : ℤ) : UE :=
  if 0 ≤ k then UT.upow t k.toNat else .inv (UT.upow t (-k).toNat)

/-- The monomial `∏ Nⱼ^{vⱼ}`. -/
def monoU : List UE → List ℤ → UE
  | N :: ns, k :: v => .mul (zpwU N k) (monoU ns v)
  | _, _ => .cst 1

/-- The constant `p + q i`. -/
def cstU (p q : ℚ) : UE := .add (.cst p) (.mul (.cst q) UT.kap)

/-- The expression `m_t/m_s + c`: the class of `s`, `t` is not elementary when it does not
vanish. -/
def pairW (ns : List UE) (s t : XT) (pq : ℚ × ℚ) : UE :=
  .add (.mul (monoU ns t.1) (.inv (monoU ns s.1))) (cstU pq.1 pq.2)

/-- The gate of a pair `(s, t)`: distinct exponent vectors, one non-zero character, the other
terms of that character elementary. -/
def pairGate (nz : List ℤ → Bool) (same diff : List ℤ → List ℤ → Bool)
    (ds : List (XT × Option Bool)) (s t : XT) : Bool :=
  !decide (t.1 = s.1) && nz s.1 && same t.1 s.1 &&
    ds.all fun ud ↦ decide (ud.1.1 = s.1) || decide (ud.1.1 = t.1) || diff ud.1.1 s.1 ||
      ud.2 == some true

/-- A pair that no constant makes elementary. -/
def pairU (nz : List ℤ → Bool) (same diff : List ℤ → List ℤ → Bool) (unc : XT → XT → Bool)
    (ds : List (XT × Option Bool)) : Bool :=
  ds.any fun sd ↦ ds.any fun td ↦ pairGate nz same diff ds sd.1 td.1 && unc sd.1 td.1

/-- A pair `(s, t)` with `t` not elementary and `(a_s − c a_t) m_s` elementary: the expression
`m_t/m_s + c`. -/
def pairK (nz : List ℤ → Bool) (same diff : List ℤ → List ℤ → Bool) (dT : XT → Option Bool)
    (cand : XT → XT → List (ℚ × ℚ)) (ns : List UE) (ds : List (XT × Option Bool)) :
    Option UE :=
  ds.findSome? fun sd ↦ ds.findSome? fun td ↦
    if pairGate nz same diff ds sd.1 td.1 && (td.2 == some false) then
      (cand sd.1 td.1).findSome? fun pq ↦
        if dT (sd.1.1, .add sd.1.2 (.neg (.mul (cstU pq.1 pq.2) td.1.2))) == some true then
          some (pairW ns sd.1 td.1 pq)
        else none
    else none

/-- **The answer for a class with two terms that are not elementary**: `some none` — not
elementary; `some (some w)` — not elementary when `w ≠ 0`. Nothing is computed (`none`) when
no two terms have the same non-zero character. -/
def pairFind (nz : List ℤ → Bool) (same diff : List ℤ → List ℤ → Bool) (dT : XT → Option Bool)
    (cand : XT → XT → List (ℚ × ℚ)) (unc : XT → XT → Bool) (ns : List UE)
    (l : List XT) : Option (Option UE) :=
  if l.any fun s ↦ l.any fun t ↦ !decide (t.1 = s.1) && nz s.1 && same t.1 s.1 then
    if pairU nz same diff unc (l.map fun s ↦ (s, dT s)) then some none
    else (pairK nz same diff dT cand ns (l.map fun s ↦ (s, dT s))).map some
  else none

/-- The value in `ℚ(i)` at `x = 2`, `base = 3`. -/
def evQi (base : UE) : UE → Option (ℚ × ℚ)
  | .x => some (2, 0)
  | .cst q => some (q, 0)
  | .add a b => (evQi base a).bind fun u ↦ (evQi base b).map fun w ↦ (u.1 + w.1, u.2 + w.2)
  | .mul a b => (evQi base a).bind fun u ↦ (evQi base b).map fun w ↦
      (u.1 * w.1 - u.2 * w.2, u.1 * w.2 + u.2 * w.1)
  | .neg a => (evQi base a).map fun u ↦ (-u.1, -u.2)
  | .inv a => (evQi base a).bind fun u ↦
      if u.1 ^ 2 + u.2 ^ 2 = 0 then none
      else some (u.1 / (u.1 ^ 2 + u.2 ^ 2), -u.2 / (u.1 ^ 2 + u.2 ^ 2))
  | .root n a => if UE.root n a = UT.kap then some (0, 1) else none
  | .exp a => if UE.exp a = base then some (3, 0) else none
  | .log a => if UE.log a = base then some (3, 0) else none
  | .atan _ => none

/-- The candidate `c = a_s/a_t` from the values at a point. -/
def candE (base : UE) (s t : XT) : List (ℚ × ℚ) :=
  ((evQi base (.mul s.2 (.inv t.2))).toList).filter fun pq ↦ !decide (pq = (0, 0))

section Val

variable {E : Type*} [Field E]

lemma zpwU_val (x : E) (ρ : UE → E) (t : UE) (k : ℤ) :
    UE.val x ρ (zpwU t k) = UE.val x ρ t ^ k := by
  unfold zpwU
  split_ifs with hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [UT.upow_val, Int.toNat_natCast, zpow_natCast]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
    subst hn
    rw [UE.val, UT.upow_val, neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast]

lemma monoU_val (x : E) (ρ : UE → E) : ∀ (ns : List UE) (v : List ℤ),
    (∀ N ∈ ns, UE.val x ρ N = ρ N) → UE.val x ρ (monoU ns v) = monoV (ns.map ρ) v
  | [], v, _ => by simp [monoU, monoV, UE.val]
  | N :: ns, [], _ => by simp [monoU, monoV, UE.val]
  | N :: ns, k :: v, h => by
    have ih := monoU_val x ρ ns v fun N' hN' ↦ h N' (List.mem_cons_of_mem _ hN')
    rw [monoU, UE.val, zpwU_val, ih, h N (List.mem_cons_self ..)]
    simp [monoV]

end Val

section Spec

variable {E : Type} [Field E] [Differential E] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the two rules from the merged class
/-- **`pairFind` is correct**, for any base. -/
theorem pairFind_spec (x : E) (ρ : UE → E) (ns : List UE)
    (hnsv : ∀ N ∈ ns, UE.val x ρ N = ρ N) (hκ' : (ρ UT.kap)′ = 0)
    (hgs2 : ∀ g ∈ gsOf x ρ ns, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1)
    (l' : List XT) (g2 : (l'.map Prod.fst).Nodup)
    (S : Subfield E) (hS : ∀ c : E, c′ = 0 → c ∈ S) (hcoef : ∀ s ∈ l', UE.val x ρ s.2 ∈ S)
    (split : ∀ G : List (List ℤ × E),
      (G.map fun p ↦ Differential.lin (gsOf x ρ ns) p.1).Nodup → (∀ g ∈ G, g.2 ∈ S) →
      ∀ w ∈ G, Differential.lin (gsOf x ρ ns) w.1 ≠ 0 →
      HasElementaryIntegral ((G.map (Differential.XP.termVal' (gsOf x ρ ns))).sum) →
        HasElementaryIntegral (Differential.XP.termVal' (gsOf x ρ ns) w))
    (nz : List ℤ → Bool) (same diff : List ℤ → List ℤ → Bool)
    (hnz : ∀ s ∈ l', nz s.1 = true → Differential.lin (gsOf x ρ ns) s.1 ≠ 0)
    (hsame : ∀ s ∈ l', ∀ t ∈ l', same t.1 s.1 = true →
      Differential.lin (gsOf x ρ ns) t.1 = Differential.lin (gsOf x ρ ns) s.1)
    (hdiff : ∀ s ∈ l', ∀ t ∈ l', diff t.1 s.1 = true →
      Differential.lin (gsOf x ρ ns) t.1 ≠ Differential.lin (gsOf x ρ ns) s.1)
    (dT : XT → Option Bool)
    (hT : ∀ (s : XT) (b' : Bool), dT s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true))
    (cand : XT → XT → List (ℚ × ℚ)) (unc : XT → XT → Bool)
    (hunc : ∀ s ∈ l', ∀ t ∈ l', unc s t = true →
      Differential.lin (gsOf x ρ ns) s.1 ≠ 0 → ∀ K : E, K′ = 0 →
      ¬ HasElementaryIntegral
        ((UE.val x ρ s.2 + K * UE.val x ρ t.2) * monoV (ns.map ρ) s.1))
    (e : UE) (hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum) (r : Option UE)
    (h : pairFind nz same diff dT cand unc ns l' = some r)
    (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  obtain ⟨gs, hgsdef⟩ : ∃ gs : List (E × E), gs = gsOf x ρ ns := ⟨_, rfl⟩
  rw [← hgsdef] at hgs2 split hnz hsame hdiff hunc
  have htv : ∀ s : XT, Differential.XP.termVal' gs (s.1, UE.val x ρ s.2) = tvx x ρ ns s :=
    fun s ↦ by
      rw [Differential.XP.termVal', tvx, hgsdef, mono_gsOf]
  have hm0 : ∀ v : List ℤ, Differential.mono gs v ≠ 0 := fun v ↦
    Differential.XP.mono_ne_zero' gs v fun g hg ↦ (hgs2 g hg).1
  obtain ⟨T, hTdef⟩ : ∃ T : List (List ℤ × E),
      T = l'.map fun s : XT ↦ (s.1, UE.val x ρ s.2) := ⟨_, rfl⟩
  have hTS : ∀ q ∈ T, q.2 ∈ S := fun q hq ↦ by
    rw [hTdef] at hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
    exact hcoef s hs
  have hTnd : (T.map Prod.fst).Nodup := by
    rw [hTdef, List.map_map]
    exact g2
  have hTm : ∀ s ∈ l', ((s.1, UE.val x ρ s.2) : List ℤ × E) ∈ T := fun s hs ↦ by
    rw [hTdef]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  have hsumT : (T.map (Differential.XP.termVal' gs)).sum = UE.val x ρ e := by
    rw [hTdef, List.map_map, hvale]
    congr 1
    exact List.map_congr_left fun s _ ↦ htv s
  have hds : ∀ s ∈ l', (s, dT s) ∈ l'.map fun s ↦ (s, dT s) :=
    fun s hs ↦ List.mem_map.mpr ⟨s, hs, rfl⟩
  -- a gated pair
  have hpre : ∀ s ∈ l', ∀ t ∈ l',
      pairGate nz same diff (l'.map fun s ↦ (s, dT s)) s t = true →
      t.1 ≠ s.1 ∧ Differential.lin gs t.1 = Differential.lin gs s.1 ∧
      Differential.lin gs s.1 ≠ 0 ∧
      ∀ q ∈ T, q ≠ (s.1, UE.val x ρ s.2) → q ≠ (t.1, UE.val x ρ t.2) →
        Differential.lin gs q.1 = Differential.lin gs s.1 →
        HasElementaryIntegral (Differential.XP.termVal' gs q) := by
    intro s hs t ht hg
    unfold pairGate at hg
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hg
    obtain ⟨⟨⟨hne, hnzs⟩, hsm⟩, hall⟩ := hg
    refine ⟨hne, hsame s hs t ht hsm, hnz s hs hnzs, fun q hq hq1 hq2 hc ↦ ?_⟩
    rw [hTdef] at hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    rw [htv]
    have h1 := List.all_eq_true.mp hall _ (hds u hu)
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · have h2 := List.inj_on_of_nodup_map g2 hu hs h1
      rw [h2] at hq1
      exact absurd rfl hq1
    · have h2 := List.inj_on_of_nodup_map g2 hu ht h1
      rw [h2] at hq2
      exact absurd rfl hq2
    · exact absurd hc (hdiff s hs u hu h1)
    · exact (hT u true h1).mpr rfl
  unfold pairFind at h
  split_ifs at h with hpair hU
  · -- no constant makes the class elementary
    unfold pairU at hU
    obtain ⟨sd, hsd, hU⟩ := List.any_eq_true.mp hU
    obtain ⟨td, htd, hU⟩ := List.any_eq_true.mp hU
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp htd
    rw [Bool.and_eq_true] at hU
    obtain ⟨hg, hu⟩ := hU
    obtain ⟨hne, hch, hs0, hoth⟩ := hpre s hs t ht hg
    intro hE
    obtain ⟨K, hK', -, hQ⟩ := Differential.XB.class2_merge S hS gs hgs2
      (fun w ↦ HasElementaryIntegral (Differential.XP.termVal' gs w)) split T hTS hTnd
      (s.1, UE.val x ρ s.2) (t.1, UE.val x ρ t.2) (hTm s hs) (hTm t ht)
      (fun h0 ↦ hne (Prod.mk.inj h0).1) hch hs0 hoth (by rw [hsumT]; exact hE)
    refine hunc s hs t ht hu hs0 K hK' ?_
    have h1 : Differential.XP.termVal' gs (s.1, UE.val x ρ s.2 + K * UE.val x ρ t.2) =
        (UE.val x ρ s.2 + K * UE.val x ρ t.2) * monoV (ns.map ρ) s.1 := by
      rw [Differential.XP.termVal', hgsdef, mono_gsOf]
    rw [← h1]
    exact hQ
  · -- the class is elementary for one value of the constant only
    obtain ⟨w, hwK, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold pairK at hwK
    obtain ⟨sd, hsd, hK1⟩ := List.exists_of_findSome?_eq_some hwK
    obtain ⟨td, htd, hK2⟩ := List.exists_of_findSome?_eq_some hK1
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp htd
    split_ifs at hK2 with hg
    rw [Bool.and_eq_true, beq_iff_eq] at hg
    obtain ⟨hg, htN⟩ := hg
    obtain ⟨pq, -, hK3⟩ := List.exists_of_findSome?_eq_some hK2
    split_ifs at hK3 with hdE
    obtain rfl := Option.some.inj hK3
    rw [beq_iff_eq] at hdE
    obtain ⟨hne, hch, hs0, hoth⟩ := hpre s hs t ht hg
    have hwv := hw _ rfl
    obtain ⟨c, hcdef⟩ : ∃ c : E, c = UE.val x ρ (cstU pq.1 pq.2) := ⟨_, rfl⟩
    have hc' : c′ = 0 := by
      rw [hcdef]
      change (((pq.1 : ℚ) : E) + ((pq.2 : ℚ) : E) * ρ UT.kap)′ = 0
      rw [map_add, Derivation.leibniz, hκ', Differential.deriv_ratCast_L,
        Differential.deriv_ratCast_L]
      simp
    rw [← hsumT]
    refine Differential.XB.not_hei_pair_const S hS gs hgs2 split T hTS hTnd
      (s.1, UE.val x ρ s.2) (t.1, UE.val x ρ t.2) (hTm s hs) (hTm t ht)
      (fun h0 ↦ hne (Prod.mk.inj h0).1) hch hs0 hoth c hc' ?_ ?_ ?_
    · have h1 := (hT _ true hdE).mpr rfl
      have h2 : tvx x ρ ns (s.1, .add s.2 (.neg (.mul (cstU pq.1 pq.2) t.2))) =
          Differential.XP.termVal' gs (s.1, UE.val x ρ s.2 - c * UE.val x ρ t.2) := by
        rw [Differential.XP.termVal', hgsdef, mono_gsOf, tvx, hcdef]
        simp only [UE.val]
        ring
      rw [← h2]
      exact h1
    · rw [htv]
      intro h0
      have := (hT t false htN).mp h0
      cases this
    · intro h0
      apply hwv
      have hmu : ∀ v : List ℤ, UE.val x ρ (monoU ns v) = Differential.mono gs v := fun v ↦ by
        rw [monoU_val x ρ ns v hnsv, hgsdef, mono_gsOf]
      change UE.val x ρ (monoU ns t.1) * (UE.val x ρ (monoU ns s.1))⁻¹ +
        UE.val x ρ (cstU pq.1 pq.2) = 0
      rw [hmu, hmu, ← hcdef]
      have h3 := hm0 s.1
      field_simp
      linear_combination h0

end Spec

end Uni
