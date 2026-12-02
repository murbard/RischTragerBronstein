import RischTragerBronstein.Mixed.PrdeMulti
import RischTragerBronstein.Mixed.UnifiedClassDec
import RischTragerBronstein.Mixed.UnifiedSumReal

/-!
# A class of three or more terms of one character with unrelated coefficients, over `ℚ(i)(x)`

`classFind` (`UnifiedClassCore.lean`) reduces a class on one or two pivots: every other member
must be related to a pivot by a constant of `ℚ(i)` or by an elementary difference. A class
`a₁ m₁ + a₂ m₂ + a₃ m₃` whose coefficients are independent modulo the image of `y ↦ y′ + χ y`
(`exp(x²) + exp(x² + 1)/x + exp(x² + 2)/(x + 1)`: `1`, `1/x`, `1/(x + 1)`) is refused there. Here
the class is merged on one pivot `s` with all its members that are not decided elementary,
`(a_s + ∑_u K_u a_u) m_s`, `K_u = m_u/m_s` constants, and the Risch equation of the merged term
`y′ + χ y = a_s + ∑ K_u a_u` is excluded **for all constants at once** by the parametric solver
with several parameters (`CPoly.prdeRationalM`, `Differential.XB.no_rde_of_prdeM`). No
hypothesis on the constants is needed.

* `Uni.multiRule` (**`multiRule_spec`**, for any base): the rule on the decisions of the terms,
  given a test `uncM s R` that excludes `(a_s + ∑_{u ∈ R} K_u a_u) m_s` elementary for all
  constants `K_u`;
* `Uni.uncPM` (`frAcc`: the coefficients over one denominator): the test over `ℚ(i)(x)`;
* **`Uni.xpMulti`** (`xpMulti_spec`, `xpMulti_ok : UOK xpMulti`), `Uni.tDecideXPM`
  (`tDecideXPM_tok : TOK tDecideXPM`), `Uni.xpMultiR` (`runReal`, no sine or cosine).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- The class-mates of `s` that are not decided elementary. -/
def multiR (same : List ℤ → List ℤ → Bool) (s : XT) (ds : List (XT × Option Bool)) : List XT :=
  (ds.filter fun ud ↦ !decide (ud.1.1 = s.1) && same ud.1.1 s.1 && ud.2 != some true).map
    Prod.fst

/-- **The rule**: a pivot `s` of non-zero character not decided elementary, every term of its
character or of another (`same`, `diff`), at least two other class-mates not decided
elementary, and the test `uncM`. -/
def multiRule (nz : List ℤ → Bool) (same diff : List ℤ → List ℤ → Bool)
    (uncM : XT → List XT → Bool) (ds : List (XT × Option Bool)) : Bool :=
  ds.any fun sd ↦ nz sd.1.1 && sd.2 != some true &&
    (ds.all fun ud ↦ same ud.1.1 sd.1.1 || diff ud.1.1 sd.1.1) &&
    decide (2 ≤ (multiR same sd.1 ds).length) && uncM sd.1 (multiR same sd.1 ds)

section Sum

variable {E : Type*} [Field E]

lemma sum_filter_pivot (s : XT) (c : XT → Bool) (F : XT → E) : ∀ l : List XT,
    (l.map Prod.fst).Nodup → s ∈ l → c s = true →
    ((l.filter c).map F).sum = F s + ((l.filter fun u ↦ !decide (u.1 = s.1) && c u).map F).sum
  | [], _, hs, _ => by cases hs
  | a :: l, hnd, hs, hc => by
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases has : a = s
    · subst has
      have hl : ∀ u ∈ l, u.1 ≠ a.1 := fun u hu h1 ↦ hnd.1 (h1 ▸ List.mem_map_of_mem hu)
      have hf : (l.filter fun u ↦ !decide (u.1 = a.1) && c u) = l.filter c :=
        List.filter_congr fun u hu ↦ by simp [hl u hu]
      rw [List.filter_cons_of_pos hc, List.filter_cons_of_neg (by simp), hf, List.map_cons,
        List.sum_cons]
    · have hs' : s ∈ l := (List.mem_cons.mp hs).resolve_left (Ne.symm has)
      have ha1 : a.1 ≠ s.1 := fun h1 ↦ hnd.1 (h1 ▸ List.mem_map_of_mem hs')
      have ih := sum_filter_pivot s c F l hnd.2 hs' hc
      by_cases hca : c a = true
      · rw [List.filter_cons_of_pos hca, List.filter_cons_of_pos (by simp [ha1, hca]),
          List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
        ring
      · rw [List.filter_cons_of_neg hca, List.filter_cons_of_neg (by simp [hca]), ih]

end Sum

section Spec

variable {E : Type} [Field E] [Differential E] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the class merged on the pivot, the elementary members removed
/-- **`multiRule` is correct**, for any base (the context of `FindOK`, the test `uncM`). -/
theorem multiRule_spec (x : E) (ρ : UE → E) (ns : List UE)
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
    (uncM : XT → List XT → Bool)
    (hunc : ∀ s ∈ l', ∀ R : List XT, (∀ u ∈ R, u ∈ l') → uncM s R = true →
      Differential.lin (gsOf x ρ ns) s.1 ≠ 0 → ∀ K : XT → E, (∀ u ∈ R, (K u)′ = 0) →
      ¬ HasElementaryIntegral ((UE.val x ρ s.2 + (R.map fun u ↦ K u * UE.val x ρ u.2).sum) *
        monoV (ns.map ρ) s.1))
    (e : UE) (hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum)
    (h : multiRule nz same diff uncM (l'.map fun s ↦ (s, dT s)) = true) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  intro hE
  obtain ⟨sd, hsd, hrule⟩ := List.any_eq_true.mp h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrule
  obtain ⟨⟨⟨⟨hnzs, hds⟩, hsd'⟩, -⟩, hun⟩ := hrule
  obtain ⟨gs, hgsdef⟩ : ∃ gs : List (E × E), gs = gsOf x ρ ns := ⟨_, rfl⟩
  rw [← hgsdef] at hgs2 split hsame hdiff hnz hunc
  have hmg : ∀ v : List ℤ, Differential.mono gs v = monoV (ns.map ρ) v := fun v ↦ by
    rw [hgsdef, mono_gsOf]
  have hm0 : ∀ v : List ℤ, Differential.mono gs v ≠ 0 := fun v ↦
    Differential.XP.mono_ne_zero' gs v fun g hg ↦ (hgs2 g hg).1
  have hs0 := hnz s hs hnzs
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
  obtain ⟨K, hKdef⟩ : ∃ K : XT → E,
      K = fun u ↦ Differential.mono gs u.1 / Differential.mono gs s.1 := ⟨_, rfl⟩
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
        K u * UE.val x ρ u.2).sum := by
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
    simp only [hKdef]
    ring
  refine hunc s hs _ (fun u hu ↦ ?_) hun hs0 K (fun u hu ↦ ?_) ?_
  · rw [hR] at hu
    exact (List.mem_filter.mp hu).1
  · rw [hR] at hu
    obtain ⟨hul, hu2⟩ := List.mem_filter.mp hu
    rw [hcdef] at hu2
    simp only [Bool.and_eq_true] at hu2
    have hlin := (hlinsame u hul).mpr hu2.2.1
    rw [hKdef]
    simp only
    rw [Derivation.leibniz_div, Differential.XP.mono_deriv' gs _ hgs2,
      Differential.XP.mono_deriv' gs _ hgs2, hlin]
    simp only [smul_eq_mul]
    ring
  · rw [← hval, ← hmg]
    exact key

end Spec

section Dec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The coefficients of the list over one denominator: `(A₀, As, D)`, `A₀/D` the first
coefficient, `As[j]/D` the coefficient of the `j`-th term. -/
def frAcc : CPoly (NFC.NF f) × List (CPoly (NFC.NF f)) × CPoly (NFC.NF f) → List XT →
    Option (CPoly (NFC.NF f) × List (CPoly (NFC.NF f)) × CPoly (NFC.NF f))
  | acc, [] => some acc
  | acc, u :: R => (frK f u.2).bind fun w ↦
      frAcc (CPoly.mul acc.1 w.2, (acc.2.1.map fun A ↦ CPoly.mul A w.2) ++
        [CPoly.mul w.1 acc.2.2], CPoly.mul acc.2.2 w.2) R

/-- **No constants `K_u` make `(a_s + ∑ K_u a_u) m_s` elementary** over `ℚ(i)(x)`: the
parametric Risch equation with several parameters has no solution. -/
def uncPM (ps : List (CPoly (NFC.NF f))) (s : XT) (R : List XT) : Bool :=
  match (frK f s.2).bind fun u ↦ frAcc f (u.1, [], u.2) R with
  | some a => !CPoly.prdeRationalM (CPoly.deriv (qcomb ps s.1)) [1] a.1 a.2.1 a.2.2
  | none => false

lemma sumKA_append {E : Type} [Field E] (ι : NFC.NF f →+* E) (x : E) (D : CPoly (NFC.NF f)) :
    ∀ (ks : List E) (As : List (CPoly (NFC.NF f))), ks.length = As.length → ∀ k A,
      Differential.XB.sumKA ι x D (ks ++ [k]) (As ++ [A]) =
        Differential.XB.sumKA ι x D ks As + k * (eval₂ ι x (toPoly A) / eval₂ ι x (toPoly D))
  | [], [], _, k, A => by simp [Differential.XB.sumKA]
  | k' :: ks, A' :: As, h, k, A => by
    rw [List.cons_append, List.cons_append, Differential.XB.sumKA, Differential.XB.sumKA,
      sumKA_append ι x D ks As (by simpa using h) k A]
    ring
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

lemma sumKA_scale {E : Type} [Field E] (ι : NFC.NF f →+* E) (x : E) (D W : CPoly (NFC.NF f))
    (hW : eval₂ ι x (toPoly W) ≠ 0) : ∀ (ks : List E) (As : List (CPoly (NFC.NF f))),
      Differential.XB.sumKA ι x (CPoly.mul D W) ks (As.map fun A ↦ CPoly.mul A W) =
        Differential.XB.sumKA ι x D ks As
  | k :: ks, A :: As => by
    rw [List.map_cons, Differential.XB.sumKA, Differential.XB.sumKA, sumKA_scale ι x D W hW ks As,
      toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul, mul_div_mul_right _ _ hW]
  | [], _ => by simp [Differential.XB.sumKA]
  | _ :: _, [] => by simp [Differential.XB.sumKA]

lemma sumKA_map {E E' : Type} [Field E] [Field E'] (ψ : E →+* E') (ι : NFC.NF f →+* E) (x : E)
    (D : CPoly (NFC.NF f)) : ∀ (ks : List E) (As : List (CPoly (NFC.NF f))),
      ψ (Differential.XB.sumKA ι x D ks As) =
        Differential.XB.sumKA (ψ.comp ι) (ψ x) D (ks.map ψ) As
  | k :: ks, A :: As => by
    rw [List.map_cons, Differential.XB.sumKA, Differential.XB.sumKA, map_add, map_mul, map_div₀,
      Polynomial.hom_eval₂, Polynomial.hom_eval₂, sumKA_map ψ ι x D ks As]
  | [], _ => by simp [Differential.XB.sumKA]
  | _ :: _, [] => by simp [Differential.XB.sumKA]

lemma frAcc_spec {E : Type} [Field E] (x : E) (ρ : UE → E) (ι : NFC.NF f →+* E)
    (hι : ι (NFC.mk f [0, 1]) = ρ UT.kap)
    (hinj : ∀ P : (NFC.NF f)[X], eval₂ ι x P = 0 → P = 0) (a0 : E) :
    ∀ (R P : List XT) (acc a : CPoly (NFC.NF f) × List (CPoly (NFC.NF f)) × CPoly (NFC.NF f)),
      toPoly acc.2.2 ≠ 0 → eval₂ ι x (toPoly acc.1) / eval₂ ι x (toPoly acc.2.2) = a0 →
      acc.2.1.length = P.length →
      (∀ K : XT → E, Differential.XB.sumKA ι x acc.2.2 (P.map K) acc.2.1 =
        (P.map fun u ↦ K u * UE.val x ρ u.2).sum) →
      frAcc f acc R = some a →
      toPoly a.2.2 ≠ 0 ∧ eval₂ ι x (toPoly a.1) / eval₂ ι x (toPoly a.2.2) = a0 ∧
        a.2.1.length = (P ++ R).length ∧
        ∀ K : XT → E, Differential.XB.sumKA ι x a.2.2 ((P ++ R).map K) a.2.1 =
          ((P ++ R).map fun u ↦ K u * UE.val x ρ u.2).sum
  | [], P, acc, a, h1, h2, h3, h4, h => by
    obtain rfl := Option.some.inj h
    simpa using ⟨h1, h2, h3, h4⟩
  | u :: R, P, acc, a, h1, h2, h3, h4, h => by
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hw0, hwv⟩ := frK_val f x ρ ι hι hinj u.2 w hw
    have hw1 : eval₂ ι x (toPoly w.2) ≠ 0 := fun h0 ↦ hw0 (hinj _ h0)
    have hd1 : eval₂ ι x (toPoly acc.2.2) ≠ 0 := fun h0 ↦ h1 (hinj _ h0)
    have key := frAcc_spec x ρ ι hι hinj a0 R (P ++ [u]) _ a
      (by simp only [toPoly_mul]; exact mul_ne_zero h1 hw0)
      (by
        simp only [toPoly_mul, eval₂_mul]
        rw [mul_div_mul_right _ _ hw1]
        exact h2)
      (by simp [h3])
      (fun K ↦ by
        simp only
        rw [List.map_append, List.map_singleton,
          sumKA_append f ι x _ _ _ (by simp [h3]), sumKA_scale f ι x _ _ hw1, h4 K,
          List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hwv,
          toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul]
        field_simp)
      h
    simpa using key

end Dec

/-- **Sums of exponentials of polynomials over `ℚ(i)`, a class of three or more terms with
unrelated coefficients**: *not elementary* when the parametric Risch equation of the class
merged on a pivot has no solution for any constants. -/
def xpMulti (e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s ∈ expNodes e)) &&
        decide (UT.kap ∈ e.nodes) then
      (polys fIae (expNodes e)).bind fun ps ↦
        (xpar (expNodes e) e).bind fun l ↦
          if (grpX l).any (fun s ↦ !isZero (CPoly.deriv (qcomb ps s.1)) &&
              decide (3 ≤ ((grpX l).filter fun u ↦ sameCh fIae ps u.1 s.1).length)) &&
            multiRule (fun c ↦ !isZero (CPoly.deriv (qcomb ps c))) (sameCh fIae ps)
              (fun c c' ↦ !sameCh fIae ps c c') (uncPM fIae ps)
              ((grpX l).map fun s ↦ (s, decT fIae ps s)) then some false
          else none
    else none
  else none

/-- `runTrigN` with `xpMulti`, under the gate of `tDecideXP`. -/
def tDecideXPM (bs : List UE) (e : UTN) : Option Bool :=
  if xcount (e.read bs) ≤ 256 then runTrigN xpMulti bs e else none

/-- `xpMulti` on an input without sine and cosine. -/
def xpMultiR (e : UE) : Option Bool :=
  if xcount e ≤ 256 then runReal xpMulti e else none

section Spec2

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the number field `ℚ(i)` as a field of constants, then the rule
/-- **`xpMulti` is correct** (the shape of `uDecideS_spec`). -/
theorem xpMulti_spec (e : UE) (ans : Bool) (h : xpMulti e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xpMulti at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hN
  obtain ⟨hnodes, hκm⟩ := hN
  obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hrule
  obtain rfl := Option.some.inj h
  refine ⟨fun h0 ↦ (by cases h0), fun hEI ↦ ?_⟩
  exfalso
  rw [Bool.and_eq_true] at hrule
  obtain ⟨-, hrule⟩ := hrule
  obtain ⟨ns, hnsdef⟩ : ∃ ns : List UE, ns = expNodes e := ⟨_, rfl⟩
  rw [← hnsdef] at hnodes hps hl
  have hnsm : ∀ N ∈ ns, N ∈ e.nodes := fun N hN ↦ by
    rw [hnsdef, expNodes, List.mem_dedup] at hN
    exact (List.mem_filter.mp hN).1
  -- `i`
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
  -- the generators
  have hpm := polys_mem fIae x ρ ι hιg ns ps hps
  have hlin := polys_lin fIae x ρ ι hιg hιc hx ns ps hps
  have hnode : ∀ N ∈ ns, ρ N ≠ 0 ∧ ∃ P : (NFC.NF fIae)[X],
      (ρ N)′ = eval₂ ι x (derivative P) * ρ N := fun N hN ↦ by
    obtain ⟨a, p, rfl, hv⟩ := hpm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    exact ⟨h2, toPoly p, by rw [h1, hv, deriv_eval₂_const ι hιc x hx]⟩
  have hns0 : ∀ N ∈ ns, ρ N ≠ 0 := fun N hN ↦ (hnode N hN).1
  obtain ⟨gs, hgsdef⟩ : ∃ gs : List (E × E), gs = gsOf x ρ ns := ⟨_, rfl⟩
  have hgs1 : gs.map Prod.fst = ns.map ρ := by
    rw [hgsdef, gsOf, List.map_map]
    rfl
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
      (insert x {t | t ∈ gs.map Prod.fst} ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | hs'
      · exact Subfield.subset_closure (Or.inr hκ')
      · refine Subfield.subset_closure (Or.inl (Or.inr ?_))
        rw [hgs1]
        exact List.mem_map_of_mem hs'
  have genT : ∀ t : E, ∀ z : E, z ∈ adjoin Kc (({x, t} : Set E) ∪ {u | u ∈ ns.map ρ}) := by
    intro t z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | hs'
      · obtain ⟨k, hk⟩ := hconst _ hκ'
        rw [← hk]
        exact IntermediateField.algebraMap_mem _ k
      · exact subset_adjoin Kc _ (Or.inr (List.mem_map_of_mem hs'))
  have hts : ∀ u ∈ ns.map ρ, u ≠ 0 ∧ ∃ P : (NFC.NF fIae)[X],
      u′ = eval₂ ι x (derivative P) * u := fun u hu ↦ by
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu
    exact hnode N hN
  -- the Laurent polynomial
  obtain ⟨x1, x2⟩ := xpar_spec x ρ ns hns0 e l hl
  obtain ⟨g1, g2, g3⟩ := grpX_spec x ρ ns l x1
  obtain ⟨l', hl'def⟩ : ∃ l' : List XT, l' = grpX l := ⟨_, rfl⟩
  rw [← hl'def] at g1 g2 g3 hrule
  have hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum := by rw [x2, g3]
  -- the characters
  have hchar : ∀ v : List ℤ, Differential.lin gs v =
      eval₂ ι x (toPoly (CPoly.deriv (qcomb ps v))) := fun v ↦ by
    rw [hgsdef, hlin v, toPoly_deriv]
  -- a coefficient alone
  have hZ : ∀ (c : UE) (bz : Bool), zDec fIae ps c = some bz →
      (HasElementaryIntegral (UE.val x ρ c) ↔ bz = true) := by
    intro c bz hbz
    unfold zDec at hbz
    split at hbz
    · cases hbz
    · rename_i p ps'
      obtain ⟨t, ht, hbz⟩ := Option.bind_eq_some_iff.mp hbz
      split_ifs at hbz with hda
      obtain rfl := Option.some.inj hbz
      rcases hns' : ns with _ | ⟨N, ns'⟩
      · rw [hns'] at hps
        cases hps
      · have hNm : N ∈ ns := by rw [hns']; exact List.mem_cons_self ..
        rw [hns'] at hps
        obtain ⟨a, ha, hps⟩ := Option.bind_eq_some_iff.mp hps
        obtain ⟨p', hp', hps⟩ := Option.bind_eq_some_iff.mp hps
        obtain ⟨ps'', -, hps⟩ := Option.map_eq_some_iff.mp hps
        obtain ⟨rfl, -⟩ := List.cons.inj hps
        obtain rfl := expArg_some ha
        obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hNm)
        have hv := polyK_val x ρ fIae UT.kap ι hιg a p' hp'
        have key := Tower.decideExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E) (fun _ ↦ rfl)
          p' hda hC hconst ι x (ρ (.exp a)) hιc hx
          (by rw [h1, hv, deriv_eval₂_const ι hιc x hx]) h2 (ns.map ρ) hts (genT _)
          (fun _ ↦ NFC.mk fIae [0, 1]) t
        rw [toMEc_val x ρ _ rfl hιg c t ht] at key
        exact key
  -- one term
  have hT : ∀ (s : XT) (b' : Bool), decT fIae ps s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    have hm0 : Differential.mono gs s.1 ≠ 0 := by
      rw [hgsdef, mono_gsOf]
      exact monoV_ne_zero _ _ fun u hu ↦ (hts u hu).1
    have hmd : (Differential.mono gs s.1)′ =
        eval₂ ι x (derivative (toPoly (qcomb ps s.1))) * Differential.mono gs s.1 := by
      rw [Differential.XP.mono_deriv' gs s.1 hgs2, hgsdef, hlin]
    unfold decT at hb'
    split_ifs at hb' with hz
    · -- the monomial is a constant
      have hz' : derivative (toPoly (qcomb ps s.1)) = 0 := by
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
      rwa [← mul_assoc, inv_mul_cancel₀ hm0, one_mul] at h3
    · obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
      split_ifs at hb' with hda
      obtain rfl := Option.some.inj hb'
      have key := Tower.decideExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E) (fun _ ↦ rfl)
        (qcomb ps s.1) hda hC hconst ι x (Differential.mono gs s.1) hιc hx hmd hm0 (ns.map ρ) hts
        (genT _) (fun _ ↦ NFC.mk fIae [0, 1]) (ME.mul t (ME.atom 1))
      have hv : (ME.mul t (ME.atom 1)).ev (Tower.envE ι x (Differential.mono gs s.1)
          fun _ ↦ NFC.mk fIae [0, 1]) = tvx x ρ ns s := by
        rw [ME.ev, toMEc_val x ρ _ rfl hιg s.2 t ht, tvx, hgsdef, mono_gsOf]
        rfl
      rw [hv] at key
      exact key
  have hinj : ∀ P : (NFC.NF fIae)[X], eval₂ ι x P = 0 → P = 0 := eval₂_x_inj ι hιc x hx
  have hsm : ∀ c c' : List ℤ, sameCh fIae ps c c' = true ↔
      Differential.lin gs c = Differential.lin gs c' := fun c c' ↦ by
    rw [hchar, hchar, sameCh, CPoly.isZero_iff, toPoly_sub]
    constructor
    · intro h1
      rw [sub_eq_zero.mp h1]
    · intro h1
      refine sub_eq_zero.mpr (sub_eq_zero.mp (hinj _ ?_))
      rw [eval₂_sub, h1, sub_self]
  subst hgsdef
  have hcoefR : ∀ s ∈ l', UE.val x ρ s.2 ∈ Differential.XP.RX x := fun s hs ↦ by
    obtain ⟨-, t', ht'⟩ := g1 s hs
    exact toMEc_RX x ρ hκ' s.2 t' ht'
  refine multiRule_spec x ρ ns hgs2 l' g2 (Differential.XP.RX x)
    (fun c hc ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ hc)) hcoefR
    (fun G c1 c2 w hwG hw0 hEG ↦
      Differential.XP.hasElementaryIntegral_term_of_sum' x hx _ hgsP gen G c2 c1 w hwG hw0 hEG)
    (fun c ↦ !isZero (CPoly.deriv (qcomb ps c))) (sameCh fIae ps)
    (fun c c' ↦ !sameCh fIae ps c c')
    (fun s _ hnz h0 ↦ by
      rw [hchar] at h0
      have h1 := (CPoly.isZero_iff _).mpr (hinj _ h0)
      simp [h1] at hnz)
    (fun s _ t _ h1 ↦ (hsm _ _).mp h1)
    (fun s _ t _ h1 h2 ↦ by
      simp [(hsm _ _).mpr h2] at h1)
    (decT fIae ps) hT (uncPM fIae ps) ?_ e hvale hrule hEI
  -- the parametric rule with several parameters
  intro s hs R hRl hu hs0 K hK hE
  unfold uncPM at hu
  split at hu
  · rename_i a ha
    obtain ⟨u, hus, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨hu0, hua⟩ := frK_val fIae x ρ ι hιg hinj s.2 u hus
    obtain ⟨hD0, hA0, hlen, hsum⟩ := frAcc_spec fIae x ρ ι hιg hinj (UE.val x ρ s.2) R []
      (u.1, [], u.2) a hu0 hua.symm rfl (fun K ↦ by simp [Differential.XB.sumKA]) ha
    simp only [List.nil_append] at hlen hsum
    simp only [Bool.not_eq_true'] at hu
    have hKR : ∀ u ∈ R, K u ∈ Differential.XP.RX x := fun u hu ↦
      Subfield.subset_closure (Set.mem_insert_of_mem _ (hK u hu))
    obtain ⟨E', iF, iD, iC, ψ, hψd, y, hy, heq⟩ :=
      Differential.XB.exists_rde_of_sum_poly x hx _ hgsP gen
        [(s.1, UE.val x ρ s.2 + (R.map fun u ↦ K u * UE.val x ρ u.2).sum)]
        (fun p hp ↦ by
          rw [List.mem_singleton.mp hp]
          refine add_mem (hcoefR s hs) (list_sum_mem fun z hz ↦ ?_)
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
          exact mul_mem (hKR u hu) (hcoefR u (hRl u hu)))
        (List.nodup_singleton _) (s.1, UE.val x ρ s.2 + (R.map fun u ↦ K u * UE.val x ρ u.2).sum)
        (List.mem_singleton_self _) hs0
        (by
          rw [List.map_singleton, List.sum_singleton, Differential.XP.termVal', mono_gsOf]
          exact hE)
    have hιc' : ∀ r, ((ψ.comp ι) r)′ = 0 := fun r ↦ by
      change (ψ (ι r))′ = 0
      rw [hψd, hιc, map_zero]
    have hx' : (ψ x)′ = 1 := by rw [hψd, hx, map_one]
    have hGn0 : toPoly (CPoly.deriv (qcomb ps s.1)) ≠ 0 := fun h0 ↦ hs0 (by
      rw [hchar, h0, eval₂_zero])
    refine Differential.XB.no_rde_of_prdeM (ψ.comp ι) hιc' (ψ x) hx' _ a.1 a.2.2 a.2.1 hGn0 hD0
      hu (R.map fun u ↦ ψ (K u)) (fun k hk ↦ ?_) (by rw [List.length_map, hlen]) y hy ?_
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hk
      rw [hψd, hK u hu, map_zero]
    · have h1 : ψ (Differential.lin (gsOf x ρ ns) s.1) =
          eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv (qcomb ps s.1))) := by
        rw [hchar, Polynomial.hom_eval₂]
      have h2 : ψ (UE.val x ρ s.2 + (R.map fun u ↦ K u * UE.val x ρ u.2).sum) =
          eval₂ (ψ.comp ι) (ψ x) (toPoly a.1) / eval₂ (ψ.comp ι) (ψ x) (toPoly a.2.2) +
            Differential.XB.sumKA (ψ.comp ι) (ψ x) a.2.2 (R.map fun u ↦ ψ (K u)) a.2.1 := by
        rw [← hsum K, ← hA0, map_add, map_div₀, Polynomial.hom_eval₂, Polynomial.hom_eval₂,
          sumKA_map fIae ψ ι x, List.map_map, Function.comp_def]
      rw [← h1, ← h2]
      exact heq
  · cases hu

theorem xpMulti_ok : UOK xpMulti :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    xpMulti_spec e₀ ans h hC hconst x ρ hx hR hG

/-- **Sines and cosines of several polynomial arguments beside exponentials of polynomials, a
class of three or more terms with unrelated coefficients**: an answer of `tDecideXPM` is the
decision (*not elementary*), in every differential field generated over its constants by `x`,
the values `S j`, `C j` of the sines and the cosines of the arguments and the values of the
other nodes. -/
theorem tDecideXPM_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideXPM bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXPM at h
  split_ifs at h
  exact runTrigN_spec xpMulti xpMulti_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

/-- **The same without sine and cosine** (`xpMultiR`). -/
theorem xpMultiR_spec (e : UE) (ans : Bool) (h : xpMultiR e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xpMultiR at h
  split_ifs at h
  exact runReal_spec xpMulti xpMulti_ok e ans h hC x ρ hx hR hG

end Spec2

theorem tDecideXPM_tok : TOK tDecideXPM :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideXPM_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
