import RischTragerBronstein.Mixed.ExpSumClassK
import RischTragerBronstein.Mixed.UnifiedPairCore

/-!
# A class of several terms of one character that are not elementary: the answer from the
decisions of the terms, for any base

`pairFind` answers for a class with two terms that are not elementary and asks every other
class-mate to be elementary. `classFind` is `pairFind` followed by the reduction of a class of
any size on one or two *pivots*:

* one pivot `s` that is decided *not elementary*, or two pivots `s`, `t` for which the test
  `unc s t` of the base excludes `(a_s + K a_t) m_s` elementary for every constant `K`;
* every other class-mate `u` is elementary, or `(a_u − c a_s) m_u` is elementary, or
  `(a_u − c a_t) m_u` is elementary, for a constant `c ∈ ℚ(i)` proposed by `cand` (checked by
  the decision of that term).

The class is then `(W a_s + W' a_t) m_s` up to an elementary term, with the constants
`W = 1 + ∑ c_u m_u/m_s` (the class-mates reduced on `s`) and `W'`: it is not elementary when
`W ≠ 0`. The answer is `some none` (no hypothesis) when no class-mate is reduced on `s`
(`W = 1`), and `some (some W)` otherwise: *not elementary* when the expression `W` does not
vanish. When the exponents of the monomials in `W` differ pairwise by nonzero constants of
`ℚ(i)` — the gate `lwOK`, through `cand` — the hypothesis holds for the functions by the
Lindemann–Weierstrass theorem (`1 + ∑ c_u e^{h_u} ≠ 0` for distinct nonzero algebraic `h_u`).

* `Uni.Finder`, `Uni.FindOK`: the interface of `pairFind` and its correctness statement
  (`pairFind_ok`), so that the deciders over the three bases are stated once for any finder;
* `Uni.classFind`, **`Uni.classFind_ok`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- The interface of `pairFind`: the tests of the characters (`nz`, `same`, `diff`), the
decision of a term, the constants proposed for a pair, the test "no constant makes the pair
elementary", the nodes, the terms. -/
abbrev Finder : Type := (List ℤ → Bool) → (List ℤ → List ℤ → Bool) → (List ℤ → List ℤ → Bool) →
  (XT → Option Bool) → (XT → XT → List (ℚ × ℚ)) → (XT → XT → Bool) → List UE → List XT →
  Option (Option UE)

/-- **A finder is correct**: the statement of `pairFind_spec`. -/
def FindOK (F : Finder) : Prop :=
  ∀ (E : Type) [Field E] [Differential E] [CharZero E] (x : E) (ρ : UE → E) (ns : List UE),
    (∀ N ∈ ns, UE.val x ρ N = ρ N) → (ρ UT.kap)′ = 0 →
    (∀ g ∈ gsOf x ρ ns, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1) →
    ∀ (l' : List XT), (l'.map Prod.fst).Nodup →
    ∀ (S : Subfield E), (∀ c : E, c′ = 0 → c ∈ S) → (∀ s ∈ l', UE.val x ρ s.2 ∈ S) →
    (∀ G : List (List ℤ × E),
      (G.map fun p ↦ Differential.lin (gsOf x ρ ns) p.1).Nodup → (∀ g ∈ G, g.2 ∈ S) →
      ∀ w ∈ G, Differential.lin (gsOf x ρ ns) w.1 ≠ 0 →
      HasElementaryIntegral ((G.map (Differential.XP.termVal' (gsOf x ρ ns))).sum) →
        HasElementaryIntegral (Differential.XP.termVal' (gsOf x ρ ns) w)) →
    ∀ (nz : List ℤ → Bool) (same diff : List ℤ → List ℤ → Bool),
    (∀ s ∈ l', nz s.1 = true → Differential.lin (gsOf x ρ ns) s.1 ≠ 0) →
    (∀ s ∈ l', ∀ t ∈ l', same t.1 s.1 = true →
      Differential.lin (gsOf x ρ ns) t.1 = Differential.lin (gsOf x ρ ns) s.1) →
    (∀ s ∈ l', ∀ t ∈ l', diff t.1 s.1 = true →
      Differential.lin (gsOf x ρ ns) t.1 ≠ Differential.lin (gsOf x ρ ns) s.1) →
    ∀ (dT : XT → Option Bool),
    (∀ (s : XT) (b' : Bool), dT s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true)) →
    ∀ (cand : XT → XT → List (ℚ × ℚ)) (unc : XT → XT → Bool),
    (∀ s ∈ l', ∀ t ∈ l', unc s t = true →
      Differential.lin (gsOf x ρ ns) s.1 ≠ 0 → ∀ K : E, K′ = 0 →
      ¬ HasElementaryIntegral
        ((UE.val x ρ s.2 + K * UE.val x ρ t.2) * monoV (ns.map ρ) s.1)) →
    ∀ (e : UE), UE.val x ρ e = (l'.map (tvx x ρ ns)).sum → ∀ (r : Option UE),
    F nz same diff dT cand unc ns l' = some r →
    (∀ w, r = some w → UE.val x ρ w ≠ 0) → ¬ HasElementaryIntegral (UE.val x ρ e)

theorem pairFind_ok : FindOK pairFind :=
  fun _ _ _ _ x ρ ns hnsv hκ' hgs2 l' g2 S hS hcoef split nz same diff hnz hsame hdiff dT hT
    cand unc hunc e hvale r h hw ↦
    pairFind_spec x ρ ns hnsv hκ' hgs2 l' g2 S hS hcoef split nz same diff hnz hsame hdiff dT hT
      cand unc hunc e hvale r h hw

/-- A constant `c` of `cand u s` with `(a_u − c a_s) m_u` decided elementary. -/
def redOne (dT : XT → Option Bool) (cand : XT → XT → List (ℚ × ℚ)) (s u : XT) :
    Option (ℚ × ℚ) :=
  (cand u s).find? fun pq ↦
    dT (u.1, .add u.2 (.neg (.mul (cstU pq.1 pq.2) s.2))) == some true

/-- The part of a term `u` in the constant `W` of the pivot `s` (`t`: the second pivot):
`none` — the term is not reduced; `some none` — it has no part in `W` (another character, the
second pivot, elementary, or reduced on `t`); `some (some z)` — `z = 1` for `s` itself,
`z = c m_u/m_s` when `(a_u − c a_s) m_u` is elementary. -/
def clsInfo (same diff : List ℤ → List ℤ → Bool) (dT : XT → Option Bool)
    (cand : XT → XT → List (ℚ × ℚ)) (ns : List UE) (s : XT) (t : Option XT)
    (ud : XT × Option Bool) : Option (Option UE) :=
  if ud.1.1 = s.1 then some (some (.cst 1))
  else if t.any (fun t ↦ decide (ud.1.1 = t.1)) || ud.2 == some true || diff ud.1.1 s.1 then
    some none
  else if same ud.1.1 s.1 then
    if t.any (fun t ↦ (redOne dT cand t ud.1).isSome) then some none
    else (redOne dT cand s ud.1).map fun pq ↦
      some (.mul (cstU pq.1 pq.2) (.mul (monoU ns ud.1.1) (.inv (monoU ns s.1))))
  else none

/-- The sum of a list of expressions. -/
def sumU : List UE → UE
  | [] => .cst 0
  | z :: zs => zs.foldl .add z

/-- `List.mapM` in `Option`, stopping at the first failure. -/
def mapO {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: l =>
    match f a with
    | none => none
    | some b => (mapO f l).map (b :: ·)

lemma mapO_spec {α β : Type} (f : α → Option β) : ∀ (l : List α) (bs : List β),
    mapO f l = some bs → l.map f = bs.map some
  | [], bs, h => by
    obtain rfl := Option.some.inj h
    rfl
  | a :: l, bs, h => by
    unfold mapO at h
    split at h
    · cases h
    · rename_i b hb
      obtain ⟨bs', hbs', rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.map_cons, List.map_cons, hb, mapO_spec f l bs' hbs']

/-- The exponents of the monomials of `W` differ pairwise by nonzero constants (through
`cand`, which proposes a constant only then). -/
def lwOK (cand : XT → XT → List (ℚ × ℚ)) (ds : List (XT × Option Bool))
    (is : List (Option UE)) : Bool :=
  let J := (ds.zip is).filterMap fun r ↦
    match r.2 with
    | some _ => some r.1.1
    | none => none
  J.all fun u ↦ J.all fun u' ↦
    decide (u.1 = u'.1) || !(cand u u').isEmpty || !(cand u' u).isEmpty

/-- The constant `W` as an expression; `none` when it is a positive integer. -/
def clsOut (zs : List UE) : Option UE :=
  if zs.all (fun z ↦ decide (z = .cst 1)) && !zs.isEmpty then none else some (sumU zs)

/-- The answer for the pivots `st`. -/
def clsRule (same diff : List ℤ → List ℤ → Bool) (dT : XT → Option Bool)
    (cand : XT → XT → List (ℚ × ℚ)) (ns : List UE) (ds : List (XT × Option Bool))
    (st : XT × Option XT) : Option (Option UE) :=
  match mapO (clsInfo same diff dT cand ns st.1 st.2) ds with
  | some is => if lwOK cand ds is then some (clsOut (is.filterMap id)) else none
  | none => none

/-- The pairs of pivots: two terms `s`, `t` of one non-zero character with `unc s t`. -/
def clsCands2 (nz : List ℤ → Bool) (same : List ℤ → List ℤ → Bool) (unc : XT → XT → Bool)
    (ds : List (XT × Option Bool)) : List (XT × Option XT) :=
  ds.flatMap fun sd ↦
    if nz sd.1.1 then
      ds.filterMap fun td ↦
        if !decide (td.1.1 = sd.1.1) && same td.1.1 sd.1.1 && unc sd.1 td.1 then
          some (sd.1, some td.1)
        else none
    else []

/-- The single pivots: a term of non-zero character that is decided not elementary. -/
def clsCands1 (nz : List ℤ → Bool) (ds : List (XT × Option Bool)) : List (XT × Option XT) :=
  ds.filterMap fun sd ↦ if nz sd.1.1 && sd.2 == some false then some (sd.1, none) else none

/-- The first answer without hypothesis, otherwise the first answer. -/
def pickU {α : Type} (f : α → Option (Option UE)) : List α → Option UE → Option (Option UE)
  | [], best => best.map some
  | a :: l, best =>
    match f a with
    | some none => some none
    | some (some w) => pickU f l (some (best.getD w))
    | none => pickU f l best

/-- **The answer for a class of terms of one character**: `pairFind`, then the reduction on
one or two pivots. -/
def classFind : Finder := fun nz same diff dT cand unc ns l ↦
  if l.any fun s ↦ l.any fun t ↦ !decide (t.1 = s.1) && nz s.1 && same t.1 s.1 then
    if pairU nz same diff unc (l.map fun s ↦ (s, dT s)) then some none
    else
      match pairK nz same diff dT cand ns (l.map fun s ↦ (s, dT s)) with
      | some w => some (some w)
      | none =>
        match pickU (clsRule same diff dT cand ns (l.map fun s ↦ (s, dT s)))
          ((clsCands2 nz same unc (l.map fun s ↦ (s, dT s))).take 12) none with
        | some r => some r
        | none => (clsCands1 nz (l.map fun s ↦ (s, dT s))).findSome?
            (clsRule same diff dT cand ns (l.map fun s ↦ (s, dT s)))
  else none

lemma pickU_spec {α : Type} (f : α → Option (Option UE)) : ∀ (l : List α) (best : Option UE)
    (r : Option UE), pickU f l best = some r →
    (∃ a ∈ l, f a = some r) ∨ ∃ w, best = some w ∧ r = some w
  | [], best, r, h => by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Or.inr ⟨w, hw, rfl⟩
  | a :: l, best, r, h => by
    unfold pickU at h
    split at h
    · rename_i hf
      obtain rfl := Option.some.inj h
      exact Or.inl ⟨a, List.mem_cons_self .., hf⟩
    · rename_i w hf
      rcases pickU_spec f l _ r h with ⟨a', ha', hfa'⟩ | ⟨w', hw', rfl⟩
      · exact Or.inl ⟨a', List.mem_cons_of_mem _ ha', hfa'⟩
      · cases best with
        | none =>
          obtain rfl : w = w' := Option.some.inj hw'
          exact Or.inl ⟨a, List.mem_cons_self .., hf⟩
        | some b =>
          obtain rfl : b = w' := Option.some.inj hw'
          exact Or.inr ⟨b, rfl, rfl⟩
    · rcases pickU_spec f l _ r h with ⟨a', ha', hfa'⟩ | h1
      · exact Or.inl ⟨a', List.mem_cons_of_mem _ ha', hfa'⟩
      · exact Or.inr h1

section Val

variable {E : Type*} [Field E]

lemma foldl_add_val (x : E) (ρ : UE → E) : ∀ (zs : List UE) (z : UE),
    UE.val x ρ (zs.foldl .add z) = UE.val x ρ z + (zs.map (UE.val x ρ)).sum
  | [], z => by simp
  | a :: zs, z => by
    rw [List.foldl_cons, foldl_add_val x ρ zs, List.map_cons, List.sum_cons]
    simp only [UE.val]
    ring

lemma sumU_val (x : E) (ρ : UE → E) : ∀ zs : List UE,
    UE.val x ρ (sumU zs) = (zs.map (UE.val x ρ)).sum
  | [] => by simp [sumU, UE.val]
  | z :: zs => by rw [sumU, foldl_add_val, List.map_cons, List.sum_cons]

lemma sum_filter_map' {α β : Type*} (f : α → β) (P : β → Bool) (g : β → E) : ∀ l : List α,
    (((l.map f).filter P).map g).sum = ((l.filter fun a ↦ P (f a)).map fun a ↦ g (f a)).sum
  | [] => by simp
  | a :: l => by
    have ih := sum_filter_map' f P g l
    by_cases h : P (f a) = true
    · simp [h, ih]
    · simp [h, ih]

lemma sum_filter_of_zero {α : Type*} (q : α → Bool) (g : α → E) : ∀ l : List α,
    (∀ a ∈ l, q a = false → g a = 0) → ((l.filter q).map g).sum = (l.map g).sum
  | [], _ => by simp
  | a :: l, h => by
    have ih := sum_filter_of_zero q g l fun a' ha' ↦ h a' (List.mem_cons_of_mem _ ha')
    by_cases hq : q a = true
    · rw [List.filter_cons_of_pos hq, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        ih]
    · rw [List.filter_cons_of_neg hq, List.map_cons, List.sum_cons, ih,
        h a (List.mem_cons_self ..) (by simpa using hq), zero_add]

/-- The value of the part of a term in `W`. -/
noncomputable def cuI (x : E) (ρ : UE → E) : Option (Option UE) → E
  | some (some z) => UE.val x ρ z
  | _ => 0

lemma sum_filterMap_id (x : E) (ρ : UE → E) : ∀ is : List (Option UE),
    ((is.filterMap id).map (UE.val x ρ)).sum = ((is.map some).map (cuI x ρ)).sum
  | [] => by simp
  | i :: is => by
    have ih := sum_filterMap_id x ρ is
    rcases i with _ | z
    · rw [List.filterMap_cons_none (by rfl), List.map_cons, List.map_cons, List.sum_cons, ih]
      simp [cuI]
    · rw [List.filterMap_cons_some (b := z) (by rfl), List.map_cons, List.map_cons,
        List.map_cons, List.sum_cons, List.sum_cons, ih]
      rfl

lemma sum_all_one [CharZero E] (x : E) (ρ : UE → E) : ∀ zs : List UE,
    (∀ z ∈ zs, z = .cst 1) → (zs.map (UE.val x ρ)).sum = (zs.length : E)
  | [], _ => by simp
  | z :: zs, h => by
    rw [List.map_cons, List.sum_cons, sum_all_one x ρ zs fun z' hz' ↦
      h z' (List.mem_cons_of_mem _ hz'), h z (List.mem_cons_self ..)]
    simp only [UE.val, List.length_cons]
    push_cast
    ring

lemma clsOut_ne [CharZero E] (x : E) (ρ : UE → E) (zs : List UE)
    (hw : ∀ w, clsOut zs = some w → UE.val x ρ w ≠ 0) : (zs.map (UE.val x ρ)).sum ≠ 0 := by
  unfold clsOut at hw
  split_ifs at hw with hc
  · rw [Bool.and_eq_true] at hc
    rw [sum_all_one x ρ _ fun z hz ↦ of_decide_eq_true (List.all_eq_true.mp hc.1 z hz)]
    intro h0
    have h1 : zs.length = 0 := by exact_mod_cast h0
    have h2 := hc.2
    rw [List.length_eq_zero_iff.mp h1] at h2
    simp at h2
  · have h1 := hw _ rfl
    rwa [sumU_val] at h1

end Val

section Spec

variable {E : Type} [Field E] [Differential E] [CharZero E]

lemma redOne_spec (dT : XT → Option Bool) (cand : XT → XT → List (ℚ × ℚ)) (s u : XT)
    (pq : ℚ × ℚ) (h : redOne dT cand s u = some pq) :
    dT (u.1, .add u.2 (.neg (.mul (cstU pq.1 pq.2) s.2))) = some true := by
  have h1 := List.find?_some h
  exact beq_iff_eq.mp h1

set_option maxHeartbeats 6400000 in
-- the class reduced on the pivots, term by term
/-- **`clsRule` is correct**: the class of the pivot `s` (and `t`) is not elementary when the
constant `W` does not vanish. -/
theorem clsRule_spec (x : E) (ρ : UE → E) (ns : List UE)
    (hnsv : ∀ N ∈ ns, UE.val x ρ N = ρ N) (hκ' : (ρ UT.kap)′ = 0)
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
    (cand : XT → XT → List (ℚ × ℚ))
    (e : UE) (hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum)
    (s : XT) (hs : s ∈ l') (hs0 : Differential.lin (gsOf x ρ ns) s.1 ≠ 0) (t : Option XT)
    (ht : ∀ t', t = some t' → t' ∈ l' ∧ same t'.1 s.1 = true ∧ ∀ K : E, K′ = 0 →
      ¬ HasElementaryIntegral
        ((UE.val x ρ s.2 + K * UE.val x ρ t'.2) * monoV (ns.map ρ) s.1))
    (ht0 : t = none → dT s = some false) (r : Option UE)
    (h : clsRule same diff dT cand ns (l'.map fun s ↦ (s, dT s)) (s, t) = some r)
    (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  obtain ⟨gs, hgsdef⟩ : ∃ gs : List (E × E), gs = gsOf x ρ ns := ⟨_, rfl⟩
  rw [← hgsdef] at hgs2 split hsame hdiff hs0
  have hmg : ∀ v : List ℤ, Differential.mono gs v = monoV (ns.map ρ) v := fun v ↦ by
    rw [hgsdef, mono_gsOf]
  have hm0 : ∀ v : List ℤ, Differential.mono gs v ≠ 0 := fun v ↦
    Differential.XP.mono_ne_zero' gs v fun g hg ↦ (hgs2 g hg).1
  have hmu : ∀ v : List ℤ, UE.val x ρ (monoU ns v) = Differential.mono gs v := fun v ↦ by
    rw [monoU_val x ρ ns v hnsv, hmg]
  have htvx : ∀ u : XT, tvx x ρ ns u = UE.val x ρ u.2 * Differential.mono gs u.1 := fun u ↦ by
    rw [tvx, hmg]
  have hratio : ∀ v v' : List ℤ, Differential.lin gs v = Differential.lin gs v' →
      (Differential.mono gs v / Differential.mono gs v')′ = 0 := fun v v' hv ↦ by
    rw [Derivation.leibniz_div, Differential.XP.mono_deriv' gs _ hgs2,
      Differential.XP.mono_deriv' gs _ hgs2, hv]
    simp only [smul_eq_mul]
    ring
  have hcst : ∀ pq : ℚ × ℚ, (UE.val x ρ (cstU pq.1 pq.2))′ = 0 := fun pq ↦ by
    change (((pq.1 : ℚ) : E) + ((pq.2 : ℚ) : E) * ρ UT.kap)′ = 0
    rw [map_add, Derivation.leibniz, hκ', Differential.deriv_ratCast_L,
      Differential.deriv_ratCast_L]
    simp
  have h0E : HasElementaryIntegral (0 : E) := by
    simpa using hasElementaryIntegral_of_deriv (0 : E)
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
    refine List.map_congr_left fun s _ ↦ ?_
    rw [htvx]
    rfl
  have hinj : ∀ u ∈ l', ∀ u' ∈ l', u.1 = u'.1 → u = u' := fun u hu u' hu' h1 ↦
    List.inj_on_of_nodup_map g2 hu hu' h1
  -- the parts of the terms
  obtain ⟨info, hinfodef⟩ : ∃ info : XT → Option (Option UE),
      info = fun u ↦ clsInfo same diff dT cand ns s t (u, dT u) := ⟨_, rfl⟩
  have hismap : (l'.map fun s ↦ (s, dT s)).map (clsInfo same diff dT cand ns s t) =
      l'.map info := by
    rw [List.map_map, hinfodef]
    rfl
  unfold clsRule at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i is his
  have his' : l'.map info = is.map some := by
    rw [← hismap]
    exact mapO_spec _ _ _ his
  split_ifs at h with hg
  have hall : ∀ u ∈ l', ∃ i, info u = some i := fun u hu ↦ by
    have h1 : info u ∈ is.map some := by
      rw [← his']
      exact List.mem_map_of_mem hu
    obtain ⟨i, -, hi⟩ := List.mem_map.mp h1
    exact ⟨i, hi.symm⟩
  obtain ⟨b, hbdef⟩ : ∃ b : E, b = match t with
      | some t' => UE.val x ρ t'.2
      | none => 0 := ⟨_, rfl⟩
  obtain ⟨Cv, hCvdef⟩ : ∃ Cv : List ℤ → E, Cv = fun v ↦
      match l'.find? (fun u ↦ decide (u.1 = v)) with
      | some u => cuI x ρ (info u)
      | none => 0 := ⟨_, rfl⟩
  have hCv : ∀ u ∈ l', Cv u.1 = cuI x ρ (info u) := fun u hu ↦ by
    rw [hCvdef]
    simp only
    cases hf : l'.find? (fun u' ↦ decide (u'.1 = u.1)) with
    | none =>
      have h1 := List.find?_eq_none.mp hf u hu
      simp at h1
    | some u' =>
      have h1 := List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      rw [hinj u' h2 u hu (of_decide_eq_true h1)]
  -- a term of the class
  have hcase : ∀ u ∈ l', Differential.lin gs u.1 = Differential.lin gs s.1 →
      (cuI x ρ (info u))′ = 0 ∧ ∃ d : E, d′ = 0 ∧ HasElementaryIntegral
        (UE.val x ρ u.2 * Differential.mono gs u.1 -
          (cuI x ρ (info u) * UE.val x ρ s.2 + d * b) * Differential.mono gs s.1) := by
    intro u hu hlin
    obtain ⟨i, hi⟩ := hall u hu
    rw [hi]
    rw [hinfodef] at hi
    simp only at hi
    unfold clsInfo at hi
    simp only at hi
    split_ifs at hi with h1 h2 h3 h4
    · -- the pivot itself
      obtain rfl := Option.some.inj hi
      obtain rfl := hinj u hu s hs h1
      have hv1 : cuI x ρ (some (some (UE.cst 1))) = ((1 : ℚ) : E) := rfl
      rw [hv1]
      refine ⟨Differential.deriv_ratCast_L _, 0, map_zero _, ?_⟩
      have h5 : UE.val x ρ u.2 * Differential.mono gs u.1 -
          (((1 : ℚ) : E) * UE.val x ρ u.2 + 0 * b) * Differential.mono gs u.1 = 0 := by
        push_cast
        ring
      rw [h5]
      exact h0E
    · obtain rfl := Option.some.inj hi
      have hv0 : cuI x ρ (some none) = 0 := rfl
      rw [hv0]
      refine ⟨map_zero _, ?_⟩
      simp only [Bool.or_eq_true, beq_iff_eq] at h2
      rcases h2 with (h2 | h2) | h2
      · -- the second pivot
        rcases t with _ | t'
        · simp at h2
        · simp only [Option.any_some, decide_eq_true_eq] at h2
          obtain ⟨ht'm, -, -⟩ := ht t' rfl
          obtain rfl := hinj u hu t' ht'm h2
          refine ⟨Differential.mono gs u.1 / Differential.mono gs s.1, hratio _ _ hlin, ?_⟩
          have h5 : UE.val x ρ u.2 * Differential.mono gs u.1 -
              (0 * UE.val x ρ s.2 + Differential.mono gs u.1 / Differential.mono gs s.1 * b) *
                Differential.mono gs s.1 = 0 := by
            rw [hbdef]
            have := hm0 s.1
            field_simp
            ring
          rw [h5]
          exact h0E
      · -- elementary
        refine ⟨0, map_zero _, ?_⟩
        have h5 := (hT u true h2).mpr rfl
        rw [htvx] at h5
        simpa using h5
      · exact absurd hlin (hdiff s hs u hu h2)
    · -- reduced on the second pivot
      obtain rfl := Option.some.inj hi
      have hv0 : cuI x ρ (some none) = 0 := rfl
      rw [hv0]
      refine ⟨map_zero _, ?_⟩
      rcases t with _ | t'
      · simp at h4
      · simp only [Option.any_some] at h4
        obtain ⟨pq, hpq⟩ := Option.isSome_iff_exists.mp h4
        have h5 := (hT _ true (redOne_spec dT cand t' u pq hpq)).mpr rfl
        rw [htvx] at h5
        refine ⟨UE.val x ρ (cstU pq.1 pq.2) *
          (Differential.mono gs u.1 / Differential.mono gs s.1),
          by rw [Derivation.leibniz, hcst, hratio _ _ hlin]; simp, ?_⟩
        have h6 : UE.val x ρ u.2 * Differential.mono gs u.1 -
            (0 * UE.val x ρ s.2 + UE.val x ρ (cstU pq.1 pq.2) *
              (Differential.mono gs u.1 / Differential.mono gs s.1) * b) *
              Differential.mono gs s.1 =
            UE.val x ρ (UE.add u.2 (.neg (.mul (cstU pq.1 pq.2) t'.2))) *
              Differential.mono gs u.1 := by
          rw [hbdef]
          simp only [UE.val]
          have := hm0 s.1
          field_simp
          ring
        rw [h6]
        exact h5
    · -- reduced on the pivot
      obtain ⟨pq, hpq, hi⟩ := Option.map_eq_some_iff.mp hi
      obtain rfl := hi
      have h5 := (hT _ true (redOne_spec dT cand s u pq hpq)).mpr rfl
      rw [htvx] at h5
      have hv : cuI x ρ (some (some (UE.mul (cstU pq.1 pq.2)
          (.mul (monoU ns u.1) (.inv (monoU ns s.1)))))) =
          UE.val x ρ (cstU pq.1 pq.2) *
            (Differential.mono gs u.1 / Differential.mono gs s.1) := by
        change UE.val x ρ (cstU pq.1 pq.2) *
          (UE.val x ρ (monoU ns u.1) * (UE.val x ρ (monoU ns s.1))⁻¹) = _
        rw [hmu, hmu, div_eq_mul_inv]
      rw [hv]
      refine ⟨by rw [Derivation.leibniz, hcst, hratio _ _ hlin]; simp, 0, map_zero _, ?_⟩
      have h6 : UE.val x ρ u.2 * Differential.mono gs u.1 -
          (UE.val x ρ (cstU pq.1 pq.2) *
            (Differential.mono gs u.1 / Differential.mono gs s.1) * UE.val x ρ s.2 + 0 * b) *
            Differential.mono gs s.1 =
          UE.val x ρ (UE.add u.2 (.neg (.mul (cstU pq.1 pq.2) s.2))) *
            Differential.mono gs u.1 := by
        simp only [UE.val]
        have := hm0 s.1
        field_simp
        ring
      rw [h6]
      exact h5
  -- a term with a part in `W` is in the class
  have hcls : ∀ u ∈ l', Differential.lin gs u.1 ≠ Differential.lin gs s.1 →
      cuI x ρ (info u) = 0 := by
    intro u hu hlin
    obtain ⟨i, hi⟩ := hall u hu
    rw [hi]
    rw [hinfodef] at hi
    simp only at hi
    unfold clsInfo at hi
    simp only at hi
    split_ifs at hi with h1 h2 h3 h4
    · rw [h1] at hlin
      exact absurd rfl hlin
    · obtain rfl := Option.some.inj hi
      rfl
    · obtain rfl := Option.some.inj hi
      rfl
    · exact absurd (hsame s hs u hu h3) hlin
  obtain ⟨p, hpdef⟩ : ∃ p : List ℤ × E → Bool,
      p = fun q ↦ decide (Differential.lin gs q.1 ≠ Differential.lin gs s.1) := ⟨_, rfl⟩
  have hp : ∀ q, p q = true ↔ Differential.lin gs q.1 ≠ Differential.lin gs s.1 := fun q ↦ by
    rw [hpdef]
    simp
  rw [← hsumT]
  refine Differential.XB.not_hei_class S hS gs hgs2 split T hTS hTnd (s.1, UE.val x ρ s.2)
    (hTm s hs) hs0 b Cv ?_ ?_ p hp ?_
  · intro q hq hlin
    rw [hTdef] at hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    simp only
    rw [hCv u hu]
    exact hcase u hu hlin
  · intro K hK
    simp only
    rcases t with _ | t'
    · rw [hbdef]
      simp only [mul_zero, add_zero]
      intro h1
      rw [← htvx] at h1
      have h2 := (hT s false (ht0 rfl)).mp h1
      cases h2
    · obtain ⟨-, -, h1⟩ := ht t' rfl
      rw [hbdef, hmg]
      exact h1 K hK
  · -- the constant `W`
    have e1 : ((T.filter fun a ↦ !p a).map fun q ↦ Cv q.1).sum = (l'.map fun u ↦
        cuI x ρ (info u)).sum := by
      rw [hTdef, sum_filter_map' (fun s : XT ↦ ((s.1, UE.val x ρ s.2) : List ℤ × E))
        (fun a ↦ !p a) (fun q ↦ Cv q.1) l']
      have e2 : ((l'.filter fun a ↦ !p (a.1, UE.val x ρ a.2)).map fun a ↦ Cv a.1) =
          (l'.filter fun a ↦ !p (a.1, UE.val x ρ a.2)).map fun u ↦ cuI x ρ (info u) :=
        List.map_congr_left fun u hu ↦ hCv u (List.mem_filter.mp hu).1
      rw [e2]
      refine sum_filter_of_zero _ _ l' fun u hu hq ↦ hcls u hu ?_
      have h1 : p (u.1, UE.val x ρ u.2) = true := by simpa using hq
      exact (hp _).mp h1
    have e3 : (l'.map fun u ↦ cuI x ρ (info u)).sum =
        ((is.filterMap id).map (UE.val x ρ)).sum := by
      rw [sum_filterMap_id, ← his', List.map_map]
      rfl
    rw [e1, e3]
    obtain rfl := Option.some.inj h
    exact clsOut_ne x ρ _ hw

set_option maxHeartbeats 3200000 in
-- `pairFind`, then the pivots
/-- **`classFind` is correct**, for any base. -/
theorem classFind_ok : FindOK classFind := by
  intro E _ _ _ x ρ ns hnsv hκ' hgs2 l' g2 S hS hcoef split nz same diff hnz hsame hdiff dT hT
    cand unc hunc e hvale r h hw
  unfold classFind at h
  split_ifs at h with hany hU
  · exact pairFind_spec x ρ ns hnsv hκ' hgs2 l' g2 S hS hcoef split nz same diff hnz hsame hdiff
      dT hT cand unc hunc e hvale r (by unfold pairFind; rw [if_pos hany, if_pos hU]; exact h) hw
  · split at h
    · rename_i w hK
      exact pairFind_spec x ρ ns hnsv hκ' hgs2 l' g2 S hS hcoef split nz same diff hnz hsame
        hdiff dT hT cand unc hunc e hvale r
        (by unfold pairFind; rw [if_pos hany, if_neg hU, hK]; exact h) hw
    · have one : ∀ st ∈ clsCands1 nz (l'.map fun s ↦ (s, dT s)),
          clsRule same diff dT cand ns (l'.map fun s ↦ (s, dT s)) st = some r →
          ¬ HasElementaryIntegral (UE.val x ρ e) := by
        intro st hst hrule
        obtain ⟨sd, hsd, hst⟩ := List.mem_filterMap.mp hst
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsd
        split_ifs at hst with hc
        obtain rfl := Option.some.inj hst
        rw [Bool.and_eq_true] at hc
        exact clsRule_spec x ρ ns hnsv hκ' hgs2 l' g2 S hS hcoef split same diff hsame
          hdiff dT hT cand e hvale s hs (hnz s hs hc.1) none (fun t' ht' ↦ by cases ht')
          (fun _ ↦ beq_iff_eq.mp hc.2) r hrule hw
      have two : ∀ st ∈ clsCands2 nz same unc (l'.map fun s ↦ (s, dT s)),
          clsRule same diff dT cand ns (l'.map fun s ↦ (s, dT s)) st = some r →
          ¬ HasElementaryIntegral (UE.val x ρ e) := by
        intro st hst hrule
        obtain ⟨sd, hsd, hst⟩ := List.mem_flatMap.mp hst
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsd
        split_ifs at hst with hnzs
        · have hs0 := hnz s hs hnzs
          obtain ⟨td, htd, hst⟩ := List.mem_filterMap.mp hst
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp htd
          split_ifs at hst with hc
          obtain rfl := Option.some.inj hst
          simp only [Bool.and_eq_true] at hc
          refine clsRule_spec x ρ ns hnsv hκ' hgs2 l' g2 S hS hcoef split same diff hsame hdiff
            dT hT cand e hvale s hs hs0 (some t) (fun t' ht' ↦ ?_) (fun h0 ↦ by cases h0)
            r hrule hw
          obtain rfl := Option.some.inj ht'
          exact ⟨ht, hc.1.2, hunc s hs t ht hc.2 hs0⟩
        · cases hst
      split at h
      · rename_i r' hpk
        obtain rfl := Option.some.inj h
        rcases pickU_spec _ _ _ _ hpk with ⟨st, hst, hrule⟩ | ⟨w, hw', -⟩
        · exact two st (List.mem_of_mem_take hst) hrule
        · cases hw'
      · obtain ⟨st, hst, hrule⟩ := List.exists_of_findSome?_eq_some h
        exact one st hst hrule

end Spec

end Uni
