import RischTragerBronstein.Mixed.ExpSumBaseExp
import RischTragerBronstein.Mixed.UnifiedExpPolyClass

/-!
# Sums of exponentials over `ℚ(i)(x)(eˣ)`: the decision, both answers

`x cos(eˣ) cos x` read through `exp(i b)` is a sum of four terms `(x/4) exp(± i eˣ ± i x)`: a
Laurent polynomial in the exponentials `exp(i eˣ)`, `exp(i x)` with coefficients in the **base
field** `ℚ(i)(x)(v)`, `v = eˣ`. The field has three levels above `ℚ(i)(x)` and `Tower.decide3`
does not reach it, but the integral splits term by term
(`Differential.XB.hasElementaryIntegral_term_of_sum_expBase`), and one term `a(x, v) exp(q)`,
`q ∈ ℚ(i)[x][v]`, lives in `ℚ(i)(x)(v)(exp q)`, the shape `expArgExp` of `Tower.decide3`, of
which the whole field is an elementary extension.

* `Tower.decide3_expArgExp_exps`, `Tower.decide3_expExp_exps`: the decision of `decide3` of
  the shapes `expArgExp`, `expExp`, taken in the subfield of `x`, `t₁`, `t₂`, is the decision
  in a field with further exponentials of elements of `C(x)(t₁)`;
* `Tower.decideExp_chain`: the same for `decideExp` in the subfield of `x` and `t = exp q(x)`,
  under a chain of exponentials (`ExpChain`): a term `a(x) exp(q(x))` free of the base
  (`x e^{ix}` beside `eˣ`, where `e^{ix}` and `eˣ` are dependent over `ℚ(i)`);
* `Tower.chZero` (`chZero_spec`): the derivative of `q ∈ R(x)[t₁]` is zero, decided on its code;
* `Uni.kappa_span`: `i · s = n · l` with `s`, `l ≠ 0` polynomials in `x`, `v` with rational
  coefficients forces `n = 0` (leading coefficients: a sum of two squares in `ℚ`);
* `Uni.xparB` (`xparB_spec`): the expression as a Laurent polynomial in the exponential nodes
  other than the base, the coefficients expressions in `x`, `i` and the base node;
* **`Uni.xbDecide`** (`xbFor_spec`, `xbDecide_spec`, `xbDecide_ok : UOK xbDecide`): the nodes
  are `i = root(−1, 2)`, one base `v = exp(a₁)`, `a₁ ∈ ℚ[x]` not constant, and exponentials
  `exp(i r)`, `r ∈ ℚ[x, v]`; *elementary* when every term is, *not elementary* when a term that
  is alone with its character is not. A term `c · m` is decided by `termDecA` (the exponent of
  `m` of degree `≥ 1` in `v`: `expArgExp`), `termDecE` (the exponent a polynomial in `x`
  independent of `a₁` over `ℚ(i)`: `expExp`) or `termDecX` (`c` and the exponent free of `v`:
  `decideExp`); a constant monomial by `zDecB` (the coefficient in the field of `x`, `v` and
  one of the exponentials);
* **`Uni.tDecideXB`** (`tDecideXB_spec`, `tDecideXB_tok`): `runTrigN xbDecide` — sines and
  cosines of several arguments in `ℚ[x, eˣ]` (`x cos(eˣ) cos x`, and, after `normDep`,
  `cos(e^{2x}) cos(eˣ) sin x`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace XB

open XP

section CG

variable {L : Type*} [Field L] [Differential L] [CharZero L]

/-- **The terms grouped by character**: a list with pairwise distinct characters and the same
sum; the terms of the same character are added on one of their monomials (they differ by
constant factors). A term alone in its class is kept. -/
lemma exists_class_groups_S (S : Subfield L) (hS : ∀ c : L, c′ = 0 → c ∈ S) (gs : List (L × L))
    (hgs2 : ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1) : ∀ T : List (List ℤ × L),
    (∀ t ∈ T, t.2 ∈ S) → (T.map Prod.fst).Nodup →
    ∃ G : List (List ℤ × L), (G.map fun p ↦ lin gs p.1).Nodup ∧ (∀ g ∈ G, g.2 ∈ S) ∧
      (G.map (termVal' gs)).sum = (T.map (termVal' gs)).sum ∧
      (∀ g ∈ G, ∃ t ∈ T, lin gs g.1 = lin gs t.1) ∧
      ∀ t ∈ T, (∀ t' ∈ T, lin gs t'.1 = lin gs t.1 → t' = t) → t ∈ G
  | [], _, _ => ⟨[], by simp, by simp, rfl, by simp, by simp⟩
  | t :: T, hT, hnd => by
    have hnd' := List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)
    obtain ⟨G', g1, g2, g3, g4, g5⟩ := exists_class_groups_S S hS gs hgs2 T
      (fun t' ht' ↦ hT t' (List.mem_cons_of_mem _ ht')) hnd'.2
    have htT : t ∉ T := fun h ↦ hnd'.1 (List.mem_map_of_mem h)
    by_cases hex : ∃ g ∈ G', lin gs g.1 = lin gs t.1
    · obtain ⟨g, hg, hch⟩ := hex
      obtain ⟨G₁, G₂, rfl⟩ := List.append_of_mem hg
      obtain ⟨K, hK⟩ : ∃ K : L, K = mono gs t.1 / mono gs g.1 := ⟨_, rfl⟩
      have hK' : K′ = 0 := by
        rw [hK]
        exact ratio_const (mono_deriv' gs t.1 hgs2) (by rw [mono_deriv' gs g.1 hgs2, hch])
      have hKm : mono gs t.1 = K * mono gs g.1 := by
        rw [hK]
        have := mono_ne_zero' gs g.1 fun g' hg' ↦ (hgs2 g' hg').1
        field_simp
      refine ⟨G₁ ++ (g.1, g.2 + K * t.2) :: G₂, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [List.map_append, List.map_cons] using g1
      · intro g' hg'
        rcases List.mem_append.mp hg' with h | h
        · exact g2 g' (List.mem_append_left _ h)
        · rcases List.mem_cons.mp h with rfl | h
          · exact add_mem (g2 g hg) (mul_mem (hS _ hK') (hT t (List.mem_cons_self ..)))
          · exact g2 g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
      · rw [List.map_cons, List.sum_cons, ← g3]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, termVal', hKm]
        ring
      · intro g' hg'
        have h1 : ∃ t' ∈ T, lin gs g'.1 = lin gs t'.1 := by
          rcases List.mem_append.mp hg' with h | h
          · exact g4 g' (List.mem_append_left _ h)
          · rcases List.mem_cons.mp h with rfl | h
            · exact g4 g hg
            · exact g4 g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
        obtain ⟨t', ht', hc⟩ := h1
        exact ⟨t', List.mem_cons_of_mem _ ht', hc⟩
      · intro t₀ ht₀ huniq
        have hne : lin gs t.1 ≠ lin gs t₀.1 ∨ t = t₀ := by
          by_cases hc : lin gs t.1 = lin gs t₀.1
          · exact Or.inr (huniq t (List.mem_cons_self ..) hc)
          · exact Or.inl hc
        rcases List.mem_cons.mp ht₀ with rfl | ht₀'
        · exfalso
          obtain ⟨t', ht', hc⟩ := g4 g hg
          have := huniq t' (List.mem_cons_of_mem _ ht') (by rw [← hc, hch])
          exact htT (this ▸ ht')
        · have hmem := g5 t₀ ht₀' fun t' ht' hc ↦ huniq t' (List.mem_cons_of_mem _ ht') hc
          have hneq : t ≠ t₀ := fun h ↦ htT (h ▸ ht₀')
          have hch' : lin gs t.1 ≠ lin gs t₀.1 := hne.resolve_right hneq
          rcases List.mem_append.mp hmem with h | h
          · exact List.mem_append_left _ h
          · rcases List.mem_cons.mp h with rfl | h
            · exact absurd hch.symm hch'
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · refine ⟨t :: G', ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons]
        refine List.nodup_cons.mpr ⟨fun hm ↦ hex ?_, g1⟩
        obtain ⟨g, hg, hc⟩ := List.mem_map.mp hm
        exact ⟨g, hg, hc⟩
      · intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | h
        · exact hT _ (List.mem_cons_self ..)
        · exact g2 g' h
      · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, g3]
      · intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | h
        · exact ⟨_, List.mem_cons_self .., rfl⟩
        · obtain ⟨t', ht', hc⟩ := g4 g' h
          exact ⟨t', List.mem_cons_of_mem _ ht', hc⟩
      · intro t₀ ht₀ huniq
        rcases List.mem_cons.mp ht₀ with rfl | ht₀'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _
            (g5 t₀ ht₀' fun t' ht' hc ↦ huniq t' (List.mem_cons_of_mem _ ht') hc)

end CG

end XB

end Differential

namespace Tower

open CPoly GenAnti

variable {R : Type} [Field R] [DecidableEq R] [CharZero R] [Differential R]
variable [HasNatTest R] [HasRatRoots R]

/-- **A chain of exponentials** over the field of `x` and `t`: each element is not zero and
its logarithmic derivative is the derivative of an element of the field generated by `x`, `t`
and the elements after it. -/
def ExpChain (Kc : Type*) {E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential E]
    (x t : E) : List E → Prop
  | [] => True
  | u :: us => ExpChain Kc x t us ∧ u ≠ 0 ∧
      ∃ d ∈ adjoin Kc (({x, t} : Set E) ∪ {w | w ∈ us}), u′ = d′ * u

set_option maxHeartbeats 3200000 in
-- instances on a subfield
/-- **One exponential of a polynomial under a chain of exponentials.** The field is generated
over its constants by `x`, `t = exp a(x)` and a chain of exponentials (`ExpChain`): the decision
of `decideExp`, taken in the subfield of `x` and `t`, is the decision in the field. -/
theorem decideExp_chain {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (h0 : ∀ r : R, r′ = 0) (a : CPoly R) (ha : trim (deriv a) ≠ [])
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (ι : R →+* E) (x t : E) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (ht : t′ = eval₂ ι x (derivative (toPoly a)) * t) (h₁ : t ≠ 0)
    (ts : List E) (hts : ExpChain Kc x t ts)
    (gen : ∀ z : E, z ∈ adjoin Kc (({x, t} : Set E) ∪ {u | u ∈ ts}))
    (cs : ℕ → R) (e : ME) :
    HasElementaryIntegral (e.ev (envE ι x t cs)) ↔ decideExp a cs e = true := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set E, S = ({x, t} : Set E) := ⟨_, rfl⟩
  rw [← hS] at gen
  obtain ⟨N, hN⟩ : ∃ N : IntermediateField Kc E, N = adjoin Kc S := ⟨_, rfl⟩
  have hxN : x ∈ N := by
    rw [hN, hS]; exact subset_adjoin Kc _ (Or.inl rfl)
  have htN : t ∈ N := by
    rw [hN, hS]; exact subset_adjoin Kc _ (Or.inr rfl)
  have hιN : ∀ r, ι r ∈ N := fun r ↦ by
    obtain ⟨k, hk⟩ := hconst _ (hι r)
    rw [← hk]
    exact N.algebraMap_mem k
  have hevN : ∀ P : R[X], eval₂ ι x P ∈ N := fun P ↦ by
    rw [eval₂_eq_sum_range]
    exact sum_mem fun i _ ↦ mul_mem (hιN _) (pow_mem hxN i)
  have hNc : DerivClosed N := by
    have h := (derivClosed_bot (F := Kc) (K := E)).adjoin_set S (by
      intro w hw
      refine (le_sup_right : adjoin Kc S ≤ ⊥ ⊔ adjoin Kc S) ?_
      rw [← hN]
      rw [hS] at hw
      rcases hw with h | h
      · rw [show w = x from h, hx]
        exact one_mem _
      · rw [show w = t from h, ht]
        exact mul_mem (hevN _) htN)
    rwa [bot_sup_eq, ← hN] at h
  letI : Differential N := differentialOfDerivClosed hNc
  haveI : DifferentialAlgebra N E := differentialAlgebra_of_derivClosed hNc
  haveI : DifferentialAlgebra Kc N := ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := E) k)⟩
  haveI : CharZero N := charZero_of_injective_algebraMap (algebraMap Kc N).injective
  obtain ⟨ιN, hιNd⟩ : ∃ ιN : R →+* N, ∀ r, ((ιN r : N) : E) = ι r :=
    ⟨ι.codRestrict N hιN, fun _ ↦ rfl⟩
  obtain ⟨xN, hxNd⟩ : ∃ x' : N, (x' : E) = x := ⟨⟨x, hxN⟩, rfl⟩
  obtain ⟨tN, htNd⟩ : ∃ u : N, (u : E) = t := ⟨⟨t, htN⟩, rfl⟩
  have hev : ∀ P : R[X], ((eval₂ ιN xN P : N) : E) = eval₂ ι x P := fun P ↦ by
    have h := Polynomial.hom_eval₂ P ιN (algebraMap N E) xN
    have hcomp : (algebraMap N E).comp ιN = ι := RingHom.ext fun r ↦ hιNd r
    rw [hcomp] at h
    rw [← hxNd]
    exact h
  have hgenN : ∀ z : N, z ∈ Subfield.closure (({xN, tN} : Set N) ∪ {c : N | c′ = 0}) := by
    intro z
    have himg : N.val '' ({xN, tN} : Set N) = S := by
      rw [hS, Set.image_insert_eq, Set.image_singleton]
      show ({(xN : E), (tN : E)} : Set E) = _
      rw [hxNd, htNd]
    have hz : (z : E) ∈ (adjoin Kc ({xN, tN} : Set N)).map N.val := by
      rw [adjoin_map, himg, ← hN]
      exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    obtain rfl : w = z := Subtype.ext hwz
    have hw' : w ∈ Subfield.closure
        (Set.range (algebraMap Kc N) ∪ ({xN, tN} : Set N)) := hw
    refine Subfield.closure_le.mpr ?_ hw'
    rintro y (⟨k, rfl⟩ | hy)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc N k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl hy)
  have key := decideExp_spec (L := N) h0 a ha ιN xN tN
    (fun r ↦ Subtype.ext (by
      show ((ιN r : N) : E)′ = 0
      rw [hιNd]
      exact hι r))
    (Subtype.ext (by
      show ((xN : N) : E)′ = 1
      rw [hxNd, hx]))
    (Subtype.ext (by
      show ((tN : N) : E)′ = ((eval₂ ιN xN (derivative (toPoly a)) : N) : E) * ((tN : N) : E)
      rw [hev, htNd]
      exact ht))
    (fun h ↦ h₁ (by rw [← htNd, h]; rfl))
    hgenN cs e
  have hval : ((e.ev (envE ιN xN tN cs) : N) : E) = e.ev (envE ι x t cs) := by
    have h := ME.map_ev (algebraMap N E) (envE ιN xN tN cs) e
    have henv : (fun i ↦ algebraMap N E (envE ιN xN tN cs i)) = envE ι x t cs := by
      funext i
      match i with
      | 0 => exact hxNd
      | 1 => exact htNd
      | n + 2 => exact hιNd _
    rw [henv] at h
    exact h
  rw [← key, ← hval]
  -- `E` is `N` with the exponentials `u ∈ ts` adjoined
  have hle : ∀ us : List E, adjoin Kc (S ∪ {u | u ∈ us}) ≤
      (adjoin N ({u | u ∈ us} : Set E)).restrictScalars Kc := by
    intro us
    rw [adjoin_le_iff]
    rintro w (hw | hw)
    · have hwN : w ∈ N := by rw [hN]; exact subset_adjoin Kc _ hw
      exact (adjoin N ({u | u ∈ us} : Set E)).algebraMap_mem ⟨w, hwN⟩
    · exact subset_adjoin N _ hw
  have htow : ∀ us : List E, ExpChain Kc x t us →
      IsElementaryTower (adjoin N ({u | u ∈ us} : Set E)) := by
    intro us
    induction us with
    | nil =>
      intro _
      have h : ({u | u ∈ ([] : List E)} : Set E) = ∅ := by
        ext v; simp
      rw [h, adjoin_empty]
      exact IsElementaryTower.base
    | cons u us ih =>
      intro hus
      have h : ({v | v ∈ u :: us} : Set E) = {v | v ∈ us} ∪ {u} := by
        ext v; simp [or_comm]
      rw [h, adjoin_union]
      obtain ⟨hch, hu0, d, hd, hP⟩ := hus
      rw [← hS] at hd
      refine IsElementaryTower.adjoin _ u (ih hch)
        (Or.inr (Or.inr ⟨hu0, d, hle us hd, ?_⟩))
      rw [logDeriv, hP, mul_div_assoc, div_self hu0, mul_one]
  have htop : adjoin N ({u | u ∈ ts} : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    exact hle ts (gen z)
  have hel : IsElementaryExtension N E := by
    unfold IsElementaryExtension
    rw [← htop]
    exact htow ts hts
  exact hasElementaryIntegral_elementary_iff hel (e.ev (envE ιN xN tN cs))

lemma ev_mem_subfield {L : Type*} [Field L] (S : Subfield L) (g : ℕ → L) (hg : ∀ i, g i ∈ S) :
    ∀ e : ME, e.ev g ∈ S
  | .atom i => hg i
  | .cst q => SubfieldClass.ratCast_mem S q
  | .add a b => add_mem (ev_mem_subfield S g hg a) (ev_mem_subfield S g hg b)
  | .mul a b => mul_mem (ev_mem_subfield S g hg a) (ev_mem_subfield S g hg b)
  | .neg a => neg_mem (ev_mem_subfield S g hg a)
  | .inv a => inv_mem (ev_mem_subfield S g hg a)

set_option maxHeartbeats 3200000 in
-- instances on a subfield
/-- **The shape `expArgExp` under further exponentials.** The field is generated over its
constants by `x`, `t₁ = exp a₁(x)`, `t₂ = exp v` (`v ∈ R(x)[t₁]` the value of a tree) and
elements `u` with `u′ = q′ u`, `q` the value of a tree in `x` and `t₁`: the decision of
`decide3`, taken in the subfield of `x`, `t₁`, `t₂`, is the decision in the field. -/
theorem decide3_expArgExp_exps {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (h0 : ∀ r : R, r′ = 0) (a₁ : CPoly R) (cs : ℕ → R) (tA : ME)
    (a : GPoly (GFrac R)) (ha : argCode a₁ cs tA = some a)
    (hc : (Tower3Spec.expArgExp a₁ a).certs = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (ι : R →+* E) (x t₁ t₂ : E) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (ht₁ : t₁′ = eval₂ ι x (derivative (toPoly a₁)) * t₁) (h₁ : t₁ ≠ 0)
    (ht₂ : t₂′ = (tA.ev (envA ι x t₁ cs))′ * t₂) (h₂ : t₂ ≠ 0)
    (ts : List E) (hts : ∀ u ∈ ts, u ≠ 0 ∧ ∃ tq : ME, u′ = (tq.ev (envA ι x t₁ cs))′ * u)
    (gen : ∀ z : E, z ∈ adjoin Kc (({x, t₁, t₂} : Set E) ∪ {u | u ∈ ts}))
    (e : ME) :
    HasElementaryIntegral (e.ev (envEE ι x t₁ t₂ cs)) ↔
      decide3 (.expArgExp a₁ a) cs e = true := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set E, S = ({x, t₁, t₂} : Set E) := ⟨_, rfl⟩
  rw [← hS] at gen
  -- the field of `x` and `t₁`
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : Set E, S₁ = ({x, t₁} : Set E) := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : IntermediateField Kc E, N₁ = adjoin Kc S₁ := ⟨_, rfl⟩
  have hx1 : x ∈ N₁ := by
    rw [hN₁, hS₁]; exact subset_adjoin Kc _ (Or.inl rfl)
  have ht1 : t₁ ∈ N₁ := by
    rw [hN₁, hS₁]; exact subset_adjoin Kc _ (Or.inr rfl)
  have hι1 : ∀ r, ι r ∈ N₁ := fun r ↦ by
    obtain ⟨k, hk⟩ := hconst _ (hι r)
    rw [← hk]
    exact N₁.algebraMap_mem k
  have hev1 : ∀ P : R[X], eval₂ ι x P ∈ N₁ := fun P ↦ by
    rw [eval₂_eq_sum_range]
    exact sum_mem fun i _ ↦ mul_mem (hι1 _) (pow_mem hx1 i)
  have hN₁c : DerivClosed N₁ := by
    have h := (derivClosed_bot (F := Kc) (K := E)).adjoin_set S₁ (by
      intro w hw
      refine (le_sup_right : adjoin Kc S₁ ≤ ⊥ ⊔ adjoin Kc S₁) ?_
      rw [← hN₁]
      rw [hS₁] at hw
      rcases hw with h | h
      · rw [show w = x from h, hx]
        exact one_mem _
      · rw [show w = t₁ from h, ht₁]
        exact mul_mem (hev1 _) ht1)
    rwa [bot_sup_eq, ← hN₁] at h
  have henv1 : ∀ i, envA ι x t₁ cs i ∈ N₁.toSubfield := fun i ↦ by
    match i with
    | 0 => exact hx1
    | 1 => exact ht1
    | 2 => exact ht1
    | n + 3 => exact hι1 _
  have htq1 : ∀ tq : ME, tq.ev (envA ι x t₁ cs) ∈ N₁ := fun tq ↦
    ev_mem_subfield N₁.toSubfield _ henv1 tq
  -- the field of `x`, `t₁`, `t₂`
  obtain ⟨N, hN⟩ : ∃ N : IntermediateField Kc E, N = adjoin Kc S := ⟨_, rfl⟩
  have hN₁N : N₁ ≤ N := by
    rw [hN₁, hN]
    refine IntermediateField.adjoin.mono Kc _ _ ?_
    rw [hS₁, hS]
    rintro w (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hxN : x ∈ N := hN₁N hx1
  have h1N : t₁ ∈ N := hN₁N ht1
  have h2N : t₂ ∈ N := by
    rw [hN, hS]; exact subset_adjoin Kc _ (Or.inr (Or.inr rfl))
  have hιN : ∀ r, ι r ∈ N := fun r ↦ hN₁N (hι1 r)
  have hNc : DerivClosed N := by
    have h := (derivClosed_bot (F := Kc) (K := E)).adjoin_set S (by
      intro w hw
      refine (le_sup_right : adjoin Kc S ≤ ⊥ ⊔ adjoin Kc S) ?_
      rw [← hN]
      rw [hS] at hw
      rcases hw with h | h | h
      · rw [show w = x from h, hx]
        exact one_mem _
      · rw [show w = t₁ from h, ht₁]
        exact mul_mem (hN₁N (hev1 _)) h1N
      · rw [show w = t₂ from h, ht₂]
        exact mul_mem (hN₁N (hN₁c _ (htq1 tA))) h2N)
    rwa [bot_sup_eq, ← hN] at h
  letI : Differential N := differentialOfDerivClosed hNc
  haveI : DifferentialAlgebra N E := differentialAlgebra_of_derivClosed hNc
  haveI : DifferentialAlgebra Kc N := ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := E) k)⟩
  haveI : CharZero N := charZero_of_injective_algebraMap (algebraMap Kc N).injective
  obtain ⟨ιN, hιNd⟩ : ∃ ιN : R →+* N, ∀ r, ((ιN r : N) : E) = ι r :=
    ⟨ι.codRestrict N hιN, fun _ ↦ rfl⟩
  obtain ⟨xN, hxNd⟩ : ∃ x' : N, (x' : E) = x := ⟨⟨x, hxN⟩, rfl⟩
  obtain ⟨uN, huN⟩ : ∃ u : N, (u : E) = t₁ := ⟨⟨t₁, h1N⟩, rfl⟩
  obtain ⟨vN, hvN⟩ : ∃ u : N, (u : E) = t₂ := ⟨⟨t₂, h2N⟩, rfl⟩
  have hev : ∀ P : R[X], ((eval₂ ιN xN P : N) : E) = eval₂ ι x P := fun P ↦ by
    have h := Polynomial.hom_eval₂ P ιN (algebraMap N E) xN
    have hcomp : (algebraMap N E).comp ιN = ι := RingHom.ext fun r ↦ hιNd r
    rw [hcomp] at h
    rw [← hxNd]
    exact h
  have hevA : ∀ tq : ME, ((tq.ev (envA ιN xN uN cs) : N) : E) = tq.ev (envA ι x t₁ cs) :=
    fun tq ↦ by
      have h := ME.map_ev (algebraMap N E) (envA ιN xN uN cs) tq
      have henv : (fun i ↦ algebraMap N E (envA ιN xN uN cs i)) = envA ι x t₁ cs := by
        funext i
        match i with
        | 0 => exact hxNd
        | 1 => exact huN
        | 2 => exact huN
        | n + 3 => exact hιNd _
      rw [henv] at h
      exact h
  have hgenN : ∀ z : N, z ∈ Subfield.closure (({xN, uN, vN} : Set N) ∪ {c : N | c′ = 0}) := by
    intro z
    have himg : N.val '' ({xN, uN, vN} : Set N) = S := by
      rw [hS, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
      show ({(xN : E), (uN : E), (vN : E)} : Set E) = _
      rw [hxNd, huN, hvN]
    have hz : (z : E) ∈ (adjoin Kc ({xN, uN, vN} : Set N)).map N.val := by
      rw [adjoin_map, himg, ← hN]
      exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    obtain rfl : w = z := Subtype.ext hwz
    have hw' : w ∈ Subfield.closure
        (Set.range (algebraMap Kc N) ∪ ({xN, uN, vN} : Set N)) := hw
    refine Subfield.closure_le.mpr ?_ hw'
    rintro y (⟨k, rfl⟩ | hy)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc N k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl hy)
  have key := decide3_expArgExp_code (L := N) h0 a₁ cs tA a ha hc ιN xN uN vN
    (fun r ↦ Subtype.ext (by
      show ((ιN r : N) : E)′ = 0
      rw [hιNd]
      exact hι r))
    (Subtype.ext (by
      show ((xN : N) : E)′ = 1
      rw [hxNd, hx]))
    (Subtype.ext (by
      show ((uN : N) : E)′ = ((eval₂ ιN xN (derivative (toPoly a₁)) : N) : E) * ((uN : N) : E)
      rw [hev, huN]
      exact ht₁))
    (fun h ↦ h₁ (by rw [← huN, h]; rfl))
    (Subtype.ext (by
      show ((vN : N) : E)′ = ((tA.ev (envA ιN xN uN cs) : N) : E)′ * ((vN : N) : E)
      rw [hevA, hvN]
      exact ht₂))
    (fun h ↦ h₂ (by rw [← hvN, h]; rfl))
    hgenN e
  have hval : ((e.ev (envEE ιN xN uN vN cs) : N) : E) = e.ev (envEE ι x t₁ t₂ cs) := by
    have h := ME.map_ev (algebraMap N E) (envEE ιN xN uN vN cs) e
    have henv : (fun i ↦ algebraMap N E (envEE ιN xN uN vN cs i)) = envEE ι x t₁ t₂ cs := by
      funext i
      match i with
      | 0 => exact hxNd
      | 1 => exact huN
      | 2 => exact hvN
      | n + 3 => exact hιNd _
    rw [henv] at h
    exact h
  rw [← key, ← hval]
  -- `E` is `N` with the exponentials `u ∈ ts` adjoined
  have htow : ∀ us : List E,
      (∀ u ∈ us, u ≠ 0 ∧ ∃ tq : ME, u′ = (tq.ev (envA ι x t₁ cs))′ * u) →
      IsElementaryTower (adjoin N ({u | u ∈ us} : Set E)) := by
    intro us
    induction us with
    | nil =>
      intro _
      have h : ({u | u ∈ ([] : List E)} : Set E) = ∅ := by
        ext v; simp
      rw [h, adjoin_empty]
      exact IsElementaryTower.base
    | cons u us ih =>
      intro hus
      have h : ({v | v ∈ u :: us} : Set E) = {v | v ∈ us} ∪ {u} := by
        ext v; simp [or_comm]
      rw [h, adjoin_union]
      obtain ⟨hu0, tq, hP⟩ := hus u (List.mem_cons_self ..)
      refine IsElementaryTower.adjoin _ u (ih fun v hv ↦ hus v (List.mem_cons_of_mem _ hv))
        (Or.inr (Or.inr ⟨hu0, tq.ev (envA ι x t₁ cs),
          (adjoin N ({v | v ∈ us} : Set E)).algebraMap_mem
            ⟨tq.ev (envA ι x t₁ cs), hN₁N (htq1 tq)⟩, ?_⟩))
      rw [logDeriv, hP, mul_div_assoc, div_self hu0, mul_one]
  have hle : adjoin Kc (S ∪ {u | u ∈ ts}) ≤
      (adjoin N ({u | u ∈ ts} : Set E)).restrictScalars Kc := by
    rw [adjoin_le_iff]
    rintro w (hw | hw)
    · have hwN : w ∈ N := by rw [hN]; exact subset_adjoin Kc _ hw
      exact (adjoin N ({u | u ∈ ts} : Set E)).algebraMap_mem ⟨w, hwN⟩
    · exact subset_adjoin N _ hw
  have htop : adjoin N ({u | u ∈ ts} : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    exact hle (gen z)
  have hel : IsElementaryExtension N E := by
    unfold IsElementaryExtension
    rw [← htop]
    exact htow ts hts
  exact hasElementaryIntegral_elementary_iff hel (e.ev (envEE ιN xN uN vN cs))

set_option maxHeartbeats 3200000 in
-- instances on a subfield
/-- **The shape `expExp` under further exponentials.** The field is generated over its
constants by `x`, `t₁ = exp a₁(x)`, `t₂ = exp a(x)` and elements `u` with `u′ = q′ u`, `q` the
value of a tree in `x` and `t₁`: the decision of `decide3`, taken in the subfield of `x`, `t₁`,
`t₂`, is the decision in the field. -/
theorem decide3_expExp_exps {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (h0 : ∀ r : R, r′ = 0) (a₁ a : CPoly R) (cs : ℕ → R)
    (hc : (Tower3Spec.expExp a₁ a).certs = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (ι : R →+* E) (x t₁ t₂ : E) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (ht₁ : t₁′ = eval₂ ι x (derivative (toPoly a₁)) * t₁) (h₁ : t₁ ≠ 0)
    (ht₂ : t₂′ = eval₂ ι x (derivative (toPoly a)) * t₂) (h₂ : t₂ ≠ 0)
    (ts : List E) (hts : ∀ u ∈ ts, u ≠ 0 ∧ ∃ tq : ME, u′ = (tq.ev (envA ι x t₁ cs))′ * u)
    (gen : ∀ z : E, z ∈ adjoin Kc (({x, t₁, t₂} : Set E) ∪ {u | u ∈ ts}))
    (e : ME) :
    HasElementaryIntegral (e.ev (envEE ι x t₁ t₂ cs)) ↔
      decide3 (.expExp a₁ a) cs e = true := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set E, S = ({x, t₁, t₂} : Set E) := ⟨_, rfl⟩
  rw [← hS] at gen
  -- the field of `x` and `t₁`
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : Set E, S₁ = ({x, t₁} : Set E) := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : IntermediateField Kc E, N₁ = adjoin Kc S₁ := ⟨_, rfl⟩
  have hx1 : x ∈ N₁ := by
    rw [hN₁, hS₁]; exact subset_adjoin Kc _ (Or.inl rfl)
  have ht1 : t₁ ∈ N₁ := by
    rw [hN₁, hS₁]; exact subset_adjoin Kc _ (Or.inr rfl)
  have hι1 : ∀ r, ι r ∈ N₁ := fun r ↦ by
    obtain ⟨k, hk⟩ := hconst _ (hι r)
    rw [← hk]
    exact N₁.algebraMap_mem k
  have hev1 : ∀ P : R[X], eval₂ ι x P ∈ N₁ := fun P ↦ by
    rw [eval₂_eq_sum_range]
    exact sum_mem fun i _ ↦ mul_mem (hι1 _) (pow_mem hx1 i)
  have hN₁c : DerivClosed N₁ := by
    have h := (derivClosed_bot (F := Kc) (K := E)).adjoin_set S₁ (by
      intro w hw
      refine (le_sup_right : adjoin Kc S₁ ≤ ⊥ ⊔ adjoin Kc S₁) ?_
      rw [← hN₁]
      rw [hS₁] at hw
      rcases hw with h | h
      · rw [show w = x from h, hx]
        exact one_mem _
      · rw [show w = t₁ from h, ht₁]
        exact mul_mem (hev1 _) ht1)
    rwa [bot_sup_eq, ← hN₁] at h
  have henv1 : ∀ i, envA ι x t₁ cs i ∈ N₁.toSubfield := fun i ↦ by
    match i with
    | 0 => exact hx1
    | 1 => exact ht1
    | 2 => exact ht1
    | n + 3 => exact hι1 _
  have htq1 : ∀ tq : ME, tq.ev (envA ι x t₁ cs) ∈ N₁ := fun tq ↦
    ev_mem_subfield N₁.toSubfield _ henv1 tq
  -- the field of `x`, `t₁`, `t₂`
  obtain ⟨N, hN⟩ : ∃ N : IntermediateField Kc E, N = adjoin Kc S := ⟨_, rfl⟩
  have hN₁N : N₁ ≤ N := by
    rw [hN₁, hN]
    refine IntermediateField.adjoin.mono Kc _ _ ?_
    rw [hS₁, hS]
    rintro w (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hxN : x ∈ N := hN₁N hx1
  have h1N : t₁ ∈ N := hN₁N ht1
  have h2N : t₂ ∈ N := by
    rw [hN, hS]; exact subset_adjoin Kc _ (Or.inr (Or.inr rfl))
  have hιN : ∀ r, ι r ∈ N := fun r ↦ hN₁N (hι1 r)
  have hNc : DerivClosed N := by
    have h := (derivClosed_bot (F := Kc) (K := E)).adjoin_set S (by
      intro w hw
      refine (le_sup_right : adjoin Kc S ≤ ⊥ ⊔ adjoin Kc S) ?_
      rw [← hN]
      rw [hS] at hw
      rcases hw with h | h | h
      · rw [show w = x from h, hx]
        exact one_mem _
      · rw [show w = t₁ from h, ht₁]
        exact mul_mem (hN₁N (hev1 _)) h1N
      · rw [show w = t₂ from h, ht₂]
        exact mul_mem (hN₁N (hev1 _)) h2N)
    rwa [bot_sup_eq, ← hN] at h
  letI : Differential N := differentialOfDerivClosed hNc
  haveI : DifferentialAlgebra N E := differentialAlgebra_of_derivClosed hNc
  haveI : DifferentialAlgebra Kc N := ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := E) k)⟩
  haveI : CharZero N := charZero_of_injective_algebraMap (algebraMap Kc N).injective
  obtain ⟨ιN, hιNd⟩ : ∃ ιN : R →+* N, ∀ r, ((ιN r : N) : E) = ι r :=
    ⟨ι.codRestrict N hιN, fun _ ↦ rfl⟩
  obtain ⟨xN, hxNd⟩ : ∃ x' : N, (x' : E) = x := ⟨⟨x, hxN⟩, rfl⟩
  obtain ⟨uN, huN⟩ : ∃ u : N, (u : E) = t₁ := ⟨⟨t₁, h1N⟩, rfl⟩
  obtain ⟨vN, hvN⟩ : ∃ u : N, (u : E) = t₂ := ⟨⟨t₂, h2N⟩, rfl⟩
  have hev : ∀ P : R[X], ((eval₂ ιN xN P : N) : E) = eval₂ ι x P := fun P ↦ by
    have h := Polynomial.hom_eval₂ P ιN (algebraMap N E) xN
    have hcomp : (algebraMap N E).comp ιN = ι := RingHom.ext fun r ↦ hιNd r
    rw [hcomp] at h
    rw [← hxNd]
    exact h
  have hevA : ∀ tq : ME, ((tq.ev (envA ιN xN uN cs) : N) : E) = tq.ev (envA ι x t₁ cs) :=
    fun tq ↦ by
      have h := ME.map_ev (algebraMap N E) (envA ιN xN uN cs) tq
      have henv : (fun i ↦ algebraMap N E (envA ιN xN uN cs i)) = envA ι x t₁ cs := by
        funext i
        match i with
        | 0 => exact hxNd
        | 1 => exact huN
        | 2 => exact huN
        | n + 3 => exact hιNd _
      rw [henv] at h
      exact h
  have hgenN : ∀ z : N, z ∈ Subfield.closure (({xN, uN, vN} : Set N) ∪ {c : N | c′ = 0}) := by
    intro z
    have himg : N.val '' ({xN, uN, vN} : Set N) = S := by
      rw [hS, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
      show ({(xN : E), (uN : E), (vN : E)} : Set E) = _
      rw [hxNd, huN, hvN]
    have hz : (z : E) ∈ (adjoin Kc ({xN, uN, vN} : Set N)).map N.val := by
      rw [adjoin_map, himg, ← hN]
      exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    obtain rfl : w = z := Subtype.ext hwz
    have hw' : w ∈ Subfield.closure
        (Set.range (algebraMap Kc N) ∪ ({xN, uN, vN} : Set N)) := hw
    refine Subfield.closure_le.mpr ?_ hw'
    rintro y (⟨k, rfl⟩ | hy)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc N k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl hy)
  have key := decide3_expExp_spec (L := N) h0 a₁ a hc ιN xN uN vN
    (fun r ↦ Subtype.ext (by
      show ((ιN r : N) : E)′ = 0
      rw [hιNd]
      exact hι r))
    (Subtype.ext (by
      show ((xN : N) : E)′ = 1
      rw [hxNd, hx]))
    (Subtype.ext (by
      show ((uN : N) : E)′ = ((eval₂ ιN xN (derivative (toPoly a₁)) : N) : E) * ((uN : N) : E)
      rw [hev, huN]
      exact ht₁))
    (fun h ↦ h₁ (by rw [← huN, h]; rfl))
    (Subtype.ext (by
      show ((vN : N) : E)′ = ((eval₂ ιN xN (derivative (toPoly a)) : N) : E) * ((vN : N) : E)
      rw [hev, hvN]
      exact ht₂))
    (fun h ↦ h₂ (by rw [← hvN, h]; rfl))
    hgenN cs e
  have hval : ((e.ev (envEE ιN xN uN vN cs) : N) : E) = e.ev (envEE ι x t₁ t₂ cs) := by
    have h := ME.map_ev (algebraMap N E) (envEE ιN xN uN vN cs) e
    have henv : (fun i ↦ algebraMap N E (envEE ιN xN uN vN cs i)) = envEE ι x t₁ t₂ cs := by
      funext i
      match i with
      | 0 => exact hxNd
      | 1 => exact huN
      | 2 => exact hvN
      | n + 3 => exact hιNd _
    rw [henv] at h
    exact h
  rw [← key, ← hval]
  -- `E` is `N` with the exponentials `u ∈ ts` adjoined
  have htow : ∀ us : List E,
      (∀ u ∈ us, u ≠ 0 ∧ ∃ tq : ME, u′ = (tq.ev (envA ι x t₁ cs))′ * u) →
      IsElementaryTower (adjoin N ({u | u ∈ us} : Set E)) := by
    intro us
    induction us with
    | nil =>
      intro _
      have h : ({u | u ∈ ([] : List E)} : Set E) = ∅ := by
        ext v; simp
      rw [h, adjoin_empty]
      exact IsElementaryTower.base
    | cons u us ih =>
      intro hus
      have h : ({v | v ∈ u :: us} : Set E) = {v | v ∈ us} ∪ {u} := by
        ext v; simp [or_comm]
      rw [h, adjoin_union]
      obtain ⟨hu0, tq, hP⟩ := hus u (List.mem_cons_self ..)
      refine IsElementaryTower.adjoin _ u (ih fun v hv ↦ hus v (List.mem_cons_of_mem _ hv))
        (Or.inr (Or.inr ⟨hu0, tq.ev (envA ι x t₁ cs),
          (adjoin N ({v | v ∈ us} : Set E)).algebraMap_mem
            ⟨tq.ev (envA ι x t₁ cs), hN₁N (htq1 tq)⟩, ?_⟩))
      rw [logDeriv, hP, mul_div_assoc, div_self hu0, mul_one]
  have hle : adjoin Kc (S ∪ {u | u ∈ ts}) ≤
      (adjoin N ({u | u ∈ ts} : Set E)).restrictScalars Kc := by
    rw [adjoin_le_iff]
    rintro w (hw | hw)
    · have hwN : w ∈ N := by rw [hN]; exact subset_adjoin Kc _ hw
      exact (adjoin N ({u | u ∈ ts} : Set E)).algebraMap_mem ⟨w, hwN⟩
    · exact subset_adjoin N _ hw
  have htop : adjoin N ({u | u ∈ ts} : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    exact hle (gen z)
  have hel : IsElementaryExtension N E := by
    unfold IsElementaryExtension
    rw [← htop]
    exact htow ts hts
  exact hasElementaryIntegral_elementary_iff hel (e.ev (envEE ιN xN uN vN cs))

/-- **The derivative of `q ∈ R(x)[exp a₁]` is zero**, on the code of `q`. -/
def chZero (a₁ : CPoly R) (cs : ℕ → R) (tA : ME) : Option Bool :=
  (argCode a₁ cs tA).map fun a ↦
    GPoly.isZero (ops₁g R) (GPoly.derivT (ops₁g R) (expW a₁) a)

set_option maxHeartbeats 3200000 in
-- the canonical tower `R(x)(t₁)` and its model of codes
/-- **`chZero` is correct**, in every differential field where `x`, `t₁ = exp a₁` are
algebraically independent over the constants `R` and some `t₂ ≠ 0` has `t₂′ = q′ t₂`. -/
theorem chZero_spec {L : Type} [Field L] [Differential L] [CharZero L]
    (h0 : ∀ r : R, r′ = 0) (a₁ : CPoly R) (cs : ℕ → R) (tA : ME) (b : Bool)
    (hb : chZero a₁ cs tA = some b)
    (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (inj₁ : ∀ P : R[X], eval₂ ι x P = 0 → P = 0)
    (inj₂ : ∀ P : (RatFunc R)[X], eval₂ (liftT ι x inj₁) t₁ P = 0 → P = 0)
    (ht₁ : t₁′ = eval₂ ι x (derivative (toPoly a₁)) * t₁)
    (ht₂ : t₂′ = (tA.ev (envA ι x t₁ cs))′ * t₂) (h₂ : t₂ ≠ 0) :
    b = true ↔ (tA.ev (envA ι x t₁ cs))′ = 0 := by
  classical
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hb
  let _ : Differential R[X] := polynomialOfDeriv (1 : R[X])
  let _ : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
  have hDA0 : DifferentialAlgebra R[X] (RatFunc R) := differentialAlgebra_ofFractionRing _ _
  have hD : ∀ P : R[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial h0 P
  have hval₁ : ∀ q : GFrac R, CPoly.ev (RatFunc R) (RingHom.id R) q = val₁ (RatFunc R) q :=
    fun q ↦ by rw [CPoly.ev, val₁, Polynomial.map_id, Polynomial.map_id]
  set M₁ := M₁In (K₁ := RatFunc R) (RingHom.id R) h0 hD with hM₁
  have hs₁ : ∀ q : GFrac R, M₁.sem q = val₁ (RatFunc R) q := fun q ↦ by
    rw [hM₁, sem_M₁In, hval₁]
  have hp₁ : ∀ p : GPoly (GFrac R), GPoly.toPoly M₁ p = polyVal (val₁ (RatFunc R)) p :=
    toPoly_eq_polyVal _ _ hs₁
  have hone : GPoly.toPoly M₁ [(ops₁g R).one] = 1 := by
    rw [GPoly.toPoly_cons, GPoly.toPoly_nil, M₁.sem_one, mul_zero, add_zero, C_1]
  have hw : t₁′ = eval₂ (liftT ι x inj₁) t₁ (polyVal (val₁ (RatFunc R)) (expW a₁)) := by
    rw [expW, polyVal, polyVal, polyVal, val₁, val₁]
    simp only [eval₂_add, eval₂_C, eval₂_mul, eval₂_X, map_div₀, liftT_algebraMap, ht₁]
    have hz : toPoly (ops₁g R).zero.1 = 0 := by
      simp [ops₁g, COps.normalizeBy, COps.monomial, COps.ofDecidableField, CPoly.toPoly]
    simp [hz, mul_comm]
  have key := arg_w₃ h0 (expW a₁) cs tA a ha ι x t₁ t₂ hι hx inj₁ inj₂ hw ht₂
  rw [ht₂] at key
  have hD' := mul_right_cancel₀ h₂ key
  rw [hD', map_eq_zero, val₂, ← hp₁, ← hp₁, hone, map_one, div_one, GPoly.isZero_iff M₁]
  exact (map_eq_zero_iff _ (IsFractionRing.injective (RatFunc R)[X] (RatFunc (RatFunc R)))).symm

end Tower

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### Polynomials with rational coefficients -/

section SQ

variable {E : Type*} [Field E] [CharZero E] [Differential E]

/-- The polynomials with rational coefficients in the elements of `T`. -/
def SQ (T : Set E) : Subring E := Subring.closure (T ∪ Set.range ((↑) : ℚ → E))

lemma SQ_mono {T T' : Set E} (h : T ⊆ T') : SQ T ≤ SQ T' :=
  Subring.closure_mono (Set.union_subset_union_left _ h)

lemma SQ_deriv (T : Set E) (hT : ∀ t ∈ T, t′ ∈ SQ T) {z : E} (hz : z ∈ SQ T) : z′ ∈ SQ T := by
  refine Subring.closure_induction (p := fun z _ ↦ z′ ∈ SQ T) ?_ ?_ ?_ ?_ ?_ ?_ hz
  · rintro w (hw | ⟨q, rfl⟩)
    · exact hT w hw
    · rw [Differential.deriv_ratCast_L]
      exact zero_mem _
  · rw [map_zero]
    exact zero_mem _
  · have h1 : (1 : E)′ = 0 := by simp
    rw [h1]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a _ ha
    rw [map_neg]
    exact neg_mem ha
  · intro a b ha' hb' ha hb
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

lemma SQ_two_eval (x v : E) {z : E} (hz : z ∈ SQ ({x, v} : Set E)) :
    ∃ P : ℚ[X][X], eval₂ ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v P = z := by
  have h : SQ ({x, v} : Set E) ≤
      (eval₂RingHom ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v).range := by
    rw [SQ, Subring.closure_le]
    rintro w ((rfl | rfl) | ⟨q, rfl⟩)
    · exact ⟨C X, by simp⟩
    · exact ⟨X, by simp⟩
    · exact ⟨C (C q), by simp⟩
  obtain ⟨P, hP⟩ := h hz
  exact ⟨P, hP⟩

/-- **`i` times a rational polynomial is not an integer multiple of a rational polynomial**:
`κ² = −1`, `s`, `l ≠ 0` polynomials in `x`, `v` with rational coefficients (`x`, `v`
algebraically independent over `ℚ`): `κ s = n l` forces `n = 0`. -/
lemma kappa_span (x v κ : E) (hκ : κ ^ 2 = -1)
    (hinj : ∀ P : ℚ[X][X], eval₂ ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v P = 0 → P = 0)
    (s lv : E) (hs : s ∈ SQ ({x, v} : Set E)) (hl : lv ∈ SQ ({x, v} : Set E)) (hl0 : lv ≠ 0)
    (n : ℤ) (h : κ * s = n * lv) : n = 0 := by
  obtain ⟨P, rfl⟩ := SQ_two_eval x v hs
  obtain ⟨Pl, rfl⟩ := SQ_two_eval x v hl
  by_contra hn
  have hPl0 : Pl ≠ 0 := fun h0 ↦ hl0 (by rw [h0, eval₂_zero])
  obtain ⟨Q, hQ⟩ : ∃ Q : ℚ[X][X], Q = C (C (n : ℚ)) * Pl := ⟨_, rfl⟩
  have hQ0 : Q ≠ 0 := by
    rw [hQ]
    refine mul_ne_zero ?_ hPl0
    intro h0
    have h1 := C_eq_zero.mp (C_eq_zero.mp h0)
    exact hn (by exact_mod_cast h1)
  have hQv : eval₂ ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v Q =
      (n : E) * eval₂ ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v Pl := by
    rw [hQ, eval₂_mul, eval₂_C]
    congr 1
    simp
  have h1 : eval₂ ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v (P ^ 2 + Q ^ 2) = 0 := by
    rw [eval₂_add, eval₂_pow, eval₂_pow, hQv]
    linear_combination
      (eval₂ ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v P) ^ 2 * hκ -
      ((n : E) * eval₂ ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v Pl +
        κ * eval₂ ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v P) * h
  have h3 := hinj _ h1
  have h4 : P ^ 2 = -(Q ^ 2) := eq_neg_of_add_eq_zero_left h3
  have h5 := congrArg leadingCoeff h4
  rw [leadingCoeff_pow, leadingCoeff_neg, leadingCoeff_pow] at h5
  have h6 := congrArg leadingCoeff h5
  rw [leadingCoeff_pow, leadingCoeff_neg, leadingCoeff_pow] at h6
  have hb : Q.leadingCoeff.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hQ0)
  have hbp : 0 < Q.leadingCoeff.leadingCoeff ^ 2 := by positivity
  have hap := sq_nonneg P.leadingCoeff.leadingCoeff
  linarith

lemma lin_kappa (S : Subring E) (κ : E) : ∀ (gs : List (E × E)),
    (∀ g ∈ gs, ∃ s ∈ S, g.2 = κ * s) → ∀ c : List ℤ, ∃ s ∈ S, Differential.lin gs c = κ * s
  | [], _, c => ⟨0, zero_mem _, by simp⟩
  | g :: gs, _, [] => ⟨0, zero_mem _, by simp [Differential.lin]⟩
  | g :: gs, hgs, k :: c => by
    obtain ⟨s₁, hs₁, h₁⟩ := hgs g (List.mem_cons_self ..)
    obtain ⟨s₂, hs₂, h₂⟩ := lin_kappa S κ gs (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')) c
    refine ⟨(k : E) * s₁ + s₂, add_mem (mul_mem (intCast_mem _ k) hs₁) hs₂, ?_⟩
    rw [Differential.lin_cons, h₁, h₂]
    ring

/-- A polynomial in `x` and the node `bo` with rational coefficients. -/
def kfreeP (bo : UE) : UE → Bool
  | .x => true
  | .cst _ => true
  | .add a b => kfreeP bo a && kfreeP bo b
  | .mul a b => kfreeP bo a && kfreeP bo b
  | .neg a => kfreeP bo a
  | .exp a => decide (UE.exp a = bo)
  | .inv (.cst _) => true
  | _ => false

lemma kfreeP_mem (x : E) (ρ : UE → E) (bo : UE) (T : Set E) (hx : x ∈ T)
    (hb : ∀ a, UE.exp a = bo → ρ (.exp a) ∈ SQ T) :
    ∀ r : UE, kfreeP bo r = true → UE.val x ρ r ∈ SQ T
  | .x, _ => Subring.subset_closure (Or.inl hx)
  | .cst q, _ => Subring.subset_closure (Or.inr ⟨q, rfl⟩)
  | .add a b, h => by
    simp only [kfreeP, Bool.and_eq_true] at h
    exact add_mem (kfreeP_mem x ρ bo T hx hb a h.1) (kfreeP_mem x ρ bo T hx hb b h.2)
  | .mul a b, h => by
    simp only [kfreeP, Bool.and_eq_true] at h
    exact mul_mem (kfreeP_mem x ρ bo T hx hb a h.1) (kfreeP_mem x ρ bo T hx hb b h.2)
  | .neg a, h => by
    simp only [kfreeP] at h
    exact neg_mem (kfreeP_mem x ρ bo T hx hb a h)
  | .exp a, h => by
    simp only [kfreeP, decide_eq_true_eq] at h
    exact hb a h
  | .inv a, h => by
    cases a with
    | cst q => exact Subring.subset_closure (Or.inr ⟨q⁻¹, Rat.cast_inv q⟩)
    | _ => simp [kfreeP] at h
  | .root _ _, h => by simp [kfreeP] at h
  | .log _, h => by simp [kfreeP] at h
  | .atan _, h => by simp [kfreeP] at h

end SQ

/-! ### Coefficients: expressions in `x`, `i` and the base node -/

/-- The tree of a coefficient over the atoms `0 ↦ x`, `1 ↦ base`, `3 ↦ i`. -/
def toMEb (base : UE) : UE → Option ME
  | .x => some (ME.atom 0)
  | .cst q => some (ME.cst q)
  | .add a b => (toMEb base a).bind fun a' ↦ (toMEb base b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b => (toMEb base a).bind fun a' ↦ (toMEb base b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toMEb base a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEb base a).bind fun a' ↦ some (ME.inv a')
  | .root n a => if UE.root n a = UT.kap then some (ME.atom 3) else none
  | .exp a => if UE.exp a = base then some (ME.atom 1) else none
  | .log _ => none
  | .atan _ => none

lemma toMEb_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (base : UE) (g : ℕ → E)
    (h0 : g 0 = x) (h1 : g 1 = ρ base) (h3 : g 3 = ρ UT.kap) :
    ∀ (e : UE) (t : ME), toMEb base e = some t → t.ev g = UE.val x ρ e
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
    rw [ME.ev, UE.val, toMEb_val x ρ base g h0 h1 h3 a a' h₁, toMEb_val x ρ base g h0 h1 h3 b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEb_val x ρ base g h0 h1 h3 a a' h₁, toMEb_val x ρ base g h0 h1 h3 b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEb_val x ρ base g h0 h1 h3 a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEb_val x ρ base g h0 h1 h3 a a' h₁]
  | .root n a, t, h => by
    by_cases hr : UE.root n a = UT.kap
    · rw [toMEb, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, hr, h3]
    · rw [toMEb, if_neg hr] at h
      cases h
  | .exp a, t, h => by
    by_cases hr : UE.exp a = base
    · rw [toMEb, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, hr, h1]
    · rw [toMEb, if_neg hr] at h
      cases h
  | .log _, t, h => by cases h
  | .atan _, t, h => by cases h

lemma toMEb_RXV {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (base : UE) (hκ : (ρ UT.kap)′ = 0) :
    ∀ (c : UE) (t : ME), toMEb base c = some t →
      UE.val x ρ c ∈ Differential.XB.RXV x (ρ base)
  | .x, t, _ => Subfield.subset_closure (Set.mem_insert _ _)
  | .cst q, t, _ => by
    exact SubfieldClass.ratCast_mem (Differential.XB.RXV x (ρ base)) q
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, -⟩ := Option.bind_eq_some_iff.mp h
    exact add_mem (toMEb_RXV x ρ base hκ a a' h₁) (toMEb_RXV x ρ base hκ b b' h₂)
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, -⟩ := Option.bind_eq_some_iff.mp h
    exact mul_mem (toMEb_RXV x ρ base hκ a a' h₁) (toMEb_RXV x ρ base hκ b b' h₂)
  | .neg a, t, h => by
    obtain ⟨a', h₁, -⟩ := Option.bind_eq_some_iff.mp h
    exact neg_mem (toMEb_RXV x ρ base hκ a a' h₁)
  | .inv a, t, h => by
    obtain ⟨a', h₁, -⟩ := Option.bind_eq_some_iff.mp h
    exact inv_mem (toMEb_RXV x ρ base hκ a a' h₁)
  | .root n a, t, h => by
    by_cases hr : UE.root n a = UT.kap
    · change ρ (.root n a) ∈ Differential.XB.RXV x (ρ base)
      rw [hr]
      exact Subfield.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hκ))
    · rw [toMEb, if_neg hr] at h
      cases h
  | .exp a, t, h => by
    by_cases hr : UE.exp a = base
    · change ρ (.exp a) ∈ Differential.XB.RXV x (ρ base)
      rw [hr]
      exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rw [toMEb, if_neg hr] at h
      cases h
  | .log _, t, h => by cases h
  | .atan _, t, h => by cases h

/-! ### The Laurent polynomial in the exponential nodes other than the base -/

/-- **The Laurent polynomial** in the generators `ns`. -/
def xparB (base : UE) (ns : List UE) : UE → Option (List XT)
  | .x => some [(List.replicate ns.length 0, .x)]
  | .cst q => some [(List.replicate ns.length 0, .cst q)]
  | .add a b =>
    if (toMEb base (.add a b)).isSome then some [(List.replicate ns.length 0, .add a b)]
    else (xparB base ns a).bind fun la ↦ (xparB base ns b).map fun lb ↦ la ++ lb
  | .mul a b =>
    if (toMEb base (.mul a b)).isSome then some [(List.replicate ns.length 0, .mul a b)]
    else (xparB base ns a).bind fun la ↦ (xparB base ns b).map fun lb ↦
      la.flatMap fun s ↦ lb.map fun t ↦ (List.zipWith (· + ·) s.1 t.1, UE.mul s.2 t.2)
  | .neg a =>
    if (toMEb base (.neg a)).isSome then some [(List.replicate ns.length 0, .neg a)]
    else (xparB base ns a).map fun l ↦ l.map fun s ↦ (s.1, UE.neg s.2)
  | .inv a =>
    if (toMEb base (.inv a)).isSome then some [(List.replicate ns.length 0, .inv a)]
    else
      match xparB base ns a with
      | some [s] => some [(s.1.map Neg.neg, UE.inv s.2)]
      | _ => none
  | .root n a =>
    if UE.root n a = UT.kap then some [(List.replicate ns.length 0, .root n a)] else none
  | .exp a =>
    if UE.exp a = base then some [(List.replicate ns.length 0, .exp a)]
    else (uvec ns (.exp a)).map fun u ↦ [(u, .cst 1)]
  | .log _ => none
  | .atan _ => none

/-- The invariant of the terms. -/
def XOKB (base : UE) (ns : List UE) (s : XT) : Prop :=
  s.1.length = ns.length ∧ ∃ t, toMEb base s.2 = some t

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (base : UE)

lemma xcoefB_spec (ns : List UE) (c : UE) (hc : (toMEb base c).isSome = true) :
    (∀ s ∈ [((List.replicate ns.length 0, c) : XT)], XOKB base ns s) ∧
      UE.val x ρ c = (([((List.replicate ns.length 0, c) : XT)]).map (tvx x ρ ns)).sum := by
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · rw [List.mem_singleton.mp hs]
    exact ⟨by simp, Option.isSome_iff_exists.mp hc⟩
  · have := monoV_zero (ns.map ρ)
    simp only [List.length_map] at this
    simp [tvx, this]

/-- **The value of the Laurent polynomial.** -/
theorem xparB_spec (ns : List UE) (hns : ∀ N ∈ ns, ρ N ≠ 0) :
    ∀ (e : UE) (l : List XT), xparB base ns e = some l →
      (∀ s ∈ l, XOKB base ns s) ∧ UE.val x ρ e = (l.map (tvx x ρ ns)).sum
  | .x, l, h => by
    obtain rfl := Option.some.inj h
    exact xcoefB_spec x ρ base ns .x rfl
  | .cst q, l, h => by
    obtain rfl := Option.some.inj h
    exact xcoefB_spec x ρ base ns (.cst q) rfl
  | .add a b, l, h => by
    rw [xparB] at h
    split_ifs at h with hc
    · obtain rfl := Option.some.inj h
      exact xcoefB_spec x ρ base ns _ hc
    · obtain ⟨la, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨lb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ia1, ia2⟩ := xparB_spec ns hns a la ha
      obtain ⟨ib1, ib2⟩ := xparB_spec ns hns b lb hb
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact ia1 s hs
        · exact ib1 s hs
      · rw [UE.val, ia2, ib2, List.map_append, List.sum_append]
  | .mul a b, l, h => by
    rw [xparB] at h
    split_ifs at h with hc
    · obtain rfl := Option.some.inj h
      exact xcoefB_spec x ρ base ns _ hc
    · obtain ⟨la, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨lb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ia1, ia2⟩ := xparB_spec ns hns a la ha
      obtain ⟨ib1, ib2⟩ := xparB_spec ns hns b lb hb
      have hvs : ∀ v ∈ ns.map ρ, v ≠ 0 := fun v hv ↦ by
        obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hv
        exact hns N hN
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · obtain ⟨s₁, hs₁, hs⟩ := List.mem_flatMap.mp hs
        obtain ⟨s₂, hs₂, rfl⟩ := List.mem_map.mp hs
        obtain ⟨h1, t1, h2⟩ := ia1 s₁ hs₁
        obtain ⟨h3, t2, h4⟩ := ib1 s₂ hs₂
        exact ⟨by simp [h1, h3], ME.mul t1 t2, by simp [toMEb, h2, h4]⟩
      · rw [UE.val, ia2, ib2]
        refine (sum_flatMap_mul' la lb (tvx x ρ ns) _ fun s₁ hs₁ s₂ hs₂ ↦ ?_).symm
        obtain ⟨h1, -⟩ := ia1 s₁ hs₁
        obtain ⟨h3, -⟩ := ib1 s₂ hs₂
        simp only [tvx, UE.val]
        rw [monoV_add _ _ _ (by simpa using h1) (by simpa using h3) hvs]
        ring
  | .neg a, l, h => by
    rw [xparB] at h
    split_ifs at h with hc
    · obtain rfl := Option.some.inj h
      exact xcoefB_spec x ρ base ns _ hc
    · obtain ⟨la, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ia1, ia2⟩ := xparB_spec ns hns a la ha
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hs
        obtain ⟨h1, t1, h2⟩ := ia1 s₁ hs₁
        exact ⟨h1, ME.neg t1, by simp [toMEb, h2]⟩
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
    rw [xparB] at h
    split_ifs at h with hc
    · obtain rfl := Option.some.inj h
      exact xcoefB_spec x ρ base ns _ hc
    · split at h
      · rename_i s ha
        obtain rfl := Option.some.inj h
        obtain ⟨ia1, ia2⟩ := xparB_spec ns hns a [s] ha
        obtain ⟨h1, t1, h2⟩ := ia1 s (List.mem_singleton_self _)
        refine ⟨fun s' hs' ↦ ?_, ?_⟩
        · rw [List.mem_singleton.mp hs']
          exact ⟨by simpa using h1, ME.inv t1, by simp [toMEb, h2]⟩
        · rw [UE.val, ia2]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tvx,
            monoV_neg, mul_inv, UE.val]
      · cases h
  | .root n a, l, h => by
    rw [xparB] at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    exact xcoefB_spec x ρ base ns _ (by simp [toMEb, hr])
  | .exp a, l, h => by
    rw [xparB] at h
    split_ifs at h with hb
    · obtain rfl := Option.some.inj h
      exact xcoefB_spec x ρ base ns _ (by simp [toMEb, hb])
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h1, h2⟩ := uvec_spec ρ ns _ u hu
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rw [List.mem_singleton.mp hs]
      exact ⟨h1, ME.cst 1, rfl⟩
    · simp [tvx, h2, UE.val]
  | .log _, l, h => by cases h
  | .atan _, l, h => by cases h

lemma insXB_spec (ns : List UE) (s : XT) (hs : XOKB base ns s) :
    ∀ l : List XT, (∀ t ∈ l, XOKB base ns t) → (l.map Prod.fst).Nodup →
      (∀ t ∈ insX s l, XOKB base ns t) ∧ ((insX s l).map Prod.fst).Nodup ∧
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
          exact ⟨h1, ME.add t1 t2, by simp [toMEb, h2, h4]⟩
        · exact hl r (List.mem_cons_of_mem _ hr)
      · simp only [List.map_cons, List.sum_cons, tvx, UE.val, hts]
        ring
    · simp only [insX, if_neg hts]
      obtain ⟨i1, i2, i3, i4⟩ := insXB_spec ns s hs l (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr))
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

lemma grpXB_spec (ns : List UE) : ∀ l : List XT, (∀ t ∈ l, XOKB base ns t) →
    (∀ t ∈ grpX l, XOKB base ns t) ∧ ((grpX l).map Prod.fst).Nodup ∧
      ((grpX l).map (tvx x ρ ns)).sum = (l.map (tvx x ρ ns)).sum
  | [], _ => by simp [grpX]
  | s :: l, hl => by
    obtain ⟨g1, g2, g3⟩ := grpXB_spec ns l fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)
    obtain ⟨i1, i2, i3, -⟩ := insXB_spec x ρ base ns s (hl s (List.mem_cons_self ..)) (grpX l) g1 g2
    refine ⟨i1, i2, ?_⟩
    simp only [grpX, i3, g3, List.map_cons, List.sum_cons]

end Val

/-! ### The decision -/

section Dec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The trees of the arguments of the exponential nodes, over `x`, the base and `i`. -/
def argTrees (base : UE) : List UE → Option (List ME)
  | [] => some []
  | N :: ns => (expArg N).bind fun a ↦ (toMEkp UT.kap base base a).bind fun t ↦
      (argTrees base ns).map fun ts ↦ t :: ts

/-- The tree of `∑ kⱼ qⱼ`. -/
def ctree : List ME → List ℤ → ME
  | t :: ts, k :: v => ME.add (ME.mul (ME.cst k) t) (ctree ts v)
  | _, _ => ME.cst 0

/-- `∑ kⱼ pⱼ` when the nodes with `kⱼ ≠ 0` have polynomial arguments `pⱼ`. -/
def qcombO {R : Type*} [Field R] : List (Option (CPoly R)) → List ℤ → Option (CPoly R)
  | some p :: ps, k :: v => (qcombO ps v).map fun q ↦ CPoly.add (CPoly.smul (k : R) p) q
  | none :: ps, k :: v => if k = 0 then qcombO ps v else none
  | _, _ => some []

/-- The decision for a tree over `x`, the base and `t₂ = t^v = exp(∑ vⱼ qⱼ)`, a monomial of
non-zero character: `Tower.decide3` of the shape `expArgExp` (the exponent of degree `≥ 1` in
the base). -/
def termDecA (p : CPoly (NFC.NF f)) (tAs : List ME) (v : List ℤ) (t : ME) : Option Bool :=
  (Tower.argCode p (fun _ ↦ NFC.mk f [0, 1]) (ctree tAs v)).bind fun a ↦
    if (Tower.Tower3Spec.expArgExp p a).certs then
      some (Tower.decide3 (.expArgExp p a) (fun _ ↦ NFC.mk f [0, 1]) t)
    else none

/-- The same when the exponent is a polynomial in `x`: the shape `expExp`. -/
def termDecE (p : CPoly (NFC.NF f)) (ps : List (Option (CPoly (NFC.NF f)))) (v : List ℤ)
    (t : ME) : Option Bool :=
  (qcombO ps v).bind fun q ↦
    if (Tower.Tower3Spec.expExp p q).certs then
      some (Tower.decide3 (.expExp p q) (fun _ ↦ NFC.mk f [0, 1]) t)
    else none

/-- Both shapes. -/
def termDecG (p : CPoly (NFC.NF f)) (ps : List (Option (CPoly (NFC.NF f)))) (tAs : List ME)
    (v : List ℤ) (t : ME) : Option Bool :=
  (termDecA f p tAs v t).orElse fun _ ↦ termDecE f p ps v t

/-- The decision for one term `c · t^v` when the coefficient `c` and the exponent
`∑ vⱼ qⱼ` are free of the base (`x e^{ix}` beside `eˣ`): `Tower.decideExp`. -/
def termDecX (ps : List (Option (CPoly (NFC.NF f)))) (s : XT) : Option Bool :=
  (toMEc s.2).bind fun t ↦ (qcombO ps s.1).bind fun q ↦
    if trim (CPoly.deriv q) = [] then none
    else some (Tower.decideExp q (fun _ ↦ NFC.mk f [0, 1]) (ME.mul t (ME.atom 1)))

/-- The decision for one term `c · t^v` of non-zero character. -/
def termDecB (base : UE) (p : CPoly (NFC.NF f)) (ps : List (Option (CPoly (NFC.NF f))))
    (tAs : List ME) (s : XT) : Option Bool :=
  ((toMEb base s.2).bind fun t ↦ termDecG f p ps tAs s.1 (ME.mul t (ME.atom 2))).orElse
    fun _ ↦ termDecX f ps s

/-- The unit vectors of length `n`. -/
def units (n : ℕ) : List (List ℤ) :=
  (List.range n).map fun j ↦ (List.range n).map fun i ↦ if i = j then 1 else 0

/-- The decision for a coefficient alone, in the field of `x`, the base and one of the
exponentials. -/
def zDecB (base : UE) (p : CPoly (NFC.NF f)) (ps : List (Option (CPoly (NFC.NF f))))
    (tAs : List ME) (c : UE) : Option Bool :=
  (toMEb base c).bind fun t ↦ (units tAs.length).findSome? fun u ↦ termDecG f p ps tAs u t

/-- The decision for one term: its coefficient alone when the monomial is a constant. -/
def decTB (base : UE) (p : CPoly (NFC.NF f)) (ps : List (Option (CPoly (NFC.NF f))))
    (tAs : List ME) (s : XT) : Option Bool :=
  (Tower.chZero p (fun _ ↦ NFC.mk f [0, 1]) (ctree tAs s.1)).bind fun z ↦
    if z then zDecB f base p ps tAs s.2 else termDecB f base p ps tAs s

/-- No other term of the list has the character of `s`. -/
def singleB (p : CPoly (NFC.NF f)) (tAs : List ME) (l : List XT) (s : XT) : Bool :=
  l.all fun t ↦ decide (t.1 = s.1) ||
    (Tower.chZero p (fun _ ↦ NFC.mk f [0, 1])
      (ctree tAs (List.zipWith (· - ·) t.1 s.1)) == some false)

end Dec

/-- The exponential nodes other than the base `exp a1`. -/
def xbNs (a1 e : UE) : List UE := (expNodes e).filter fun N ↦ !decide (N = UE.exp a1)

/-- An exponential `exp(i r)`, `r` a polynomial in `x` and the base with rational
coefficients. -/
def gateN (base : UE) : UE → Bool
  | .exp (.mul k r) => decide (k = UT.kap) && kfreeP base r
  | _ => false

/-- The polynomials in `x` over `ℚ(i)` of the arguments of the nodes free of the base. -/
def polysO (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (ns : List UE) :
    List (Option (CPoly (NFC.NF f))) :=
  ns.map fun N ↦ (expArg N).bind (polyK f UT.kap)

/-- **Sums of exponentials over `ℚ(i)(x)(v)`, the base `v = exp(a1)` given.** -/
def xbFor (a1 e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.exp a1) ||
          decide (s ∈ xbNs a1 e)) &&
        decide (UT.kap ∈ e.nodes) && decide (UE.exp a1 ∈ e.nodes) &&
        (xbNs a1 e).all (gateN (.exp a1)) && kfreeP .x a1 then
      (polyK fIae UT.kap a1).bind fun p ↦
        if isZero (CPoly.deriv p) then none
        else
          (argTrees (.exp a1) (xbNs a1 e)).bind fun tAs ↦
            (xparB (.exp a1) (xbNs a1 e) e).bind fun l ↦
              (allDec (decTB fIae (.exp a1) p (polysO fIae (xbNs a1 e)) tAs) (grpX l)).bind fun b ↦
                if b then some true
                else if (grpX l).any fun s ↦
                    decTB fIae (.exp a1) p (polysO fIae (xbNs a1 e)) tAs s == some false &&
                    (Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1]) (ctree tAs s.1) ==
                      some false) &&
                    singleB fIae p tAs (grpX l) s then some false
                else none
    else none
  else none

/-- The exponential nodes whose argument is a polynomial in `x` with rational coefficients. -/
def baseNodes (e : UE) : List UE :=
  (expNodes e).filter fun N ↦ match N with
    | .exp a => kfreeP .x a
    | _ => false

/-- **Sums of exponentials over `ℚ(i)(x)(v)`**: the nodes are `i = root(−1, 2)`, one base
`v = exp(a₁)` (`a₁ ∈ ℚ[x]`, not constant) and exponentials `exp(i r)`, `r ∈ ℚ[x, v]`; the
expression is a Laurent polynomial in these with coefficients in `ℚ(i)(x, v)`. *Elementary*
when every term is; *not elementary* when a term that is alone with its character is not. -/
def xbDecide (e : UE) : Option Bool :=
  match baseNodes e with
  | [.exp a1] => xbFor a1 e
  | _ => none

/-- **Sines and cosines of several arguments in `ℚ[x, eˣ]`** (`x cos(eˣ) cos x`): `runTrigN`
with `xbDecide`, when the expansion of the reading has at most 256 terms. -/
def tDecideXB (bs : List UE) (e : UTN) : Option Bool :=
  if xcount (e.read bs) ≤ 256 then runTrigN xbDecide bs e else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- `x` and `v = exp p(x)` are algebraically independent over the constants: the second
level. -/
lemma exp_inj₂ {R : Type*} [Field R] [Differential R] (ι : R →+* E) (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1)
    (inj₁ : ∀ P : R[X], eval₂ ι x P = 0 → P = 0) (v lv : E) (hv0 : v ≠ 0) (hv : v′ = lv * v)
    (hl : lv ∈ Differential.XP.PX x) (hl0 : lv ≠ 0) :
    ∀ P : (RatFunc R)[X], eval₂ (liftT ι x inj₁) v P = 0 → P = 0 := by
  intro P hP
  have htr := Differential.XB.transcendental_expBase x hx v lv hv0 hv hl hl0
  have hmem : ∀ z : RatFunc R, liftT ι x inj₁ z ∈ Differential.Fl x [] := by
    intro z
    rw [← RatFunc.num_div_denom z, map_div₀, liftT_algebraMap, liftT_algebraMap]
    exact div_mem (Differential.XP.PX_le_Fl x [] (eval₂_mem_PX ι hι x _))
      (Differential.XP.PX_le_Fl x [] (eval₂_mem_PX ι hι x _))
  obtain ⟨φ, hφ⟩ : ∃ φ : RatFunc R →+* Differential.Fl x [],
      ∀ z, ((φ z : Differential.Fl x []) : E) = liftT ι x inj₁ z :=
    ⟨(liftT ι x inj₁).codRestrict (Differential.Fl x []) hmem, fun _ ↦ rfl⟩
  have h1 : aeval v (P.map φ) = 0 := by
    have hcomp : (algebraMap (Differential.Fl x []) E).comp φ = liftT ι x inj₁ :=
      RingHom.ext fun z ↦ hφ z
    rw [aeval_def, eval₂_map, hcomp]
    exact hP
  have h2 := (transcendental_iff_injective.mp htr) (a₁ := P.map φ) (a₂ := 0)
    (by rw [h1, map_zero])
  exact Polynomial.map_injective φ φ.injective (by rw [h2, Polynomial.map_zero])

/-- `x` and `v = exp p(x)` are algebraically independent over `ℚ`. -/
lemma ev2_inj (x : E) (hx : x′ = 1) (v lv : E) (hv0 : v ≠ 0) (hv : v′ = lv * v)
    (hl : lv ∈ Differential.XP.PX x) (hl0 : lv ≠ 0) :
    ∀ P : ℚ[X][X], eval₂ ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v P = 0 → P = 0 := by
  intro P hP
  have htr := Differential.XB.transcendental_expBase x hx v lv hv0 hv hl hl0
  obtain ⟨φ, hφ⟩ : ∃ φ : ℚ[X] →+* Differential.Fl x [],
      ∀ p, ((φ p : Differential.Fl x []) : E) = aeval x p :=
    ⟨((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E).codRestrict (Differential.Fl x [])
      (fun p ↦ Differential.aeval_mem_Fl x [] p), fun _ ↦ rfl⟩
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h1 : aeval x p = 0 := by rw [← hφ p, hp]; rfl
    rw [aeval_def] at h1
    exact eval₂_x_inj (algebraMap ℚ E) (fun r ↦ by
      rw [eq_ratCast]
      exact Differential.deriv_ratCast_L r) x hx p h1
  have h1 : aeval v (P.map φ) = 0 := by
    have hcomp : (algebraMap (Differential.Fl x []) E).comp φ =
        ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) := RingHom.ext fun z ↦ hφ z
    rw [aeval_def, eval₂_map, hcomp]
    exact hP
  have h2 := (transcendental_iff_injective.mp htr) (a₁ := P.map φ) (a₂ := 0)
    (by rw [h1, map_zero])
  exact Polynomial.map_injective φ hφinj (by rw [h2, Polynomial.map_zero])

lemma argTrees_len (base : UE) : ∀ (ns : List UE) (tAs : List ME),
    argTrees base ns = some tAs → tAs.length = ns.length
  | [], tAs, h => by
    obtain rfl := Option.some.inj h
    rfl
  | N :: ns, tAs, h => by
    obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [argTrees_len base ns ts hts]

lemma argTrees_mem (base : UE) : ∀ (ns : List UE) (tAs : List ME),
    argTrees base ns = some tAs →
    ∀ N ∈ ns, ∃ a t, N = .exp a ∧ toMEkp UT.kap base base a = some t
  | [], _, _, N, hN => by cases hN
  | N₀ :: ns, tAs, h, N, hN => by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp hN with rfl | hN
    · exact ⟨a, t, expArg_some ha, ht⟩
    · exact argTrees_mem base ns ts hts N hN

/-- `v · l` is the derivative of the value of the tree `∑ vⱼ qⱼ`. -/
lemma ctree_deriv (x : E) (ρ : UE → E) (base : UE) (g : ℕ → E)
    (hg : ∀ (a : UE) (t : ME), toMEkp UT.kap base base a = some t → t.ev g = UE.val x ρ a) :
    ∀ (ns : List UE) (tAs : List ME), argTrees base ns = some tAs →
    ∀ v : List ℤ, ((ctree tAs v).ev g)′ = Differential.lin (gsOf x ρ ns) v
  | [], tAs, h, v => by
    obtain rfl := Option.some.inj h
    have h1 : (ctree [] v).ev g = ((0 : ℚ) : E) := by
      cases v <;> rfl
    rw [h1]
    simp [gsOf]
  | N :: ns, tAs, h, [] => by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 : (ctree (t :: ts) []).ev g = ((0 : ℚ) : E) := rfl
    rw [h1]
    simp [gsOf, Differential.lin]
  | N :: ns, tAs, h, k :: v => by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
    have ih := ctree_deriv x ρ base g hg ns ts hts v
    have h1 : (ctree (t :: ts) (k :: v)).ev g =
        (((k : ℤ) : ℚ) : E) * t.ev g + (ctree ts v).ev g := rfl
    have hk : ((((k : ℤ) : ℚ) : E))′ = 0 := Differential.deriv_ratCast_L _
    rw [h1, map_add, Derivation.leibniz, hk, ih, hg a t ht]
    simp only [gsOf, List.map_cons, Differential.lin_cons, ha, smul_eq_mul, mul_zero, add_zero]
    push_cast
    rfl

/-- `v · l` is the derivative of the polynomial `∑ vⱼ pⱼ` at `x`, when `qcombO` gives it. -/
lemma qcombO_lin (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (x : E) (ρ : UE → E)
    (ι : NFC.NF f →+* E) (hιg : ι (NFC.mk f [0, 1]) = ρ UT.kap) (hιc : ∀ r, (ι r)′ = 0)
    (hx : x′ = 1) : ∀ (ns : List UE) (v : List ℤ) (q : CPoly (NFC.NF f)),
    qcombO (polysO f ns) v = some q →
      Differential.lin (gsOf x ρ ns) v = eval₂ ι x (derivative (toPoly q))
  | [], v, q, h => by
    have h1 : q = [] := by
      simp only [polysO, List.map_nil, qcombO] at h
      exact (Option.some.inj h).symm
    rw [h1]
    simp [gsOf, CPoly.toPoly]
  | N :: ns, [], q, h => by
    have h1 : q = [] := by
      rcases hN : (expArg N).bind (polyK f UT.kap) with _ | p <;>
        simp only [polysO, List.map_cons, hN, qcombO] at h <;>
        exact (Option.some.inj h).symm
    rw [h1]
    simp [gsOf, Differential.lin, CPoly.toPoly]
  | N :: ns, k :: v, q, h => by
    rcases hN : (expArg N).bind (polyK f UT.kap) with _ | p
    · have h' : (if k = 0 then qcombO (polysO f ns) v else none) = some q := by
        simpa only [polysO, List.map_cons, hN, qcombO] using h
      split_ifs at h' with hk
      have ih := qcombO_lin f x ρ ι hιg hιc hx ns v q h'
      simp only [gsOf] at ih
      simp only [gsOf, List.map_cons, Differential.lin_cons, hk, Int.cast_zero, zero_mul,
        zero_add]
      exact ih
    · have h' : ((qcombO (polysO f ns) v).map fun q ↦ CPoly.add (CPoly.smul (k : NFC.NF f) p) q) =
          some q := by
        simpa only [polysO, List.map_cons, hN, qcombO] using h
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp h'
      obtain ⟨a, ha, hp⟩ := Option.bind_eq_some_iff.mp hN
      have ih := qcombO_lin f x ρ ι hιg hιc hx ns v q' hq'
      have hv := polyK_val x ρ f UT.kap ι hιg a p hp
      rw [toPoly_add, toPoly_smul, derivative_add, derivative_C_mul, eval₂_add, eval₂_mul,
        eval₂_C, ← ih, ← deriv_eval₂_const ι hιc x hx, ← hv, map_intCast]
      simp only [gsOf, List.map_cons, Differential.lin_cons, ha]

set_option maxHeartbeats 6400000 in
-- the number field `ℚ(i)` as a field of constants, the base, then the terms one by one
/-- **`xbFor` is correct** (the shape of `uDecideS_spec`). -/
theorem xbFor_spec (a1 e : UE) (ans : Bool) (h : xbFor a1 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xbFor at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hN
  obtain ⟨⟨⟨⟨hnodes0, hκm⟩, hbm⟩, hgate0⟩, hkf⟩ := hN
  have hκm : UT.kap ∈ e.nodes := of_decide_eq_true hκm
  have hbm : UE.exp a1 ∈ e.nodes := of_decide_eq_true hbm
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hdp
  obtain ⟨tAs, htAs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hlx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ns, hnsdef⟩ : ∃ ns : List UE, ns = xbNs a1 e := ⟨_, rfl⟩
  rw [← hnsdef] at hnodes0 hgate0 htAs hlx hb h
  have hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.exp a1 ∨ s ∈ ns := fun s hs ↦ by
    have h1 := List.all_eq_true.mp hnodes0 s hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    tauto
  have hgate : ∀ N ∈ ns, gateN (.exp a1) N = true := List.all_eq_true.mp hgate0
  have hnsm : ∀ N ∈ ns, N ∈ e.nodes := fun N hN ↦ by
    rw [hnsdef, xbNs] at hN
    have h1 := (List.mem_filter.mp hN).1
    rw [expNodes, List.mem_dedup] at h1
    exact (List.mem_filter.mp h1).1
  -- `i`
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ2 : ρ UT.kap ^ 2 = -1 := by rw [hκn]; push_cast; ring
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]
    push_cast at hκn
    linear_combination hκn
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  -- the base
  obtain ⟨v, hvdef⟩ : ∃ v : E, v = ρ (.exp a1) := ⟨_, rfl⟩
  obtain ⟨hτ₁, hv0'⟩ := hR.2.1 a1 hbm
  have hv0 : v ≠ 0 := by rw [hvdef]; exact hv0'
  have hav := polyK_val x ρ fIae UT.kap ι hιg a1 p hp
  obtain ⟨lv, hlvdef⟩ : ∃ lv : E, lv = eval₂ ι x (derivative (toPoly p)) := ⟨_, rfl⟩
  have hlv' : (UE.val x ρ a1)′ = lv := by
    rw [hlvdef, hav, deriv_eval₂_const ι hιc x hx]
  have hv : v′ = lv * v := by rw [hvdef, hτ₁, hlv']
  have hvι : v′ = eval₂ ι x (derivative (toPoly p)) * v := by rw [hv, hlvdef]
  have hl : lv ∈ Differential.XP.PX x := by
    rw [hlvdef]
    exact eval₂_mem_PX ι hιc x _
  have hl0 : lv ≠ 0 := by
    rw [hlvdef]
    intro h0
    have h1 := eval₂_x_inj ι hιc x hx _ h0
    rw [← toPoly_deriv] at h1
    rw [(CPoly.isZero_iff _).mpr h1] at hdp
    exact hdp rfl
  have hlp : ∃ q ∈ Differential.XP.PX x, q′ = lv :=
    ⟨UE.val x ρ a1, by rw [hav]; exact eval₂_mem_PX ι hιc x _, hlv'⟩
  have inj₁ : ∀ P : (NFC.NF fIae)[X], eval₂ ι x P = 0 → P = 0 := eval₂_x_inj ι hιc x hx
  have inj₂ := exp_inj₂ ι hιc x hx inj₁ v lv hv0 hv hl hl0
  have hinjQ := ev2_inj x hx v lv hv0 hv hl hl0
  -- rational polynomials in `x` and `v`
  have hlvS : lv ∈ SQ ({x, v} : Set E) := by
    have h1 : UE.val x ρ a1 ∈ SQ ({x} : Set E) :=
      kfreeP_mem x ρ .x ({x} : Set E) rfl (fun a ha ↦ by cases ha) a1 hkf
    have h2 := SQ_deriv ({x} : Set E) (fun t ht ↦ by
      rw [Set.mem_singleton_iff.mp ht, hx]
      exact one_mem _) h1
    rw [hlv'] at h2
    exact SQ_mono (by intro t ht; exact Or.inl ht) h2
  have hSd : ∀ z ∈ SQ ({x, v} : Set E), z′ ∈ SQ ({x, v} : Set E) := fun z hz ↦
    SQ_deriv _ (fun t ht ↦ by
      rcases ht with rfl | ht
      · rw [hx]
        exact one_mem _
      · rw [Set.mem_singleton_iff.mp ht, hv]
        exact mul_mem hlvS (Subring.subset_closure (Or.inl (Or.inr rfl)))) hz
  have hS_PXV : ∀ z ∈ SQ ({x, v} : Set E), z ∈ Differential.XB.PXV x v := by
    have hle : SQ ({x, v} : Set E) ≤ Differential.XB.PXV x v := by
      rw [SQ, Subring.closure_le]
      rintro w ((rfl | rfl) | ⟨q, rfl⟩)
      · exact Differential.XB.PX_le_PXV _ _ (Subring.subset_closure (Set.mem_insert _ _))
      · exact Subring.subset_closure (Set.mem_insert _ _)
      · exact Differential.XB.PX_le_PXV _ _ (Subring.subset_closure
          (Set.mem_insert_of_mem _ (Differential.deriv_ratCast_L q)))
    exact fun z hz ↦ hle hz
  have hS_RXV : ∀ z ∈ SQ ({x, v} : Set E), z ∈ Differential.XB.RXV x v := by
    have hle : SQ ({x, v} : Set E) ≤ (Differential.XB.RXV x v).toSubring := by
      rw [SQ, Subring.closure_le]
      rintro w ((rfl | rfl) | ⟨q, rfl⟩)
      · exact Subfield.subset_closure (Set.mem_insert _ _)
      · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact SubfieldClass.ratCast_mem (Differential.XB.RXV x v) q
    exact fun z hz ↦ hle hz
  have hκP : ρ UT.kap ∈ Differential.XB.PXV x v :=
    Differential.XB.PX_le_PXV _ _ (Subring.subset_closure (Set.mem_insert_of_mem _ hκ'))
  have hκR : ρ UT.kap ∈ Differential.XB.RXV x v :=
    Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hκ'))
  -- the generators
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → E, g = Tower.envA ι x v (fun _ ↦ NFC.mk fIae [0, 1]) := ⟨_, rfl⟩
  have hgv : ∀ (a : UE) (t : ME), toMEkp UT.kap (.exp a1) (.exp a1) a = some t →
      t.ev g = UE.val x ρ a := fun a t ht ↦ by
    rw [hgdef, hvdef]
    exact toMEkp_val x ρ UT.kap (.exp a1) (.exp a1) _ rfl rfl rfl hιg a t ht
  have hatm := argTrees_mem (.exp a1) ns tAs htAs
  have hnode : ∀ N ∈ ns, ρ N ≠ 0 ∧ ∃ tq : ME, (ρ N)′ = (tq.ev g)′ * ρ N := fun N hN ↦ by
    obtain ⟨a, t, rfl, ht⟩ := hatm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    exact ⟨h2, t, by rw [hgv a t ht, h1]⟩
  have hns0 : ∀ N ∈ ns, ρ N ≠ 0 := fun N hN ↦ (hnode N hN).1
  obtain ⟨gs, hgsdef⟩ : ∃ gs : List (E × E), gs = gsOf x ρ ns := ⟨_, rfl⟩
  have hgs1 : gs.map Prod.fst = ns.map ρ := by
    rw [hgsdef, gsOf, List.map_map]
    rfl
  have hgslen : gs.length = ns.length := by rw [hgsdef, gsOf, List.length_map]
  have hgsB : ∀ g' ∈ gs, (g'.1 ≠ 0 ∧ g'.1′ = g'.2 * g'.1 ∧ g'.2 ∈ Differential.XB.PXV x v ∧
      ∃ q ∈ Differential.XB.RXV x v, q′ = g'.2) ∧
      ∃ s ∈ SQ ({x, v} : Set E), g'.2 = ρ UT.kap * s := by
    intro g' hg'
    rw [hgsdef] at hg'
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hg'
    have hgN := hgate N hN
    obtain ⟨a, t, rfl, -⟩ := hatm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    match a, hgN with
    | .mul k r, hgN =>
      simp only [gateN, Bool.and_eq_true, decide_eq_true_eq] at hgN
      obtain ⟨rfl, hr⟩ := hgN
      have hrS : UE.val x ρ r ∈ SQ ({x, v} : Set E) :=
        kfreeP_mem x ρ (.exp a1) _ (Or.inl rfl) (fun a' ha' ↦ by
          rw [ha', ← hvdef]
          exact Subring.subset_closure (Or.inl (Or.inr rfl))) r hr
      have hval : UE.val x ρ (.mul UT.kap r) = ρ UT.kap * UE.val x ρ r := rfl
      have hd : (UE.val x ρ (.mul UT.kap r))′ = ρ UT.kap * (UE.val x ρ r)′ := by
        rw [hval, Derivation.leibniz, hκ']
        simp
      refine ⟨⟨h2, h1, ?_, UE.val x ρ (.mul UT.kap r), ?_, rfl⟩, (UE.val x ρ r)′, hSd _ hrS, ?_⟩
      · change (UE.val x ρ (.mul UT.kap r))′ ∈ _
        rw [hd]
        exact mul_mem hκP (hS_PXV _ (hSd _ hrS))
      · rw [hval]
        exact mul_mem hκR (hS_RXV _ hrS)
      · exact hd
  have hgs2 : ∀ g' ∈ gs, g'.1 ≠ 0 ∧ g'.1′ = g'.2 * g'.1 := fun g' hg' ↦
    ⟨(hgsB g' hg').1.1, (hgsB g' hg').1.2.1⟩
  have hspan : ∀ (c : List ℤ) (n : ℤ), Differential.lin gs c = n * lv → n = 0 := by
    intro c n hcn
    obtain ⟨s, hs, hlin⟩ := lin_kappa (SQ ({x, v} : Set E)) (ρ UT.kap) gs
      (fun g' hg' ↦ (hgsB g' hg').2) c
    rw [hlin] at hcn
    exact kappa_span x v (ρ UT.kap) hκ2 hinjQ s lv hs hlvS hl0 n hcn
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
  have hts : ∀ u ∈ ns.map ρ, u ≠ 0 ∧ ∃ tq : ME, u′ = (tq.ev g)′ * u := fun u hu ↦ by
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu
    exact hnode N hN
  -- the Laurent polynomial
  obtain ⟨x1, x2⟩ := xparB_spec x ρ (.exp a1) ns hns0 e l hlx
  obtain ⟨g1, g2, g3⟩ := grpXB_spec x ρ (.exp a1) ns l x1
  obtain ⟨l', hl'def⟩ : ∃ l' : List XT, l' = grpX l := ⟨_, rfl⟩
  rw [← hl'def] at g1 g2 g3 hb h
  have hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum := by rw [x2, g3]
  have htv : ∀ s : XT, Differential.XP.termVal' gs (s.1, UE.val x ρ s.2) = tvx x ρ ns s :=
    fun s ↦ by
      rw [Differential.XP.termVal', tvx, hgsdef, mono_gsOf]
  -- the characters
  have hcd : ∀ c : List ℤ, ((ctree tAs c).ev g)′ = Differential.lin gs c := fun c ↦ by
    rw [hgsdef]
    exact ctree_deriv x ρ (.exp a1) g hgv ns tAs htAs c
  have hm0 : ∀ c : List ℤ, Differential.mono gs c ≠ 0 := fun c ↦ by
    rw [hgsdef, mono_gsOf]
    exact monoV_ne_zero _ _ fun u hu ↦ (hts u hu).1
  have hmd : ∀ c : List ℤ, (Differential.mono gs c)′ =
      ((ctree tAs c).ev g)′ * Differential.mono gs c := fun c ↦ by
    rw [Differential.XP.mono_deriv' gs c hgs2, hcd]
  have hch : ∀ (c : List ℤ) (bz : Bool), Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1]) (ctree tAs c) = some bz →
      (bz = true ↔ Differential.lin gs c = 0) := fun c bz hbz ↦ by
    rw [← hcd c, hgdef]
    exact Tower.chZero_spec (R := NFC.NF fIae) (L := E) (fun _ ↦ rfl) p (fun _ ↦ NFC.mk fIae [0, 1]) _ bz hbz ι x v
      (Differential.mono gs c) hιc hx inj₁ inj₂ hvι (by rw [← hgdef]; exact hmd c) (hm0 c)
  have hvc : ∀ (c : UE) (t : ME) (t₂ : E), toMEb (.exp a1) c = some t →
      t.ev (Tower.envEE ι x v t₂ (fun _ ↦ NFC.mk fIae [0, 1])) = UE.val x ρ c := fun c t t₂ ht ↦ by
    rw [hvdef]
    exact toMEb_val x ρ (.exp a1) _ rfl rfl hιg c t ht
  -- a tree over `x`, `v` and a monomial of the exponentials
  have hlinq := qcombO_lin fIae x ρ ι hιg hιc hx ns
  have hGA : ∀ (c : List ℤ) (t : ME) (b' : Bool), termDecA fIae p tAs c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold termDecA at hb'
    obtain ⟨a, ha, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    split_ifs at hb' with hcert
    obtain rfl := Option.some.inj hb'
    exact Tower.decide3_expArgExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (fun _ ↦ rfl) p (fun _ ↦ NFC.mk fIae [0, 1]) (ctree tAs c) a ha hcert
      hC hconst ι x v (Differential.mono gs c) hιc hx hvι hv0
      (by rw [← hgdef]; exact hmd c) (hm0 c) (ns.map ρ)
      (by rw [← hgdef]; exact hts) (genT _) t
  have hGE : ∀ (c : List ℤ) (t : ME) (b' : Bool),
      termDecE fIae p (polysO fIae ns) c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold termDecE at hb'
    obtain ⟨q, hq, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    split_ifs at hb' with hcert
    obtain rfl := Option.some.inj hb'
    exact Tower.decide3_expExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (fun _ ↦ rfl) p q (fun _ ↦ NFC.mk fIae [0, 1]) hcert
      hC hconst ι x v (Differential.mono gs c) hιc hx hvι hv0
      (by rw [Differential.XP.mono_deriv' gs c hgs2, hgsdef, hlinq c q hq]) (hm0 c) (ns.map ρ)
      (by rw [← hgdef]; exact hts) (genT _) t
  have hGG : ∀ (c : List ℤ) (t : ME) (b' : Bool),
      termDecG fIae p (polysO fIae ns) tAs c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold termDecG at hb'
    rcases h1 : termDecA fIae p tAs c t with _ | b1
    · rw [h1] at hb'
      exact hGE c t b' hb'
    · rw [h1] at hb'
      obtain rfl := Option.some.inj hb'
      exact hGA c t _ h1
  -- a term free of the base
  have hFx : ∀ F : IntermediateField Kc E, x ∈ F → ∀ P : (NFC.NF fIae)[X], eval₂ ι x P ∈ F :=
    fun F hxF P ↦ by
      rw [eval₂_eq_sum_range]
      refine sum_mem fun i _ ↦ mul_mem ?_ (pow_mem hxF i)
      obtain ⟨k, hk⟩ := hconst _ (hιc (P.coeff i))
      rw [← hk]
      exact F.algebraMap_mem k
  have hFg : ∀ F : IntermediateField Kc E, x ∈ F → v ∈ F → ∀ tq : ME, tq.ev g ∈ F :=
    fun F hxF hvF tq ↦ Tower.ev_mem_subfield F.toSubfield g (fun i ↦ by
      rw [hgdef]
      match i with
      | 0 => exact hxF
      | 1 => exact hvF
      | 2 => exact hvF
      | n + 3 =>
        obtain ⟨k, hk⟩ := hconst _ (hιc (NFC.mk fIae [0, 1]))
        change ι (NFC.mk fIae [0, 1]) ∈ F
        rw [← hk]
        exact F.algebraMap_mem k) tq
  have hchain : ∀ (t : E) (ns' : List UE), (∀ N ∈ ns', N ∈ ns) →
      Tower.ExpChain Kc x t (ns'.map ρ ++ [v]) := by
    intro t ns'
    induction ns' with
    | nil =>
      intro _
      refine ⟨trivial, hv0, UE.val x ρ a1, ?_, by rw [hlv']; exact hv⟩
      rw [hav]
      exact hFx _ (subset_adjoin Kc _ (Or.inl (Or.inl rfl))) _
    | cons N ns' ih =>
      intro hsub
      obtain ⟨hN0, tq, htq⟩ := hnode N (hsub N (List.mem_cons_self ..))
      refine ⟨ih fun N' hN' ↦ hsub N' (List.mem_cons_of_mem _ hN'), hN0, tq.ev g, ?_, htq⟩
      exact hFg _ (subset_adjoin Kc _ (Or.inl (Or.inl rfl)))
        (subset_adjoin Kc _ (Or.inr (List.mem_append_right _ (List.mem_singleton_self _)))) tq
  have genX : ∀ t : E, ∀ z : E,
      z ∈ adjoin Kc (({x, t} : Set E) ∪ {u | u ∈ ns.map ρ ++ [v]}) := by
    intro t z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · obtain ⟨k, hk⟩ := hconst _ hκ'
        rw [← hk]
        exact IntermediateField.algebraMap_mem _ k
      · rw [← hvdef]
        exact subset_adjoin Kc _ (Or.inr (List.mem_append_right _ (List.mem_singleton_self _)))
      · exact subset_adjoin Kc _ (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hs')))
  have hX : ∀ (s : XT) (b' : Bool), termDecX fIae (polysO fIae ns) s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    unfold termDecX at hb'
    obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    obtain ⟨q, hq, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    split_ifs at hb' with hda
    obtain rfl := Option.some.inj hb'
    have key := Tower.decideExp_chain (R := NFC.NF fIae) (Kc := Kc) (E := E) (fun _ ↦ rfl)
      q hda hC hconst ι x (Differential.mono gs s.1) hιc hx
      (by rw [Differential.XP.mono_deriv' gs s.1 hgs2, hgsdef, hlinq s.1 q hq]) (hm0 s.1)
      (ns.map ρ ++ [v]) (hchain _ ns fun _ h ↦ h) (genX _)
      (fun _ ↦ NFC.mk fIae [0, 1]) (ME.mul t (ME.atom 1))
    have hv' : (ME.mul t (ME.atom 1)).ev (Tower.envE ι x (Differential.mono gs s.1)
        fun _ ↦ NFC.mk fIae [0, 1]) = tvx x ρ ns s := by
      rw [ME.ev, toMEc_val x ρ _ rfl hιg s.2 t ht, tvx, hgsdef, mono_gsOf]
      rfl
    rw [hv'] at key
    exact key
  -- a coefficient alone
  have hZ : ∀ (c : UE) (bz : Bool), zDecB fIae (.exp a1) p (polysO fIae ns) tAs c = some bz →
      (HasElementaryIntegral (UE.val x ρ c) ↔ bz = true) := by
    intro c bz hbz
    unfold zDecB at hbz
    obtain ⟨t, ht, hbz⟩ := Option.bind_eq_some_iff.mp hbz
    obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some hbz
    have key := hGG u t bz hu
    rw [hvc c t _ ht] at key
    exact key
  -- one term
  have hT : ∀ s ∈ l', ∀ b' : Bool,
      decTB fIae (.exp a1) p (polysO fIae ns) tAs s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s _ b' hb'
    unfold decTB at hb'
    obtain ⟨z, hz, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    have hzc := hch s.1 z hz
    split_ifs at hb' with hzt
    · -- the monomial is a constant
      have hK' : (Differential.mono gs s.1)′ = 0 := by
        rw [Differential.XP.mono_deriv' gs s.1 hgs2, hzc.mp hzt, zero_mul]
      have hval : tvx x ρ ns s = Differential.mono gs s.1 * UE.val x ρ s.2 := by
        rw [tvx, hgsdef, mono_gsOf, mul_comm]
      rw [hval, ← hZ s.2 b' hb']
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1.const_mul _ hK'⟩
      have h3 := h1.const_mul (Differential.mono gs s.1)⁻¹ (by
        rw [Derivation.leibniz_inv, hK', smul_zero])
      rwa [← mul_assoc, inv_mul_cancel₀ (hm0 s.1), one_mul] at h3
    · unfold termDecB at hb'
      have hB1 : ∀ b₁ : Bool, ((toMEb (.exp a1) s.2).bind fun t ↦
          termDecG fIae p (polysO fIae ns) tAs s.1 (ME.mul t (ME.atom 2))) = some b₁ →
          (HasElementaryIntegral (tvx x ρ ns s) ↔ b₁ = true) := by
        intro b₁ hb₁
        obtain ⟨t, ht, hb₁⟩ := Option.bind_eq_some_iff.mp hb₁
        have key := hGG s.1 (ME.mul t (ME.atom 2)) b₁ hb₁
        have hv' : (ME.mul t (ME.atom 2)).ev (Tower.envEE ι x v (Differential.mono gs s.1)
            (fun _ ↦ NFC.mk fIae [0, 1])) = tvx x ρ ns s := by
          rw [ME.ev, hvc s.2 t _ ht, tvx, hgsdef, mono_gsOf]
          rfl
        rw [hv'] at key
        exact key
      rcases h1 : ((toMEb (.exp a1) s.2).bind fun t ↦
          termDecG fIae p (polysO fIae ns) tAs s.1 (ME.mul t (ME.atom 2))) with _ | b1
      · rw [h1] at hb'
        exact hX s b' hb'
      · rw [h1] at hb'
        obtain rfl := Option.some.inj hb'
        exact hB1 _ h1
  have hA := allDec_spec (decTB fIae (.exp a1) p (polysO fIae ns) tAs)
    (fun s ↦ HasElementaryIntegral (tvx x ρ ns s)) l' b hb hT
  split_ifs at h with hbt hany
  · -- every term is elementary
    obtain rfl := Option.some.inj h
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rw [hvale]
    exact hei_list_sum _ l' (hA.mp hbt)
  · -- a term alone with its character is not elementary
    obtain rfl := Option.some.inj h
    refine ⟨fun h0 ↦ (by cases h0), fun hE ↦ ?_⟩
    exfalso
    obtain ⟨s, hs, hs'⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hs'
    obtain ⟨⟨hsd, hsz⟩, hsing⟩ := hs'
    have hsz' : Differential.lin gs s.1 ≠ 0 := fun h0 ↦ by
      have := (hch s.1 false hsz).mpr h0
      cases this
    -- the terms grouped by character
    obtain ⟨G, c1, c2, c3, -, c5⟩ := Differential.XB.exists_class_groups_S
      (Differential.XB.RXV x v)
      (fun c hc ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc)))
      gs hgs2 (l'.map fun s : XT ↦ (s.1, UE.val x ρ s.2))
      (fun q hq ↦ by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hq
        obtain ⟨-, t, ht⟩ := g1 s' hs'
        rw [hvdef]
        exact toMEb_RXV x ρ (.exp a1) hκ' s'.2 t ht)
      (by
        rw [List.map_map]
        exact g2)
    have hsumG : (G.map (Differential.XP.termVal' gs)).sum = UE.val x ρ e := by
      rw [c3, List.map_map, hvale]
      congr 1
      exact List.map_congr_left fun s' _ ↦ htv s'
    have hwG : (s.1, UE.val x ρ s.2) ∈ G := by
      refine c5 _ (List.mem_map.mpr ⟨s, hs, rfl⟩) fun q hq hc ↦ ?_
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hq
      have h1 := List.all_eq_true.mp hsing s' hs'
      rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      rcases h1 with h1 | h1
      · have := List.inj_on_of_nodup_map g2 hs' hs h1
        rw [this]
      · exfalso
        simp only at hc
        have h2 : Differential.lin gs (List.zipWith (· - ·) s'.1 s.1) = 0 := by
          rw [Differential.lin_sub gs s'.1 s.1 (by rw [hgslen]; exact (g1 s' hs').1)
            (by rw [hgslen]; exact (g1 s hs).1), hc, sub_self]
        have := (hch _ false h1).mpr h2
        cases this
    have hmain := Differential.XB.hasElementaryIntegral_term_of_sum_expBase x hx v lv hv0 hv hl
      hl0 hlp gs (fun g' hg' ↦ (hgsB g' hg').1) hspan gen G c2 c1
      (s.1, UE.val x ρ s.2) hwG hsz' (by rw [hsumG]; exact hE)
    rw [htv] at hmain
    have := (hT s hs false hsd).mp hmain
    cases this

/-- **`xbDecide` is correct** (the shape of `uDecideS_spec`). -/
theorem xbDecide_spec (e : UE) (ans : Bool) (h : xbDecide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xbDecide at h
  split at h
  · exact xbFor_spec _ e ans h hC hconst x ρ hx hR hG
  · cases h

theorem xbDecide_ok : UOK xbDecide :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    xbDecide_spec e₀ ans h hC hconst x ρ hx hR hG

/-- **Sines and cosines of several arguments in `ℚ[x, eˣ]`**: an answer of `tDecideXB` is the
decision, in every differential field generated over its constants by `x`, the values `S j`,
`C j` of the sines and the cosines of the arguments `bⱼ` (`Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`,
`Sⱼ² + Cⱼ² = 1`) and the values of the other nodes; the reading through `exp(i bⱼ)` and the
splitting into terms over `ℚ(i)(x)(eˣ)` are inside the theorem. -/
theorem tDecideXB_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideXB bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXB at h
  split_ifs at h
  exact runTrigN_spec xbDecide xbDecide_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Spec

theorem tDecideXB_tok : TOK tDecideXB :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideXB_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
