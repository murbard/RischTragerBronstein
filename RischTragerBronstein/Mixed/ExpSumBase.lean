import RischTragerBronstein.Mixed.ExpPolyDep

/-!
# Sums of exponentials over a base field: the integral splits term by term

`ExpPolySum.lean` and `ExpPolyDep.lean` split `∑ₖ aₖ t^{eₖ}` when the coefficients `aₖ` are in
`C(x)` and the logarithmic derivatives of the generators are polynomials in `x`. Here `C(x)` is
replaced by a **base field** `B = C(x)(b₁)…(b_r)` (`Fl x bs`), a differential subfield of the
elementary extension: the generators `tᵢ ≠ 0` have `tᵢ′ = lᵢ tᵢ` with `lᵢ = pᵢ′`, `pᵢ ∈ B`, the
`lᵢ` in a subgroup `A ⊆ B` such that `e′ = μ e` has no non-zero solution in `B` for
`μ ∈ A`, `μ ≠ 0` (`BaseOK`). For `B = C(x)` and `A` the polynomials this is the setting of
`ExpPolySum.lean`; for `B = C(x)(eˣ)` see `ExpSumBaseExp.lean`.

* `hom_zero_b`: in `B(tₙ)…(t₁)`, `e′ = μ e` with `μ ∈ A` outside the `ℤ`-span of the `lᵢ` forces
  `e = 0`;
* `rde_split_b`, `liou_split_b`: the Risch equation and a Liouville relation split, for
  generators without integer relation;
* **`liou_split_dep`**: a Liouville relation `∑ₖ aₖ t^{eₖ} = ∑ cᵢ uᵢ′/uᵢ + v′` in
  `B(tₙ)…(t₁)`, arbitrary generators, the terms with pairwise distinct characters `eₖ · l`:
  for every term of non-zero character there is `y ∈ B` with `y′ + (eₖ · l) y = aₖ`.
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace XB

open XP

section Tower

variable {E : Type*} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

variable (x : E) (bs : List E) (A : AddSubgroup E)

/-- The base field `Fl x bs` with the group `A` of the admissible logarithmic derivatives. -/
structure BaseOK : Prop where
  closed : DerivClosed (Fl x bs)
  sub : ∀ μ ∈ A, μ ∈ Fl x bs
  hom : ∀ μ ∈ A, μ ≠ 0 → ∀ e ∈ Fl x bs, e′ = μ * e → e = 0

/-- The generators with their logarithmic derivatives: `t ≠ 0`, `t′ = l t`, `l ∈ A`, `l = p′`
with `p` in the base field. -/
def GenB (gs : List (E × E)) : Prop :=
  ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 ∧ g.2 ∈ A ∧ ∃ p ∈ Fl x bs, p′ = g.2

lemma nmul_mem {A : AddSubgroup E} {a : E} (ha : a ∈ A) (n : ℕ) : (n : E) * a ∈ A := by
  rw [← nsmul_eq_mul]
  exact A.nsmul_mem ha n

lemma zmul_mem {A : AddSubgroup E} {a : E} (ha : a ∈ A) (n : ℤ) : (n : E) * a ∈ A := by
  rw [← zsmul_eq_mul]
  exact A.zsmul_mem ha n

lemma base_le : ∀ (ts : List E) {a : E}, a ∈ Fl x bs → a ∈ Fl x (ts ++ bs)
  | [], _, h => h
  | _ :: ts, _, h => (le_sup_left : Fl x (ts ++ bs) ≤ _) (base_le ts h)

lemma mono_mem_b : ∀ (gs : List (E × E)) (e : List ℤ), mono gs e ∈ Fl x (gs.map Prod.fst ++ bs)
  | [], e => by rw [mono_nil]; exact one_mem _
  | g :: gs, [] => by
    have h : mono (g :: gs) [] = 1 := by simp [mono]
    rw [h]
    exact one_mem _
  | g :: gs, k :: e => by
    rw [mono_cons]
    refine mul_mem (zpow_mem ?_ k)
      ((le_sup_left : Fl x (gs.map Prod.fst ++ bs) ≤ _) (mono_mem_b gs e))
    exact (le_sup_right : _ ≤ Fl x (gs.map Prod.fst ++ bs) ⊔ _) (mem_adjoin_simple_self _ g.1)

lemma Fl_le_of_mem (ts' : List E) : ∀ ts : List E, (∀ t ∈ ts, t ∈ Fl x (ts' ++ bs)) →
    Fl x (ts ++ bs) ≤ Fl x (ts' ++ bs)
  | [], _ => fun _ ha ↦ base_le x bs ts' ha
  | t :: ts, h => by
    change Fl x (ts ++ bs) ⊔ (constants E)⟮t⟯ ≤ _
    exact sup_le (Fl_le_of_mem ts' ts fun u hu ↦ h u (List.mem_cons_of_mem _ hu))
      (adjoin_simple_le_iff.mpr (h t (List.mem_cons_self ..)))

variable {x bs A}

/-- `B(tₙ)…(t₁)` is a differential subfield. -/
lemma derivClosed_FlB (hB : BaseOK x bs A) : ∀ gs : List (E × E), GenB x bs A gs →
    DerivClosed (Fl x (gs.map Prod.fst ++ bs))
  | [], _ => hB.closed
  | g :: gs, hgs => by
    change DerivClosed (Fl x (gs.map Prod.fst ++ bs) ⊔ (constants E)⟮g.1⟯)
    refine (derivClosed_FlB hB gs (fun h hh ↦ hgs h (List.mem_cons_of_mem _ hh))).adjoin g.1 ?_
    obtain ⟨-, ht, hl, -⟩ := hgs g (List.mem_cons_self ..)
    rw [ht]
    exact mul_mem ((le_sup_left : Fl x (gs.map Prod.fst ++ bs) ≤ _)
        (base_le x bs _ (hB.sub _ hl)))
      ((le_sup_right : _ ≤ Fl x (gs.map Prod.fst ++ bs) ⊔ _) (mem_adjoin_simple_self _ g.1))

/-! ### Induction on the tower -/

set_option maxHeartbeats 1600000 in
/-- **No exponential outside the span**: in `B(tₙ)…(t₁)`, `e′ = μ e` with `μ ∈ A` outside the
`ℤ`-span of the `lᵢ` forces `e = 0`. -/
theorem hom_zero_b (hB : BaseOK x bs A) : ∀ gs : List (E × E), GenB x bs A gs → Ind gs →
    ∀ μ : E, μ ∈ A → Out gs μ → ∀ e ∈ Fl x (gs.map Prod.fst ++ bs), e′ = μ * e → e = 0
  | [], _, _, μ, hμ, hout, e, he, h =>
    hB.hom μ hμ (fun h0 ↦ hout [] rfl (by simp [h0])) e he h
  | g :: gs, hgs, hind, μ, hμ, hout, e, he, h => by
    have hgs' : GenB x bs A gs := fun h hh ↦ hgs h (List.mem_cons_of_mem _ hh)
    have ih := hom_zero_b hB gs hgs' (ind_cons hind)
    obtain ⟨ht0, ht, hl, -⟩ := hgs g (List.mem_cons_self ..)
    set M := Fl x (gs.map Prod.fst ++ bs) with hM
    have hcl : DerivClosed M := derivClosed_FlB hB gs hgs'
    let _ : Differential M := differentialOfDerivClosed hcl
    have _ : DifferentialAlgebra M E := differentialAlgebra_of_derivClosed hcl
    have _ : CharZero M := ⟨fun a b hab ↦ by exact_mod_cast congrArg Subtype.val hab⟩
    set η : M := ⟨g.2, base_le x bs _ (hB.sub _ hl)⟩ with hη
    have ht' : g.1′ = algebraMap M E η * g.1 := ht
    have htr : Transcendental M g.1 := transcendental_exponential η ht0 ht' fun n hn b hb ↦ by
      have hb' := congrArg Subtype.val hb
      rw [coe_deriv_of_derivClosed] at hb'
      refine Subtype.ext (ih ((n : E) * g.2) (nmul_mem hl n)
        (by have := out_of_ind hind n (by exact_mod_cast hn); simpa using this) b b.2 ?_)
      rw [hb']
      rfl
    have hmem : ∀ z : E, z ∈ Fl x ((g :: gs).map Prod.fst ++ bs) ↔
        z ∈ (M⟮g.1⟯ : IntermediateField M E) := fun z ↦ by
      rw [List.map_cons, List.cons_append, Fl, ← restrictScalars_adjoin_eq_sup,
        mem_restrictScalars]
    have hconst : ∀ z ∈ (M⟮g.1⟯ : IntermediateField M E), z′ = 0 → z ∈ Set.range (algebraMap M E) :=
      fun z _ hz ↦ ⟨⟨z, const_mem_Fl x _ hz⟩, rfl⟩
    set gM : M := ⟨-μ, base_le x bs _ (hB.sub _ (neg_mem hμ))⟩ with hgM
    obtain ⟨Y, hY, hYk⟩ := stepCore (F := M) g.1 htr η ht' hconst gM (fun r hr e' he' h0 ↦ by
        apply he'
        have h1 := congrArg Subtype.val h0
        refine Subtype.ext (ih (μ + r * g.2) (add_mem hμ (nmul_mem hl r))
          (by have := out_cons hout (-(r : ℤ)); simpa using this) e' e'.2 ?_)
        change (e' : E)′ + (-μ - ((r : M) : E) * g.2) * e' = 0 at h1
        push_cast at h1
        linear_combination h1)
      e ((hmem e).mp he) 0 0 (by
        rw [map_zero, zero_div]
        change e′ + (-μ) * e = 0
        rw [h]; ring)
    have hY0 : Y = 0 := by
      ext k
      have h1 := congrArg Subtype.val (hYk k)
      rw [coeff_zero] at h1
      change ((Y.coeff k : M) : E)′ + (-μ + (((k : M) : E) - ((0 : ℕ) : M)) * g.2) *
        (Y.coeff k : E) = 0 at h1
      push_cast at h1
      rw [coeff_zero]
      have h2 := ih (μ - k * g.2) (sub_mem hμ (nmul_mem hl k))
        (by have := out_cons hout (k : ℤ); simpa using this) _ (Y.coeff k).2
        (by linear_combination h1)
      exact h2
    rw [hY, hY0, map_zero, zero_div]

/-! ### Laurent polynomials with coefficients in the base field -/

lemma peel_b (g₀ : E × E) (gs : List (E × E)) (terms : List (List ℤ × E))
    (hterms : ∀ p ∈ terms, p.1.length = gs.length + 1 ∧ p.2 ∈ Fl x bs)
    (hnd : (terms.map Prod.fst).Nodup) :
    (∀ q ∈ peelL' gs terms, q.2 ∈ Fl x (gs.map Prod.fst ++ bs)) ∧
    (∀ q ∈ peelL' gs terms, 0 ≤ q.1 + peelM' terms) ∧
    (terms.map (termVal' (g₀ :: gs))).sum =
      ((peelL' gs terms).map fun q ↦ q.2 * g₀.1 ^ q.1).sum ∧
    ∀ j₀ : ℤ,
      (((peelL' gs terms).filter fun q ↦ q.1 = j₀).map Prod.snd).sum =
        ((peelT' j₀ terms).map (termVal' gs)).sum ∧
      (∀ p ∈ peelT' j₀ terms, p.1.length = gs.length ∧ p.2 ∈ Fl x bs) ∧
      ((peelT' j₀ terms).map Prod.fst).Nodup ∧
      ∀ w ∈ terms, ∀ wt : List ℤ, w.1 = j₀ :: wt →
        (wt, w.2) ∈ peelT' j₀ terms ∧ 0 ≤ j₀ + peelM' terms := by
  have hpos : ∀ q ∈ peelL' gs terms, 0 ≤ q.1 + peelM' terms := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have : (p.1.headD 0).natAbs ≤ peelM' terms :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
    simp only
    omega
  refine ⟨?_, hpos, ?_, fun j₀ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact mul_mem (base_le x bs _ (hterms p hp).2) (mono_mem_b x bs gs _)
  · rw [peelL', List.map_map]
    congr 1
    refine List.map_congr_left fun p hp ↦ ?_
    have hlen := (hterms p hp).1
    rcases hp' : p.1 with _ | ⟨j, e⟩
    · rw [hp'] at hlen; simp at hlen
    · simp only [Function.comp_apply, termVal', hp', mono_cons, List.headD_cons, List.tail_cons]
      ring
  · rw [peelL', peelT', List.filter_map, List.map_map, List.map_map]
    rfl
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hq' := (List.mem_filter.mp hq).1
    refine ⟨?_, (hterms q hq').2⟩
    simp [(hterms q hq').1]
  · have hsub : ((terms.filter fun p ↦ p.1.headD 0 = j₀).map Prod.fst).Nodup :=
      (List.filter_sublist.map Prod.fst).nodup hnd
    rw [peelT', List.map_map]
    have e1 : (Prod.fst ∘ fun p : List ℤ × E ↦ (p.1.tail, p.2)) = List.tail ∘ Prod.fst := rfl
    rw [e1, ← List.map_map]
    refine hsub.map_on fun a ha b hb hab ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    have hp1 := List.mem_filter.mp hp
    have hq1 := List.mem_filter.mp hq
    have hpl := (hterms p hp1.1).1
    have hql := (hterms q hq1.1).1
    simp only [decide_eq_true_eq] at hp1 hq1
    rcases hp' : p.1 with _ | ⟨i, e⟩
    · rw [hp'] at hpl; simp at hpl
    rcases hq' : q.1 with _ | ⟨i', e'⟩
    · rw [hq'] at hql; simp at hql
    rw [hp'] at hp1 hab
    rw [hq'] at hq1 hab
    simp only [List.headD_cons] at hp1 hq1
    simp only [List.tail_cons] at hab
    rw [hp1.2, hq1.2, hab]
  · intro w hw wt hwj
    refine ⟨List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, by simp [hwj]⟩, by simp [hwj]⟩, ?_⟩
    have := hpos (j₀, termVal' gs (wt, w.2)) (List.mem_map.mpr ⟨w, hw, by simp [hwj]⟩)
    simpa using this

/-! ### The Risch equation: a Laurent right-hand side, coefficientwise -/

set_option maxHeartbeats 3200000 in
/-- **The Risch equation splits**: in `B(tₙ)…(t₁)`, if `z′ + g z = ∑ₖ aₖ t^{eₖ}` (distinct
`eₖ`, `aₖ ∈ B`) with `g ∈ A` outside `−(ℤ-span of the lᵢ)`, then for every `k` there is `y ∈ B`
with `y′ + (g + eₖ · l) y = aₖ`. -/
theorem rde_split_b (hB : BaseOK x bs A) : ∀ gs : List (E × E), GenB x bs A gs → Ind gs →
    ∀ g : E, g ∈ A → Out gs (-g) →
    ∀ terms : List (List ℤ × E),
      (∀ p ∈ terms, p.1.length = gs.length ∧ p.2 ∈ Fl x bs) → (terms.map Prod.fst).Nodup →
      ∀ w ∈ terms, ∀ z ∈ Fl x (gs.map Prod.fst ++ bs),
        z′ + g * z = (terms.map (termVal' gs)).sum →
        ∃ y ∈ Fl x bs, y′ + (g + lin gs w.1) * y = w.2
  | [], _, _, g, _, _, terms, hterms, hnd, w, hw, z, hz, hzeq => by
    have hall : ∀ p ∈ terms, p.1 = [] := fun p hp ↦ List.length_eq_zero_iff.mp (hterms p hp).1
    have hsum : (terms.map (termVal' [])).sum = termVal' [] w := by
      rcases terms with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hw
      · simp only [List.mem_singleton] at hw
        subst hw
        simp
      · exfalso
        have ha := hall a (by simp)
        have hb := hall b (by simp)
        simp [ha, hb] at hnd
    rw [hsum] at hzeq
    refine ⟨z, hz, ?_⟩
    simpa [termVal'] using hzeq
  | g₀ :: gs, hgs, hind, g, hg, hout, terms, hterms, hnd, w, hw, z, hz, hzeq => by
    have hgs' : GenB x bs A gs := fun h hh ↦ hgs h (List.mem_cons_of_mem _ hh)
    have hom := hom_zero_b hB gs hgs' (ind_cons hind)
    obtain ⟨ht0, ht, hl, -⟩ := hgs g₀ (List.mem_cons_self ..)
    set M := Fl x (gs.map Prod.fst ++ bs) with hM
    have hcl : DerivClosed M := derivClosed_FlB hB gs hgs'
    let _ : Differential M := differentialOfDerivClosed hcl
    have _ : DifferentialAlgebra M E := differentialAlgebra_of_derivClosed hcl
    have _ : CharZero M := ⟨fun a b hab ↦ by exact_mod_cast congrArg Subtype.val hab⟩
    set η : M := ⟨g₀.2, base_le x bs _ (hB.sub _ hl)⟩ with hη
    have ht' : g₀.1′ = algebraMap M E η * g₀.1 := ht
    have htr : Transcendental M g₀.1 := transcendental_exponential η ht0 ht' fun n hn b hb ↦ by
      have hb' := congrArg Subtype.val hb
      rw [coe_deriv_of_derivClosed] at hb'
      refine Subtype.ext (hom ((n : E) * g₀.2) (nmul_mem hl n)
        (by have := out_of_ind hind n (by exact_mod_cast hn); simpa using this) b b.2 ?_)
      rw [hb']
      rfl
    have hmem : ∀ z : E, z ∈ Fl x ((g₀ :: gs).map Prod.fst ++ bs) ↔
        z ∈ (M⟮g₀.1⟯ : IntermediateField M E) := fun z ↦ by
      rw [List.map_cons, List.cons_append, Fl, ← restrictScalars_adjoin_eq_sup,
        mem_restrictScalars]
    have hconst : ∀ z ∈ (M⟮g₀.1⟯ : IntermediateField M E), z′ = 0 →
        z ∈ Set.range (algebraMap M E) :=
      fun z _ hz ↦ ⟨⟨z, const_mem_Fl x _ hz⟩, rfl⟩
    -- the witness
    have hwlen := (hterms w hw).1
    obtain ⟨j₀, wt, hwj⟩ : ∃ j₀ wt, w.1 = j₀ :: wt := by
      rcases hw' : w.1 with _ | ⟨j₀, wt⟩
      · rw [hw'] at hwlen; simp at hwlen
      · exact ⟨j₀, wt, rfl⟩
    obtain ⟨hlM, hpos, hrhs, hpeel⟩ := peel_b (x := x) (bs := bs) g₀ gs terms
      (fun p hp ↦ ⟨by simpa using (hterms p hp).1, (hterms p hp).2⟩) hnd
    obtain ⟨hsum, hterms', hnd', hwmem⟩ := hpeel j₀
    obtain ⟨hw', hj₀⟩ := hwmem w hw wt hwj
    set l := peelL' gs terms with hldef
    set m := peelM' terms with hm
    have hB' := lpoly_aeval M g₀.1 ht0 m l hlM hpos
    have htm : g₀.1 ^ m ≠ 0 := pow_ne_zero _ ht0
    set gM : M := ⟨g, base_le x bs _ (hB.sub _ hg)⟩ with hgM
    obtain ⟨Y, -, hYk⟩ := stepCore (F := M) g₀.1 htr η ht' hconst gM (fun r hr e' he' h0 ↦ by
        apply he'
        have h1 := congrArg Subtype.val h0
        have h2 := hom (r * g₀.2 - g) (sub_mem (nmul_mem hl r) hg)
          (by have := out_cons hout (-(r : ℤ)); simpa [sub_eq_add_neg, add_comm] using this)
          e' e'.2 (by
            change (e' : E)′ + (g - ((r : M) : E) * g₀.2) * e' = 0 at h1
            push_cast at h1
            linear_combination h1)
        exact ZeroMemClass.coe_eq_zero.mp h2)
      z ((hmem z).mp hz) (lpoly M m l) m (by
        rw [hB', mul_div_assoc, div_self htm, mul_one, ← hrhs]
        exact hzeq)
    -- the coefficient of `t^j₀`
    set k := (j₀ + m).toNat with hk
    have hkE : ((k : ℕ) : E) - (m : E) = (j₀ : E) := by
      have : ((k : ℕ) : ℤ) = j₀ + m := Int.toNat_of_nonneg hj₀
      have h2 : ((k : ℕ) : E) = ((j₀ + m : ℤ) : E) := by rw [← this]; norm_cast
      rw [h2]; push_cast; ring
    have h1 := congrArg Subtype.val (hYk k)
    change ((Y.coeff k : M) : E)′ + (g + ((((k : ℕ) : M) : E) - ((m : M) : E)) * g₀.2) *
      (Y.coeff k : E) = ((lpoly M m l).coeff k : E) at h1
    push_cast at h1
    rw [hkE, hk, lpoly_coeff M m j₀ hj₀ l hlM hpos, hsum] at h1
    -- the sub-problem one level down
    obtain ⟨y, hy, hyeq⟩ := rde_split_b hB gs hgs' (ind_cons hind) (g + j₀ * g₀.2)
      (add_mem hg (zmul_mem hl j₀))
      (by have := out_cons hout j₀; convert this using 1; ring) (peelT' j₀ terms) hterms' hnd'
      (wt, w.2) hw' _ (Y.coeff k).2 (by linear_combination h1)
    refine ⟨y, hy, ?_⟩
    rw [hwj, lin_cons]
    linear_combination hyeq

/-! ### A Liouville relation in the tower -/

set_option maxHeartbeats 3200000 in
/-- **A Liouville relation splits**: in `B(tₙ)…(t₁)`, if
`∑ₖ aₖ t^{eₖ} = ∑ᵢ cᵢ uᵢ′/uᵢ + v′` (distinct `eₖ`, `aₖ ∈ B`, `cᵢ` constants), then for every
`k` with `eₖ ≠ 0` there is `y ∈ B` with `y′ + (eₖ · l) y = aₖ`. -/
theorem liou_split_b (hB : BaseOK x bs A) {ι : Type} (s : Finset ι) (c : ι → E)
    (hc : ∀ i ∈ s, (c i)′ = 0) : ∀ gs : List (E × E), GenB x bs A gs → Ind gs →
    ∀ terms : List (List ℤ × E),
      (∀ p ∈ terms, p.1.length = gs.length ∧ p.2 ∈ Fl x bs) → (terms.map Prod.fst).Nodup →
    ∀ (u : ι → E) (v : E), (∀ i ∈ s, u i ∈ Fl x (gs.map Prod.fst ++ bs) ∧ u i ≠ 0) →
      v ∈ Fl x (gs.map Prod.fst ++ bs) →
      (terms.map (termVal' gs)).sum = ∑ i ∈ s, c i * logDeriv (u i) + v′ →
      ∀ w ∈ terms, (∃ k ∈ w.1, k ≠ 0) → ∃ y ∈ Fl x bs, y′ + lin gs w.1 * y = w.2
  | [], _, _, terms, hterms, _, u, v, _, _, _, w, hw, hnz => by
    exfalso
    obtain ⟨k, hk, -⟩ := hnz
    rw [List.length_eq_zero_iff.mp (hterms w hw).1] at hk
    cases hk
  | g₀ :: gs, hgs, hind, terms, hterms, hnd, u, v, hu, hv, heq, w, hw, hnz => by
    classical
    have hgs' : GenB x bs A gs := fun h hh ↦ hgs h (List.mem_cons_of_mem _ hh)
    have hom := hom_zero_b hB gs hgs' (ind_cons hind)
    obtain ⟨ht0, ht, hl, p₀, hp₀, hp₀'⟩ := hgs g₀ (List.mem_cons_self ..)
    set M := Fl x (gs.map Prod.fst ++ bs) with hM
    have hcl : DerivClosed M := derivClosed_FlB hB gs hgs'
    let _ : Differential M := differentialOfDerivClosed hcl
    have _ : DifferentialAlgebra M E := differentialAlgebra_of_derivClosed hcl
    have _ : CharZero M := ⟨fun a b hab ↦ by exact_mod_cast congrArg Subtype.val hab⟩
    set η : M := ⟨g₀.2, base_le x bs _ (hB.sub _ hl)⟩ with hη
    have ht' : g₀.1′ = algebraMap M E η * g₀.1 := ht
    have htr : Transcendental M g₀.1 := transcendental_exponential η ht0 ht' fun n hn b hb ↦ by
      have hb' := congrArg Subtype.val hb
      rw [coe_deriv_of_derivClosed] at hb'
      refine Subtype.ext (hom ((n : E) * g₀.2) (nmul_mem hl n)
        (by have := out_of_ind hind n (by exact_mod_cast hn); simpa using this) b b.2 ?_)
      rw [hb']
      rfl
    have hmem : ∀ z : E, z ∈ Fl x ((g₀ :: gs).map Prod.fst ++ bs) ↔
        z ∈ (M⟮g₀.1⟯ : IntermediateField M E) := fun z ↦ by
      rw [List.map_cons, List.cons_append, Fl, ← restrictScalars_adjoin_eq_sup,
        mem_restrictScalars]
    have hconst : ∀ z ∈ (M⟮g₀.1⟯ : IntermediateField M E), z′ = 0 →
        z ∈ Set.range (algebraMap M E) :=
      fun z _ hz ↦ ⟨⟨z, const_mem_Fl x _ hz⟩, rfl⟩
    have hwlen := (hterms w hw).1
    obtain ⟨j₀, wt, hwj⟩ : ∃ j₀ wt, w.1 = j₀ :: wt := by
      rcases hw' : w.1 with _ | ⟨j₀, wt⟩
      · rw [hw'] at hwlen; simp at hwlen
      · exact ⟨j₀, wt, rfl⟩
    obtain ⟨hlM, hpos, hrhs, hpeel⟩ := peel_b (x := x) (bs := bs) g₀ gs terms
      (fun p hp ↦ ⟨by simpa using (hterms p hp).1, (hterms p hp).2⟩) hnd
    obtain ⟨hsum, hterms', hnd', hwmem⟩ := hpeel j₀
    obtain ⟨hw', hj₀⟩ := hwmem w hw wt hwj
    set l := peelL' gs terms with hldef
    set m := peelM' terms with hm
    have hB' := lpoly_aeval M g₀.1 ht0 m l hlM hpos
    have htm : g₀.1 ^ m ≠ 0 := pow_ne_zero _ ht0
    let c' : ι → M := fun i ↦
      if hi : i ∈ s then ⟨c i, const_mem_Fl x _ (hc i hi)⟩ else 0
    have hlap := rde_step_exponential_laurent (F := M) g₀.1 htr η ht' hconst s c' u
      (fun i hi ↦ ⟨(hmem _).mp (hu i hi).1, (hu i hi).2⟩) v
      ((hmem _).mp hv) (lpoly M m l) m (by
        rw [hB', mul_div_assoc, div_self htm, mul_one, ← hrhs, heq]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [c', dif_pos hi]
        rfl)
    set k := (j₀ + m).toNat with hk
    have hkZ : ((k : ℕ) : ℤ) = j₀ + m := Int.toNat_of_nonneg hj₀
    have hkE : ((k : ℕ) : E) - (m : E) = (j₀ : E) := by
      have h2 : ((k : ℕ) : E) = ((j₀ + m : ℤ) : E) := by rw [← hkZ]; norm_cast
      rw [h2]; push_cast; ring
    by_cases hj : j₀ = 0
    · -- top exponent `0`: a relation of the same shape one level down
      obtain ⟨e, mm, d, he0, hcoef⟩ := hlap.2
      have hkm : k = m := by omega
      have h1 : (((lpoly M m l).coeff k : M) : E) = ((∑ i ∈ s, c' i * logDeriv (e i) +
          (∑ i ∈ s, c' i * (mm i : M)) * η + d′ : M) : E) := by
        rw [hkm]
        exact congrArg Subtype.val hcoef
      rw [hk, lpoly_coeff M m j₀ hj₀ l hlM hpos, hsum] at h1
      obtain ⟨K, hKdef⟩ : ∃ K : E, K = ∑ i ∈ s, c i * (mm i : E) := ⟨_, rfl⟩
      have hK : K′ = 0 := by
        rw [hKdef, map_sum]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Derivation.leibniz, hc i hi]
        simp
      have hrel : ((peelT' j₀ terms).map (termVal' gs)).sum =
          ∑ i ∈ s, c i * logDeriv ((e i : M) : E) + ((d : E) + K * p₀)′ := by
        have e1 : ((∑ i ∈ s, c' i * logDeriv (e i) : M) : E) =
            ∑ i ∈ s, c i * logDeriv ((e i : M) : E) :=
          (map_sum M.val _ s).trans (Finset.sum_congr rfl fun i hi ↦ by
            simp only [c', dif_pos hi, logDeriv]
            rfl)
        have e2 : ((∑ i ∈ s, c' i * (mm i : M) : M) : E) = K := by
          rw [hKdef]
          exact (map_sum M.val _ s).trans (Finset.sum_congr rfl fun i hi ↦ by
            simp only [c', dif_pos hi]
            first | rfl | (push_cast; rfl) | push_cast)
        have e3 : ((d′ : M) : E) = (d : E)′ := rfl
        rw [h1, map_add, Derivation.leibniz, hK, hp₀']
        change ((∑ i ∈ s, c' i * logDeriv (e i) : M) : E) +
          ((∑ i ∈ s, c' i * (mm i : M) : M) : E) * g₀.2 + ((d′ : M) : E) = _
        rw [e1, e2, e3]
        simp only [smul_eq_mul, mul_zero, add_zero]
        ring
      obtain ⟨y, hy, hyeq⟩ := liou_split_b hB s c hc gs hgs' (ind_cons hind) (peelT' j₀ terms)
        hterms' hnd' (fun i ↦ ((e i : M) : E)) ((d : E) + K * p₀)
        (fun i hi ↦ ⟨(e i).2, fun h0 ↦ he0 i hi (Subtype.ext h0)⟩)
        (add_mem d.2 (mul_mem (const_mem_Fl x _ hK) (base_le x bs _ hp₀))) hrel (wt, w.2) hw' (by
          obtain ⟨k', hk', hk'0⟩ := hnz
          rw [hwj] at hk'
          rcases List.mem_cons.mp hk' with rfl | hk'
          · exact absurd hj hk'0
          · exact ⟨k', hk', hk'0⟩)
      refine ⟨y, hy, ?_⟩
      rw [hwj, lin_cons, hj]
      simp only [Int.cast_zero, zero_mul, zero_add]
      exact hyeq
    · -- top exponent `j₀ ≠ 0`: a Risch equation one level down
      have hkm : k ≠ m := fun h ↦ by omega
      obtain ⟨y, hy⟩ := hlap.1 k hkm
      have h1 := congrArg Subtype.val hy
      change ((y : M) : E)′ + ((((k : ℕ) : M) : E) - ((m : M) : E)) * g₀.2 * (y : E) =
        ((lpoly M m l).coeff k : E) at h1
      push_cast at h1
      rw [hkE, hk, lpoly_coeff M m j₀ hj₀ l hlM hpos, hsum] at h1
      obtain ⟨y₂, hy₂, hyeq⟩ := rde_split_b hB gs hgs' (ind_cons hind) (j₀ * g₀.2)
        (zmul_mem hl j₀) (by
          intro v hv heq'
          have := hind (j₀ :: v) (by simpa using hv)
            (by rw [lin_cons]; linear_combination -heq') j₀ (List.mem_cons_self ..)
          exact hj this)
        (peelT' j₀ terms) hterms' hnd' (wt, w.2) hw' _ y.2 (by linear_combination h1)
      refine ⟨y₂, hy₂, ?_⟩
      rw [hwj, lin_cons]
      exact hyeq

/-! ### Dependent generators: distinct characters -/

lemma lin_mem_B (hB : BaseOK x bs A) : ∀ (gs : List (E × E)), GenB x bs A gs → ∀ v : List ℤ,
    lin gs v ∈ A ∧ ∃ p ∈ Fl x bs, p′ = lin gs v
  | [], _, v => by
    rw [lin_nil]
    exact ⟨zero_mem _, 0, zero_mem _, map_zero _⟩
  | g :: gs, _, [] => by
    have h : lin (g :: gs) [] = 0 := by simp [lin]
    rw [h]
    exact ⟨zero_mem _, 0, zero_mem _, map_zero _⟩
  | g :: gs, hgs, k :: v => by
    obtain ⟨h1, p, hp, hp'⟩ := lin_mem_B hB gs (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')) v
    obtain ⟨-, -, hl, q, hq, hq'⟩ := hgs g (List.mem_cons_self ..)
    rw [lin_cons]
    refine ⟨add_mem (zmul_mem hl k) h1, (k : E) * q + p,
      add_mem (mul_mem (intCast_mem _ k) hq) hp, ?_⟩
    rw [map_add, Derivation.leibniz, hq', hp']
    simp

set_option maxHeartbeats 3200000 in
-- a basis of the group of the characters
/-- **A Liouville relation splits: distinct characters.** In `B(tₙ)…(t₁)`, arbitrary
generators `tᵢ′ = lᵢ tᵢ` (`lᵢ ∈ A`, `lᵢ = pᵢ′`, `pᵢ ∈ B`): if
`∑ₖ aₖ t^{eₖ} = ∑ᵢ cᵢ uᵢ′/uᵢ + v′` with `aₖ ∈ B` and pairwise distinct characters `eₖ · l`, then
for every term of non-zero character there is `y ∈ B` with `y′ + (eₖ · l) y = aₖ`. -/
theorem liou_split_dep (hB : BaseOK x bs A) {ι : Type} (s : Finset ι) (c : ι → E)
    (hc : ∀ i ∈ s, (c i)′ = 0) (gs : List (E × E)) (hgs : GenB x bs A gs)
    (terms : List (List ℤ × E)) (hterms : ∀ p ∈ terms, p.2 ∈ Fl x bs)
    (hnd : (terms.map fun p ↦ lin gs p.1).Nodup)
    (u : ι → E) (v : E) (hu : ∀ i ∈ s, u i ∈ Fl x (gs.map Prod.fst ++ bs) ∧ u i ≠ 0)
    (hv : v ∈ Fl x (gs.map Prod.fst ++ bs))
    (heq : (terms.map (termVal' gs)).sum = ∑ i ∈ s, c i * logDeriv (u i) + v′)
    (w : List ℤ × E) (hw : w ∈ terms) (hw0 : lin gs w.1 ≠ 0) :
    ∃ y ∈ Fl x bs, y′ + lin gs w.1 * y = w.2 := by
  classical
  have hgs2 : ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 := fun g hg ↦
    ⟨(hgs g hg).1, (hgs g hg).2.1⟩
  have hgs0 : ∀ g ∈ gs, g.1 ≠ 0 := fun g hg ↦ (hgs g hg).1
  -- a basis of the group of the characters
  haveI hfin : Module.Finite ℤ (Vsp gs) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (List.finite_toSet _))
  let b := Module.Free.chooseBasis ℤ (Vsp gs)
  obtain ⟨js, hjs⟩ : ∃ js : List (Module.Free.ChooseBasisIndex ℤ (Vsp gs)),
      js = (Finset.univ : Finset (Module.Free.ChooseBasisIndex ℤ (Vsp gs))).toList := ⟨_, rfl⟩
  have hjnd : js.Nodup := by rw [hjs]; exact Finset.nodup_toList _
  have hsumjs : ∀ F : Module.Free.ChooseBasisIndex ℤ (Vsp gs) → E,
      (js.map F).sum = ∑ j, F j := fun F ↦ by rw [hjs, Finset.sum_map_toList]
  choose B hBlen hBl using fun j ↦ exists_lin_of_mem_Vsp gs (b j).2
  obtain ⟨F, hF⟩ : ∃ F : Module.Free.ChooseBasisIndex ℤ (Vsp gs) → E × E,
      F = fun j ↦ (mono gs (B j), ((b j : Vsp gs) : E)) := ⟨_, rfl⟩
  obtain ⟨gs', hgs'def⟩ : ∃ gs' : List (E × E), gs' = js.map F := ⟨_, rfl⟩
  have hlen' : gs'.length = js.length := by rw [hgs'def, List.length_map]
  have hgs' : GenB x bs A gs' := by
    intro g hg
    rw [hgs'def] at hg
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    rw [hF]
    obtain ⟨h1, p, hp, hp'⟩ := lin_mem_B hB gs hgs (B j)
    refine ⟨mono_ne_zero' gs _ hgs0, ?_, ?_, p, hp, ?_⟩
    · show (mono gs (B j))′ = ((b j : Vsp gs) : E) * mono gs (B j)
      rw [mono_deriv' gs (B j) hgs2, hBl]
    · show ((b j : Vsp gs) : E) ∈ A
      rw [← hBl]
      exact h1
    · show p′ = ((b j : Vsp gs) : E)
      rw [hp', hBl]
  have hgs2' : ∀ g ∈ gs', g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 := fun g hg ↦
    ⟨(hgs' g hg).1, (hgs' g hg).2.1⟩
  have hgs0' : ∀ g ∈ gs', g.1 ≠ 0 := fun g hg ↦ (hgs' g hg).1
  have hlinc : ∀ c : Module.Free.ChooseBasisIndex ℤ (Vsp gs) → ℤ,
      lin gs' (js.map c) = ((∑ j, c j • b j : Vsp gs) : E) := fun c ↦ by
    rw [hgs'def, lin_map_map, hsumjs, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Submodule.coe_smul, zsmul_eq_mul, hF]
  -- every element of the group is a combination of the basis
  have hrep : ∀ y ∈ Vsp gs, ∃ v : List ℤ, v.length = gs'.length ∧ lin gs' v = y := by
    intro y hy
    refine ⟨js.map fun j ↦ b.repr ⟨y, hy⟩ j, by rw [List.length_map, hlen'], ?_⟩
    rw [hlinc, b.sum_repr]
  choose vp hvplen hvp using fun v : List ℤ ↦ hrep _ (lin_mem_Vsp gs gs (fun _ hg ↦ hg) v)
  have hind' : Ind gs' := by
    intro v hv h0 k hk
    obtain ⟨c, rfl⟩ := exists_fun_of_nodup (0 : ℤ) js v hjnd (by rw [hv, hlen'])
    rw [hlinc] at h0
    have h1 : (∑ j, c j • b j : Vsp gs) = 0 := Subtype.ext h0
    have h2 := Fintype.linearIndependent_iff.mp b.linearIndependent c h1
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hk
    exact h2 j
  -- a monomial in the `tᵢ` is a constant multiple of a monomial in the `Tⱼ`
  obtain ⟨K, hKdef⟩ : ∃ K : List ℤ → E, K = fun v ↦ mono gs v / mono gs' (vp v) := ⟨_, rfl⟩
  have hK' : ∀ v, (K v)′ = 0 := fun v ↦ by
    rw [hKdef]
    exact ratio_const (mono_deriv' gs v hgs2)
      (by rw [mono_deriv' gs' (vp v) hgs2', hvp])
  have hKm : ∀ v, mono gs v = K v * mono gs' (vp v) := fun v ↦ by
    rw [hKdef]
    have := mono_ne_zero' gs' (vp v) hgs0'
    field_simp
  have hK0 : ∀ v, K v ≠ 0 := fun v h0 ↦ by
    have := hKm v
    rw [h0, zero_mul] at this
    exact mono_ne_zero' gs v hgs0 this
  obtain ⟨mt, hmt⟩ : ∃ mt : List ℤ × E → List ℤ × E, mt = fun p ↦ (vp p.1, K p.1 * p.2) :=
    ⟨_, rfl⟩
  have hvalt : ∀ p : List ℤ × E, termVal' gs' (mt p) = termVal' gs p := fun p ↦ by
    rw [hmt, termVal', termVal', hKm p.1]
    ring
  have hsum : ((terms.map mt).map (termVal' gs')).sum = (terms.map (termVal' gs)).sum := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun p _ ↦ hvalt p
  -- the field of the old generators is in the field of the new ones
  have hle : Fl x (gs.map Prod.fst ++ bs) ≤ Fl x (gs'.map Prod.fst ++ bs) := by
    refine Fl_le_of_mem x bs _ _ fun t ht ↦ ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht
    obtain ⟨v, -, hv⟩ := hrep g.2 (Submodule.subset_span (List.mem_map_of_mem hg))
    have hc' : (g.1 / mono gs' v)′ = 0 :=
      ratio_const (hgs2 g hg).2 (by rw [mono_deriv' gs' v hgs2', hv])
    have he : g.1 = g.1 / mono gs' v * mono gs' v := by
      have := mono_ne_zero' gs' v hgs0'
      field_simp
    rw [he]
    exact mul_mem (const_mem_Fl x _ hc') (mono_mem_b x bs gs' v)
  -- the terms
  have hterms' : ∀ p ∈ terms.map mt, p.1.length = gs'.length ∧ p.2 ∈ Fl x bs := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [hmt]
    exact ⟨hvplen q.1, mul_mem (const_mem_Fl x _ (hK' q.1)) (hterms q hq)⟩
  have hnd' : ((terms.map mt).map Prod.fst).Nodup := by
    have h1 : ((terms.map mt).map Prod.fst).map (lin gs') = terms.map fun p ↦ lin gs p.1 := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun p _ ↦ ?_
      rw [hmt]
      exact hvp p.1
    exact List.Nodup.of_map (lin gs') (by rw [h1]; exact hnd)
  have hw' : mt w ∈ terms.map mt := List.mem_map_of_mem hw
  have hw0' : ∃ k ∈ (mt w).1, k ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hw0
    rw [← hvp w.1]
    rw [hmt] at hcon
    exact lin_zero_of_all gs' _ hcon
  obtain ⟨y, hy, hyeq⟩ := liou_split_b hB s c hc gs' hgs' hind' (terms.map mt) hterms' hnd' u v
    (fun i hi ↦ ⟨hle (hu i hi).1, (hu i hi).2⟩) (hle hv) (by rw [hsum]; exact heq)
    (mt w) hw' hw0'
  refine ⟨(K w.1)⁻¹ * y, mul_mem (const_mem_Fl x _ (by
    rw [Derivation.leibniz_inv, hK' w.1, smul_zero])) hy, ?_⟩
  have h1 : (mt w).1 = vp w.1 := by rw [hmt]
  have h2 : (mt w).2 = K w.1 * w.2 := by rw [hmt]
  rw [h1, hvp, h2] at hyeq
  rw [Derivation.leibniz, Derivation.leibniz_inv, hK' w.1]
  simp only [smul_eq_mul, smul_zero, mul_zero, add_zero]
  have hk0 := hK0 w.1
  field_simp
  linear_combination hyeq

end Tower

end XB

end Differential
