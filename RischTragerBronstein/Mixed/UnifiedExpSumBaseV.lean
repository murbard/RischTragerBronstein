import RischTragerBronstein.Mixed.ExpSumRdeEdge
import RischTragerBronstein.Mixed.ExpSumPrde

/-!
# Sums of exponentials over `ℚ(i)(x)(v)`, `v = exp p(x)`: a term `a(x, v) exp(q(x))`

A term `a m` whose monomial has its exponent free of the base after cancellation, `m′ = q′ m`
with `q` a polynomial in `x`, and whose coefficient `a = ∑ⱼ aⱼ vʲ / den` contains the base
(`x eˣ e^{ix}` in `x eˣ cos²(eˣ) cos x`). The deciders of the shape `expExp` refuse it when
`q′` and `p′` are dependent over the constants (`e^{ix} = vⁱ`), and `Tower.decideExp` wants the
coefficient free of `v`. The Risch equation `y′ + q′ y = a` in `C(x)(v)` decouples by the
powers of `v` (`Differential.XB.rde_deg0_expBase`): `zⱼ′ + (q′ + j p′) zⱼ = aⱼ/den` in `C(x)`.

* `Uni.vLevel`: one power of `v` — the rational Risch equation by `CPoly.prdeRationalG`
  (`some false`: no solution, `no_rde_of_prde`; `some true`: a solution `Y/den`, checked by
  `solOK`);
* `Uni.vDec`: *not elementary* when a level has no solution, *elementary* when every level has
  one (`∑ zⱼ vʲ m` is an antiderivative);
* **`Uni.vDec_spec`**: the statement used by `decTB2` (the Risch equation of the term, from the
  splitting theorem over the base, is a hypothesis).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

section Dec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The equation `z′ + (q′ + j p′) z = aⱼ/den` over `C(x)`: `some true` — a solution;
`some false` — no solution. -/
def vLevel (p' q' den : CPoly (NFC.NF f)) (j : ℕ) (aj : CPoly (NFC.NF f)) : Option Bool :=
  if isZero aj then some true
  else if isZero (CPoly.add q' (CPoly.smul ((j : ℕ) : NFC.NF f) p')) then none
  else
    match CPoly.prdeRationalG (CPoly.add q' (CPoly.smul ((j : ℕ) : NFC.NF f) p')) [1] aj []
      den with
    | none => some false
    | some cy =>
      if solOK (CPoly.add q' (CPoly.smul ((j : ℕ) : NFC.NF f) p')) cy.2 aj den then some true
      else none

/-- **The decision for one term `a(x, v) m`, `m′ = q′(x) m`, `q′ ≠ 0`.** -/
def vDec (base : UE) (p : CPoly (NFC.NF f)) (ns : List UE) (s : XT) : Option Bool :=
  (qcV f base ns s.1).bind fun Q ↦ (qOfV Q).bind fun q ↦
    if isZero (CPoly.deriv q) then none
    else (rdV f base s.2).bind fun us ↦
      if (List.range us.1.length).any fun j ↦
          vLevel f (CPoly.deriv p) (CPoly.deriv q) us.2 j (us.1.getD j []) == some false then
        some false
      else if (List.range us.1.length).all fun j ↦
          vLevel f (CPoly.deriv p) (CPoly.deriv q) us.2 j (us.1.getD j []) == some true then
        some true
      else none

end Dec

section Spec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

lemma pow_deriv_exp {E : Type*} [Field E] [Differential E] (v l : E) (hv : v′ = l * v) :
    ∀ k : ℕ, (v ^ k)′ = (k : E) * l * v ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Derivation.leibniz, pow_deriv_exp v l hv k, hv]
    simp only [smul_eq_mul]
    push_cast
    ring

lemma evV_mem_RXV {E : Type*} [Field E] [Differential E] (ι : NFC.NF f →+* E)
    (hι : ∀ r, (ι r)′ = 0) (x v : E) : ∀ l : List (CPoly (NFC.NF f)),
    evV ι x v l ∈ Differential.XB.RXV x v
  | [] => by
    rw [evV_nil]
    exact zero_mem _
  | q :: l => by
    rw [evV_cons]
    refine add_mem ?_ (mul_mem (Subfield.subset_closure
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (evV_mem_RXV ι hι x v l))
    rw [eval₂_eq_sum_range]
    exact sum_mem fun i _ ↦ mul_mem
      (Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hι _))))
      (pow_mem (Subfield.subset_closure (Set.mem_insert _ _)) i)

lemma eval₂_mem_RXV {E : Type*} [Field E] [Differential E] (ι : NFC.NF f →+* E)
    (hι : ∀ r, (ι r)′ = 0) (x v : E) (P : (NFC.NF f)[X]) :
    eval₂ ι x P ∈ Differential.XB.RXV x v := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ ↦ mul_mem
    (Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hι _))))
    (pow_mem (Subfield.subset_closure (Set.mem_insert _ _)) i)

/-- Every level has a solution: a solution of `y′ + q′ y = vᵏ (∑ aⱼ vʲ)/den`. -/
lemma vElem {E : Type*} [Field E] [Differential E] (ι : NFC.NF f →+* E)
    (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1) (v : E) (p' q' den : CPoly (NFC.NF f))
    (hv : v′ = eval₂ ι x (toPoly p') * v) (hden : eval₂ ι x (toPoly den) ≠ 0) :
    ∀ (l : List (CPoly (NFC.NF f))) (k : ℕ),
      (∀ j < l.length, vLevel f p' q' den (k + j) (l.getD j []) = some true) →
      ∃ y : E, y′ + eval₂ ι x (toPoly q') * y =
        v ^ k * evV ι x v l / eval₂ ι x (toPoly den)
  | [], k, _ => ⟨0, by simp [evV_nil]⟩
  | a :: l, k, h => by
    obtain ⟨y', hy'⟩ := vElem ι hι x hx v p' q' den hv hden l (k + 1) fun j hj ↦ by
      have h1 := h (j + 1) (by simpa using hj)
      rwa [show k + (j + 1) = k + 1 + j by omega, List.getD_cons_succ] at h1
    have h0 := h 0 (by simp)
    rw [add_zero, List.getD_cons_zero] at h0
    obtain ⟨z, hz⟩ : ∃ z : E, z′ + (eval₂ ι x (toPoly q') + (k : E) * eval₂ ι x (toPoly p')) * z =
        eval₂ ι x (toPoly a) / eval₂ ι x (toPoly den) := by
      unfold vLevel at h0
      by_cases h1 : isZero a = true
      · refine ⟨0, ?_⟩
        rw [(CPoly.isZero_iff _).mp h1]
        simp
      · rw [if_neg h1] at h0
        by_cases h2 : isZero (CPoly.add q' (CPoly.smul ((k : ℕ) : NFC.NF f) p')) = true
        · rw [if_pos h2] at h0
          cases h0
        · rw [if_neg h2] at h0
          split at h0
          · cases h0
          · rename_i cy hcy
            by_cases h3 : solOK (CPoly.add q' (CPoly.smul ((k : ℕ) : NFC.NF f) p')) cy.2 a den =
                true
            · have h4 := solOK_val ι hι x hx _ _ _ _ h3 hden
              refine ⟨eval₂ ι x (toPoly cy.2) / eval₂ ι x (toPoly den), ?_⟩
              rw [← h4]
              simp only [toPoly_add, toPoly_smul, eval₂_add, eval₂_mul, eval₂_C, map_natCast,
                eval₂_natCast]
            · rw [if_neg h3] at h0
              cases h0
    refine ⟨z * v ^ k + y', ?_⟩
    rw [map_add, Derivation.leibniz, pow_deriv_exp v _ hv k, evV_cons]
    simp only [smul_eq_mul]
    linear_combination (v ^ k) * hz + hy'

set_option maxHeartbeats 3200000 in
-- the equation of the term in an extension, level by level
/-- **`vDec` is correct**: the decision for the term `a m`, given the Risch equation of the term
when it is elementary (from the splitting theorem over the base). -/
theorem vDec_spec {E : Type} [Field E] [Differential E] [CharZero E] (x : E) (ρ : UE → E)
    (ι : NFC.NF f →+* E) (hιg : ι (NFC.mk f [0, 1]) = ρ UT.kap) (hιc : ∀ r, (ι r)′ = 0)
    (hx : x′ = 1) (base : UE) (v : E) (hvdef : v = ρ base) (p : CPoly (NFC.NF f))
    (hv0 : v ≠ 0) (hvι : v′ = eval₂ ι x (derivative (toPoly p)) * v)
    (hl0 : eval₂ ι x (derivative (toPoly p)) ≠ 0)
    (inj : ∀ P : (NFC.NF f)[X], eval₂ ι x P = 0 → P = 0) (ns : List UE) (s : XT) (b : Bool)
    (h : vDec f base p ns s = some b) (m : E)
    (hmd : ∀ Q q, qcV f base ns s.1 = some Q → qOfV Q = some q →
      m′ = eval₂ ι x (derivative (toPoly q)) * m)
    (hrde : ∀ Q q, qcV f base ns s.1 = some Q → qOfV Q = some q →
      eval₂ ι x (derivative (toPoly q)) ≠ 0 → UE.val x ρ s.2 ∈ Differential.XB.RXV x v →
      HasElementaryIntegral (UE.val x ρ s.2 * m) →
      ∃ (E' : Type) (_ : Field E') (_ : Differential E') (_ : CharZero E') (ψ : E →+* E'),
        (∀ a : E, (ψ a)′ = ψ a′) ∧ ∃ y ∈ Differential.Fl (ψ x) [ψ v],
          y′ + ψ (eval₂ ι x (derivative (toPoly q))) * y = ψ (UE.val x ρ s.2)) :
    HasElementaryIntegral (UE.val x ρ s.2 * m) ↔ b = true := by
  unfold vDec at h
  obtain ⟨Q, hQ, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases hq0 : isZero (CPoly.deriv q) = true
  · rw [if_pos hq0] at h
    cases h
  rw [if_neg hq0] at h
  obtain ⟨us, hus, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hu0, hua⟩ := rdV_val f x ρ base ι hιg inj s.2 us hus
  rw [← hvdef] at hua
  have hden : eval₂ ι x (toPoly us.2) ≠ 0 := fun h0 ↦ hu0 (inj _ h0)
  have hq1 : eval₂ ι x (derivative (toPoly q)) ≠ 0 := fun h0 ↦ hq0 (by
    rw [CPoly.isZero_iff, toPoly_deriv]
    exact inj _ h0)
  split_ifs at h with hany hall
  · -- a level without solution
    obtain rfl := Option.some.inj h
    refine ⟨fun hE ↦ ?_, fun hb ↦ by cases hb⟩
    exfalso
    obtain ⟨j, -, hjf⟩ := List.any_eq_true.mp hany
    rw [beq_iff_eq] at hjf
    have hmem : UE.val x ρ s.2 ∈ Differential.XB.RXV x v := by
      rw [hua]
      exact div_mem (evV_mem_RXV f ι hιc x v _) (eval₂_mem_RXV f ι hιc x v _)
    obtain ⟨E', iF, iD, iC, ψ, hψd, y, hy, heq⟩ := hrde Q q hQ hq hq1 hmem hE
    have hev : ∀ P : (NFC.NF f)[X], ψ (eval₂ ι x P) = eval₂ (ψ.comp ι) (ψ x) P :=
      fun P ↦ Polynomial.hom_eval₂ P ι ψ x
    have hιc' : ∀ r, ((ψ.comp ι) r)′ = 0 := fun r ↦ by
      change (ψ (ι r))′ = 0
      rw [hψd, hιc, map_zero]
    have hx' : (ψ x)′ = 1 := by rw [hψd, hx, map_one]
    have hinj' : ∀ P : (NFC.NF f)[X], eval₂ (ψ.comp ι) (ψ x) P = 0 → P = 0 :=
      eval₂_x_inj (ψ.comp ι) hιc' (ψ x) hx'
    have hu1 : eval₂ (ψ.comp ι) (ψ x) (toPoly us.2) ≠ 0 := fun h0 ↦ hu0 (hinj' _ h0)
    have hPXm : ∀ P : (NFC.NF f)[X],
        eval₂ (ψ.comp ι) (ψ x) P ∈ Differential.Fl (ψ x) [] := fun P ↦
      Differential.XP.PX_le_Fl (ψ x) [] (eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) P)
    rw [hua, map_div₀, evV_map, hev, hev] at heq
    obtain ⟨cs, hcsdef⟩ : ∃ cs : List E', cs = lcomb (eval₂ (ψ.comp ι) (ψ x) (toPoly us.2))⁻¹ 0
        (us.1.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q)) [] := ⟨_, rfl⟩
    have hcs : ∀ c ∈ cs, c ∈ Differential.Fl (ψ x) [] := by
      rw [hcsdef]
      refine mem_lcomb _ _ _ (inv_mem (hPXm _)) (zero_mem _) _ _ ?_ ?_
      · intro c hc
        obtain ⟨q', -, rfl⟩ := List.mem_map.mp hc
        exact hPXm _
      · intro c hc
        cases hc
    have hsum : y′ + eval₂ (ψ.comp ι) (ψ x) (derivative (toPoly q)) * y =
        Differential.XB.hsum (ψ v) cs := by
      rw [heq, hcsdef, hsum_lcomb]
      simp only [evV, Differential.XB.hsum]
      ring
    obtain ⟨z, hz, hzeq⟩ := Differential.XB.rde_deg0_expBase (ψ x) hx' (ψ v)
      (eval₂ (ψ.comp ι) (ψ x) (derivative (toPoly p)))
      ((map_ne_zero_iff _ ψ.injective).mpr hv0)
      (by rw [hψd, hvι, map_mul, hev])
      (eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) _)
      (by
        rw [← hev]
        exact (map_ne_zero_iff _ ψ.injective).mpr hl0)
      _ (hPXm _) y hy cs hcs hsum j
    rw [hcsdef, getD_lcomb, getD_map_ev] at hzeq
    unfold vLevel at hjf
    by_cases h1 : isZero (us.1.getD j []) = true
    · rw [if_pos h1] at hjf
      cases hjf
    rw [if_neg h1] at hjf
    by_cases h2 : isZero (CPoly.add (CPoly.deriv q)
        (CPoly.smul ((j : ℕ) : NFC.NF f) (CPoly.deriv p))) = true
    · rw [if_pos h2] at hjf
      cases hjf
    rw [if_neg h2] at hjf
    split at hjf
    · rename_i hnone
      refine Differential.XB.no_rde_of_prde (ψ.comp ι) hιc' (ψ x) hx' _ _ _ _
        (fun h0 ↦ h2 ((CPoly.isZero_iff _).mpr h0)) hu0 hnone 0 z (map_zero _) hz ?_
      simp only [toPoly_add, toPoly_smul, toPoly_deriv, eval₂_add, eval₂_mul, eval₂_C,
        map_natCast, eval₂_natCast]
      rw [hzeq]
      simp
      ring
    · split_ifs at hjf
      cases hjf
  · -- every level has a solution
    obtain rfl := Option.some.inj h
    refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
    obtain ⟨y, hy⟩ := vElem f ι hιc x hx v (CPoly.deriv p) (CPoly.deriv q) us.2
      (by rw [toPoly_deriv]; exact hvι) hden us.1 0 fun j hj ↦ by
        rw [zero_add]
        exact beq_iff_eq.mp (List.all_eq_true.mp hall j (List.mem_range.mpr hj))
    rw [pow_zero, one_mul, toPoly_deriv] at hy
    have h1 : UE.val x ρ s.2 * m = (y * m)′ := by
      rw [Derivation.leibniz, hmd Q q hQ hq, hua]
      simp only [smul_eq_mul]
      linear_combination (-m) * hy
    rw [h1]
    exact hasElementaryIntegral_of_deriv _

end Spec

end Uni
