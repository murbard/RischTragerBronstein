import RischTragerBronstein.Mixed.ThetaDec241
import RischTragerBronstein.Mixed.ThetaTower233

/-!
# (a241) The decision in `θ` over a tower: several rational places above `t = 0`

The setting of `Mixed/ThetaTower233.lean` (a curve `A₀(θ) + c₁ t = 0` over a tower
`F₀ ⊆ … ⊆ F_m ⊆ F_m(t)`, `t = exp a`, the integrand a polynomial in `θ` over `F_m`), with
`P = −A₀/c₁ = p ∏_j (Y − a_j)^{μ_j}`, the `a_j ∈ F_m` distinct (proposed, `rts`; checked by
`T241.mGate`). No condition on the level `m` nor on the base curve.

* `thTM` — the decision of `Mixed/ThetaDec241.lean`, the Risch equations over `F_m` solved by
  `prdeC` (`slvT` of a233; only its refusals are trusted);
* **`thTM_E`**: an answer `some (W, some (ρ, _))` is the identity
  `f = (W(θ))′ + ρ + ∑_j γ_j (θ − a_j)′/(θ − a_j)`, `ρ ∈ F_m`, `γ_j` constants;
* **`thTM_nec`**: if `∫ f` is elementary the answer is `some (W, some (ρ, _))` and `∫ ρ` is
  elementary; so `some (W, none)` proves that `∫ f` is not elementary (`thTM_not`), and with
  `some (W, some (ρ, _))` the integral of `f` is elementary iff that of `ρ` is (**`thTM_iff`**),
  which `elMWFR` decides (**`thTM_decides`**).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

section Defs

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m)

/-- **The decision in `θ` over the tower, the roots `rts` of `P` in `F_m` proposed.**
`some (W, some (ρ, γ))`: `f = (W(θ))′ + ρ + ∑ γ_j (θ − a_j)′/(θ − a_j)`; `some (W, none)`: no
Liouville form. -/
def thTM (m : ℕ) (Pp : List (GPoly (LC m))) (Nu De : GPoly (LC (m + 1)))
    (rts : List (LC m × ℕ)) : Option (GPoly (LC m) × Option (LC m × List (LC m))) :=
  match ks m with
  | .prim _ => none
  | .exp a =>
    if Pp.all (fun p ↦ decide (p.length ≤ 2)) && T233.degLe (MOr Fc ks m) (thA1 Fc ks m Pp) 0 &&
        !GPoly.isZero (MOr Fc ks m)
          (L223.yfr (MOr Fc ks m) (thA0 Fc ks m Pp) [thC1 Fc ks m Pp] Nu).2 &&
        !GPoly.isZero (MOr Fc ks m)
          (L223.yfr (MOr Fc ks m) (thA0 Fc ks m Pp) [thC1 Fc ks m Pp] De).2 then
      T241.thRunM (MOr Fc ks m) (slvT Fc ks lv m a) (T241.pdOf (MOr Fc ks m) rts)
        (wKC (MO Fc ks m) (.exp a)) (thA0 Fc ks m Pp) [thC1 Fc ks m Pp] (thND Fc ks m Pp Nu De)
    else none

end Defs

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

lemma thTM_unfold (m : ℕ) (Pp : List (GPoly (LC m))) (Nu De : GPoly (LC (m + 1)))
    (rts : List (LC m × ℕ)) (x : GPoly (LC m) × Option (LC m × List (LC m)))
    (h : thTM Fc ks lv m Pp Nu De rts = some x) :
    ∃ a, ks m = .exp a ∧ (∀ p ∈ Pp, p.length ≤ 2) ∧
      T233.degLe (MOr Fc ks m) (thA1 Fc ks m Pp) 0 = true ∧
      GPoly.isZero (MOr Fc ks m)
        (L223.yfr (MOr Fc ks m) (thA0 Fc ks m Pp) [thC1 Fc ks m Pp] Nu).2 = false ∧
      GPoly.isZero (MOr Fc ks m)
        (L223.yfr (MOr Fc ks m) (thA0 Fc ks m Pp) [thC1 Fc ks m Pp] De).2 = false ∧
      T241.thRunM (MOr Fc ks m) (slvT Fc ks lv m a) (T241.pdOf (MOr Fc ks m) rts)
        (wKC (MO Fc ks m) (.exp a)) (thA0 Fc ks m Pp) [thC1 Fc ks m Pp]
        (thND Fc ks m Pp Nu De) = some x := by
  unfold thTM at h
  cases hk : ks m with
  | prim η => rw [hk] at h; simp at h
  | exp a =>
    rw [hk] at h
    simp only at h
    split_ifs at h with hchk
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨hlen, hA1⟩, hnu⟩, hde⟩ := hchk
    exact ⟨a, rfl, hlen, hA1, hnu, hde, h⟩

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- What an answer of `thTM` establishes on a root `θ`: the gate and the value of the
integrand. -/
lemma th_gsM (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (Pp : List (GPoly (LC m)))
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (Nu De : GPoly (LC (m + 1))) (rts : List (LC m × ℕ))
    (x : GPoly (LC m) × Option (LC m × List (LC m)))
    (h : thTM Fc ks lv m Pp Nu De rts = some x) :
    ∃ a D, ks m = .exp a ∧
      T241.thGateR (MOr Fc ks m) (wKC (MO Fc ks m) (.exp a)) (thA0 Fc ks m Pp) [thC1 Fc ks m Pp]
        (thND Fc ks m Pp Nu De) = some D ∧
      T233.GS (T.MPr m h1.of_succ) θ (T.ts m) (wKC (MO Fc ks m) (.exp a)) (thA0 Fc ks m Pp)
        [thC1 Fc ks m Pp] (thND Fc ks m Pp Nu De) D ∧
      L223.V (T.MPr m h1.of_succ) θ (thND Fc ks m Pp Nu De) =
        T.evθ m h1 θ Nu / T.evθ m h1 θ De ∧
      T241.thRunM (MOr Fc ks m) (slvT Fc ks lv m a) (T241.pdOf (MOr Fc ks m) rts)
        (wKC (MO Fc ks m) (.exp a)) (thA0 Fc ks m Pp) [thC1 Fc ks m Pp]
        (thND Fc ks m Pp Nu De) = some x := by
  obtain ⟨a, hk, hlen, hA1, hnu, hde, hrun⟩ := thTM_unfold m Pp Nu De rts x h
  obtain ⟨htr, ht, hrel⟩ := T.th_base m h1 θ Pp hlen hA1 hθ a hk
  obtain ⟨D, hg, -, -⟩ := T241.thRunM_gate _ _ _ _ _ _ _ hrun
  have G := T241.gateR_spec (fun _ ↦ rfl) (T.MPr m h1.of_succ) θ (T.ts m) htr _ _ _ ht hrel _ D hg
  refine ⟨a, D, hk, hg, G, ?_, hrun⟩
  rw [thND, L223.V_fdiv, L223.V_yfr _ θ (T.ts m) G.H Nu (G.H.inj _ hnu),
    L223.V_yfr _ θ (T.ts m) G.H De (G.H.inj _ hde), T.valY_MPr m h1, T.valY_MPr m h1]

/-- **An answer `some (W, some (ρ, _))` is an identity**:
`Nu(θ)/De(θ) = (W(θ))′ + ρ + ∑_j γ_j (θ − a_j)′/(θ − a_j)`, the `γ_j ∈ F_m` constants. -/
theorem thTM_E (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (Pp : List (GPoly (LC m)))
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (Nu De : GPoly (LC (m + 1))) (rts : List (LC m × ℕ)) (W : GPoly (LC m)) (r : LC m)
    (gs : List (LC m)) (h : thTM Fc ks lv m Pp Nu De rts = some (W, some (r, gs))) :
    ∃ (n : ℕ) (g : ℕ → T.F m) (a : ℕ → T.F m), (∀ j, j < n → (g j)′ = 0) ∧
      (∀ j, j < n → θ - algebraMap (T.F m) L (a j) ≠ 0) ∧
      T.evθ m h1 θ Nu / T.evθ m h1 θ De =
        (L223.ε (T.MPr m h1.of_succ) θ W)′ + T.ev m r +
          ∑ j ∈ Finset.range n, algebraMap (T.F m) L (g j) *
            logDeriv (θ - algebraMap (T.F m) L (a j)) := by
  obtain ⟨a, hk, hlen, hA1, hnu, hde, hrun⟩ := thTM_unfold m Pp Nu De rts _ h
  obtain ⟨htr, ht, hrel⟩ := T.th_base m h1 θ Pp hlen hA1 hθ a hk
  obtain ⟨a', D, -, -, -, hV, -⟩ := T.th_gsM m h1 θ Pp hθ Nu De rts _ h
  obtain ⟨n, g, a₀, hg, ha, key⟩ := T241.th_EM (fun _ ↦ rfl) (T.MPr m h1.of_succ) θ (T.ts m)
    (slvT Fc ks lv m a) (T241.pdOf (MOr Fc ks m) rts) htr _ _ _ ht hrel _ W r gs hrun
  refine ⟨n, g, a₀, hg, ha, ?_⟩
  rw [← hV, key, ← T.coe_sem_MPr m h1.of_succ]
  rfl

/-- **With an answer `some (W, some (ρ, _))` and `∫ ρ` elementary, the integral is
elementary.** -/
theorem thTM_suff (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (Pp : List (GPoly (LC m)))
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (Nu De : GPoly (LC (m + 1))) (rts : List (LC m × ℕ)) (W : GPoly (LC m)) (r : LC m)
    (gs : List (LC m)) (h : thTM Fc ks lv m Pp Nu De rts = some (W, some (r, gs)))
    (hr : HasElementaryIntegral (T.ev m r)) :
    HasElementaryIntegral (T.evθ m h1 θ Nu / T.evθ m h1 θ De) := by
  classical
  obtain ⟨n, g, a, hg, ha, key⟩ := T.thTM_E m h1 θ Pp hθ Nu De rts W r gs h
  rw [key]
  refine ((hasElementaryIntegral_of_deriv _).add hr).add ?_
  set l : List (L × L) := (Finset.range n).toList.map fun j ↦
    (algebraMap (T.F m) L (g j), θ - algebraMap (T.F m) L (a j)) with hl0
  have hl : ∀ p ∈ l, p.1′ = 0 ∧ p.2 ≠ 0 := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hj' := Finset.mem_range.mp (Finset.mem_toList.mp hj)
    refine ⟨?_, ha j hj'⟩
    have h2 : (algebraMap (T.F m) L (g j))′ = algebraMap (T.F m) L (g j)′ := rfl
    rw [hg j hj', map_zero] at h2
    exact h2
  have hform := hasElementaryIntegral_of_liouville_form (0 : L) l hl
  have e : (0 : L)′ + (l.map fun p ↦ p.1 * logDeriv p.2).sum =
      ∑ j ∈ Finset.range n, algebraMap (T.F m) L (g j) *
        logDeriv (θ - algebraMap (T.F m) L (a j)) := by
    rw [map_zero, zero_add, hl0, List.map_map, Finset.sum_map_toList]
    rfl
  rw [e] at hform
  exact hform

/-- **Completeness over the tower**: a Liouville form of the integrand over `F_m(θ)` forces the
answer `some (W, some (ρ, _))` and gives a Liouville form of `ρ` over `F_m`. -/
theorem thTM_form (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : m + 1 ≤ T.n) (hc : certC Fc ks lv (m + 1) = true) (h1 : T.Tr (m + 1)) (θ : L)
    (Pp : List (GPoly (LC m)))
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (Nu De : GPoly (LC (m + 1))) (rts : List (LC m × ℕ))
    {ι : Type*} (s : Finset ι) (c : ι → T.F m) (hcc : ∀ i ∈ s, (c i)′ = 0) (u : ι → L)
    (hu : ∀ i ∈ s, u i ≠ 0 ∧ u i ∈ (T.F m)⟮θ⟯) (v : L) (hv : v ∈ (T.F m)⟮θ⟯)
    (hL : T.evθ m h1 θ Nu / T.evθ m h1 θ De =
      ∑ i ∈ s, algebraMap (T.F m) L (c i) * logDeriv (u i) + v′)
    (W : GPoly (LC m)) (o : Option (LC m × List (LC m)))
    (h : thTM Fc ks lv m Pp Nu De rts = some (W, o)) :
    ∃ r gs a, o = some (r, gs) ∧ ks m = .exp a ∧
      ∃ (p b₀ : T.F m) (e : ι → T.F m) (γ : T.F m),
        p ≠ 0 ∧ (∀ i ∈ s, e i ≠ 0) ∧ γ′ = 0 ∧
        (T.MPr m h1.of_succ).sem r =
          b₀′ + (∑ i ∈ s, c i * logDeriv (e i) + γ * ((T.val m a)′ - logDeriv p)) := by
  obtain ⟨a, hk, hlen, hA1, hnu, hde, hrun⟩ := thTM_unfold m Pp Nu De rts _ h
  obtain ⟨htr, ht, hrel⟩ := T.th_base m h1 θ Pp hlen hA1 hθ a hk
  obtain ⟨a', D, -, -, -, hV, -⟩ := T.th_gsM m h1 θ Pp hθ Nu De rts _ h
  have hcm : certC Fc ks lv m = true := by
    rw [certX_succ, Bool.and_eq_true] at hc
    exact hc.1
  have MS := T.mspecs hmon hdeg lv (m + 1) hn hc
  have hη : (T.MPr m h1.of_succ).sem ((wKC (MO Fc ks m) (KindC.exp a)).getD 1 (MOr Fc ks m).zero) =
      (T.val m a)′ := by
    change (T.MP m h1.of_succ).sem ((MO Fc ks m).deriv a) = _
    rw [(T.MP m h1.of_succ).sem_deriv, T.sem_MP_F]
  have hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : T.F m, y′ = (j : T.F m) *
      (T.MPr m h1.of_succ).sem ((wKC (MO Fc ks m) (KindC.exp a)).getD 1 (MOr Fc ks m).zero) * y →
      y = 0 := by
    intro j hj y hy
    by_contra hy0
    refine MS.hyp.hom m (Nat.lt_succ_self m) a hk (-(j : ℤ)) (by omega) y hy0 ?_
    rw [hy, hη]
    push_cast
    ring
  obtain ⟨r, gs, hr, p, b₀, e, γ, hp, he, hγ, hsem⟩ := T241.th_formM (fun _ ↦ rfl)
    (T.MPr m h1.of_succ) θ (T.ts m) (slvT Fc ks lv m a) (T241.pdOf (MOr Fc ks m) rts) htr _ _ _
    ht hrel _ hhom
    (fun D' hD' i g hs y ↦ by
      have h3 := T.slvT_none hmon hdeg m (by omega) hcm h1.of_succ a D' i g hs y
      have h4 : (T.MPr m h1.of_succ).sem a = T.val m a := T.sem_MP_F m h1.of_succ a
      rw [h4] at h3
      rw [hη]
      exact h3)
    s c hcc u hu v hv (hV.trans hL) W o hrun
  exact ⟨r, gs, a, hr, hk, p, b₀, e, γ, hp, he, hγ, by rw [hsem, hη]⟩

/-- `θ` is algebraic over `F_{m+1}`. -/
lemma th_integralM (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (Pp : List (GPoly (LC m)))
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (Nu De : GPoly (LC (m + 1))) (rts : List (LC m × ℕ))
    (x : GPoly (LC m) × Option (LC m × List (LC m)))
    (h : thTM Fc ks lv m Pp Nu De rts = some x) : IsIntegral (T.F (m + 1)) θ := by
  obtain ⟨a, D, hk, hg', G, hV, hrun⟩ := T.th_gsM m h1 θ Pp hθ Nu De rts _ h
  set f : T.F m →+* T.F (m + 1) := (IntermediateField.inclusion (T.le_succ m)).toRingHom with hf
  have htm : T.ts m ∈ T.F (m + 1) := (T.mem_F_succ).mpr (mem_adjoin_simple_self (T.F m) (T.ts m))
  set q : (T.F (m + 1))[X] := (GPoly.toPoly (T.MPr m h1.of_succ) D.Pc).map f - C ⟨T.ts m, htm⟩
    with hq
  have hq0 : q ≠ 0 := by
    intro h0
    have hnat : q.natDegree = (GPoly.toPoly (T.MPr m h1.of_succ) D.Pc).natDegree := by
      rw [hq, natDegree_sub_C, natDegree_map]
    rw [h0, natDegree_zero] at hnat
    have := G.dP
    omega
  refine IsAlgebraic.isIntegral ⟨q, hq0, ?_⟩
  have hcomp : (algebraMap (T.F (m + 1)) L).comp f = algebraMap (T.F m) L := RingHom.ext fun _ ↦ rfl
  rw [hq, aeval_def, eval₂_sub, eval₂_map, eval₂_C, hcomp, ← aeval_def]
  have := G.eP
  rw [L223.ε] at this
  rw [this]
  exact sub_self _

set_option maxHeartbeats 1600000 in
-- the strong Liouville theorem, the lift of the tower and the decision in the lift
/-- **The decision in `θ` is complete.** If the integral of `Nu(θ)/De(θ)` is elementary, the
answer of `thTM` is `some (W, some (ρ, _))` and the integral of `ρ ∈ F_m` is elementary. -/
theorem thTM_nec (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true)
    (Pp : List (GPoly (LC m))) (θ : L)
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (Nu De : GPoly (LC (m + 1))) (rts : List (LC m × ℕ)) (h1 : T.Tr (m + 1))
    (W : GPoly (LC m)) (o : Option (LC m × List (LC m)))
    (h : thTM Fc ks lv m Pp Nu De rts = some (W, o))
    (hf : HasElementaryIntegral (T.evθ m h1 θ Nu / T.evθ m h1 θ De)) :
    ∃ r gs, o = some (r, gs) ∧ HasElementaryIntegral (T.ev m r) := by
  classical
  obtain ⟨E₁, _, _, _, _, hE₁, g, hg⟩ := hf
  haveI : CharZero E₁ := charZero_of_injective_algebraMap (algebraMap L E₁).injective
  obtain ⟨ι, s', c, u, v, hdata, hv, heqL⟩ := liouville_strong hE₁ _ g hg
  obtain ⟨TE, hTEn, hTEts, hTEev, hTEmem⟩ := T.exists_lift E₁
  set ψ := algebraMap L E₁ with hψ
  have MSE := TE.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTE : TE.Tr (m + 1) := MSE.hyp.tr
  have hTEm : TE.Tr m := hTE.of_succ
  have hPE : ∀ P : GPoly (LC m), TE.evP m P = ψ (T.evP m P) := fun P ↦ by
    rw [← TE.sem_poly_code m hTE, ← T.sem_poly_code m h1]
    exact (TE.sem_MP (m + 1) hTE _).trans ((hTEev (m + 1) _).trans
      (congrArg ψ (T.sem_MP (m + 1) h1 _).symm))
  have hsemE : ∀ c0 : LC (m + 1), (((TE.MPr (m + 1) hTE).sem c0 : TE.F (m + 1)) : E₁) =
      ψ (((T.MPr (m + 1) h1).sem c0 : T.F (m + 1)) : L) := fun c0 ↦ by
    rw [MPr_sem, MPr_sem, TE.sem_MP, T.sem_MP, hTEev]
  have hθE : ∑ i ∈ Finset.range Pp.length, TE.evP m (Pp.getD i []) * (ψ θ) ^ i = 0 := by
    simp only [hPE, ← map_pow, ← map_mul, ← map_sum, hθ, map_zero]
  have hconstC : ∀ z : E₁, z′ = 0 → z ∈ Set.range (algebraMap (TE.F m) E₁) := fun z hz ↦ by
    obtain ⟨c0, hc0⟩ := TE.hconst z hz
    exact ⟨⟨z, hc0 ▸ TE.const_mem m c0⟩, rfl⟩
  obtain ⟨a, D, hk, hg', G, hV, hrun⟩ := TE.th_gsM m hTE (ψ θ) Pp hθE Nu De rts _ h
  set T₁ : IntermediateField (TE.F m) E₁ := (TE.F m)⟮ψ θ⟯ with hT₁
  have htT : TE.ts m ∈ T₁ := by
    rw [← G.eP, L223.ε, aeval_eq_sum_range]
    exact sum_mem fun i _ ↦
      T₁.toSubalgebra.smul_mem (pow_mem (mem_adjoin_simple_self (TE.F m) (ψ θ)) i) _
  have hxT : ∀ w ∈ TE.F (m + 1), w ∈ T₁ := fun w hw ↦
    (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr htT))
      ((TE.mem_F_succ).mp hw)
  have hLT : ∀ z : L, ψ z ∈ T₁ := by
    intro z
    have hz := hgen z
    induction hz using IntermediateField.adjoin_induction with
    | mem w hw =>
      rw [Set.mem_singleton_iff] at hw
      subst hw
      exact mem_adjoin_simple_self _ _
    | algebraMap w => exact hxT _ (hTEmem (m + 1) _ w.2)
    | add w₁ w₂ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | mul w₁ w₂ _ _ h₁ h₂ => rw [map_mul]; exact mul_mem h₁ h₂
    | inv w _ h₁ => rw [map_inv₀]; exact inv_mem h₁
  have hCT : ∀ w ∈ Differential.constField L E₁, w ∈ T₁ := by
    intro w hw
    induction hw using IntermediateField.adjoin_induction with
    | mem w hw =>
      obtain ⟨c0, hc0⟩ := hconstC w hw
      rw [← hc0]
      exact T₁.algebraMap_mem c0
    | algebraMap z => exact hLT z
    | add w₁ w₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | mul w₁ w₂ _ _ h₁ h₂ => exact mul_mem h₁ h₂
    | inv w _ h₁ => exact inv_mem h₁
  set c₁ : ι → TE.F m := fun i ↦ if h : i ∈ s' then Classical.choose (hconstC (c i) (hdata i h).1)
    else 0 with hc₁
  have hc₁v : ∀ i ∈ s', algebraMap (TE.F m) E₁ (c₁ i) = c i := fun i hi ↦ by
    simp only [hc₁, dif_pos hi]
    exact Classical.choose_spec (hconstC (c i) (hdata i hi).1)
  have hc₁d : ∀ i, (c₁ i)′ = 0 := fun i ↦ by
    by_cases hi : i ∈ s'
    · apply (algebraMap (TE.F m) E₁).injective
      rw [← deriv_algebraMap, hc₁v i hi, (hdata i hi).1, map_zero]
    · simp only [hc₁, dif_neg hi, Derivation.map_zero]
  have hev : ∀ Q : GPoly (LC (m + 1)), TE.evθ m hTE (ψ θ) Q = ψ (T.evθ m h1 θ Q) := fun Q ↦ by
    rw [TE.evθ_list, T.evθ_list, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_pow, hsemE]
  have hL : TE.evθ m hTE (ψ θ) Nu / TE.evθ m hTE (ψ θ) De =
      ∑ i ∈ s', algebraMap (TE.F m) E₁ (c₁ i) * logDeriv (u i) + v′ := by
    rw [hev, hev, ← map_div₀, show ψ _ = _ from heqL]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hc₁v i hi]
  obtain ⟨r, gs, a', hr, hk', p, b₀, e, γ, hp, he, hγ, hsem⟩ := TE.thTM_form hmon hdeg m
    (by omega) hc hTE (ψ θ) Pp hθE Nu De rts s' c₁ (fun i _ ↦ hc₁d i) u
    (fun i hi ↦ ⟨(hdata i hi).2.2, hCT _ (hdata i hi).2.1⟩) v (hCT v hv) hL W o h
  refine ⟨r, gs, hr, ?_⟩
  -- the Liouville form of `ρ`, in `E₁`
  have hng : (-γ)′ = 0 := by rw [map_neg, hγ, neg_zero]
  set l : List (E₁ × E₁) := (((-γ : TE.F m) : E₁), ((p : TE.F m) : E₁)) ::
    s'.toList.map fun i ↦ (((c₁ i : TE.F m) : E₁), ((e i : TE.F m) : E₁)) with hl0
  have hl : ∀ q ∈ l, q.1′ = 0 ∧ q.2 ≠ 0 := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨?_, fun h0 ↦ hp (Subtype.ext h0)⟩
      have h2 : (algebraMap (TE.F m) E₁ (-γ))′ = algebraMap (TE.F m) E₁ (-γ)′ := rfl
      rw [hng, map_zero] at h2
      exact h2
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi' := Finset.mem_toList.mp hi
      refine ⟨?_, fun h0 ↦ he i hi' (Subtype.ext h0)⟩
      have h2 : (algebraMap (TE.F m) E₁ (c₁ i))′ = algebraMap (TE.F m) E₁ (c₁ i)′ := rfl
      rw [hc₁d i, map_zero] at h2
      exact h2
  have hform := hasElementaryIntegral_of_liouville_form
    (((b₀ + γ * TE.val m a' : TE.F m) : E₁)) l hl
  have hK : (b₀ + γ * TE.val m a')′ + (-γ * logDeriv p + ∑ i ∈ s', c₁ i * logDeriv (e i)) =
      b₀′ + (∑ i ∈ s', c₁ i * logDeriv (e i) + γ * ((TE.val m a')′ - logDeriv p)) := by
    rw [map_add, Derivation.leibniz, hγ]
    simp only [smul_eq_mul, mul_zero, add_zero]
    ring
  have hsumeq : (((b₀ + γ * TE.val m a' : TE.F m) : E₁))′ +
      (l.map fun q ↦ q.1 * logDeriv q.2).sum = ψ (T.ev m r) := by
    rw [← hTEev, ← TE.coe_sem_MPr m hTEm, hsem, ← hK, hl0, List.map_cons, List.sum_cons,
      List.map_map, Finset.sum_map_toList]
    have e3 : (((b₀ + γ * TE.val m a')′ +
        (-γ * logDeriv p + ∑ i ∈ s', c₁ i * logDeriv (e i)) : TE.F m) : E₁) =
        (((b₀ + γ * TE.val m a')′ : TE.F m) : E₁) + (((-γ * logDeriv p : TE.F m) : E₁) +
          ∑ i ∈ s', ((c₁ i * logDeriv (e i) : TE.F m) : E₁)) := by
      rw [IntermediateField.coe_add, IntermediateField.coe_add, AddSubmonoidClass.coe_finsetSum]
    rw [e3]
    rfl
  rw [hsumeq] at hform
  exact HasElementaryIntegral.of_extension hE₁ hform

/-- **An answer `some (W, none)` proves that the integral is not elementary.** -/
theorem thTM_not (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true)
    (Pp : List (GPoly (LC m))) (θ : L)
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (Nu De : GPoly (LC (m + 1))) (rts : List (LC m × ℕ)) (h1 : T.Tr (m + 1))
    (W : GPoly (LC m)) (h : thTM Fc ks lv m Pp Nu De rts = some (W, none)) :
    ¬ HasElementaryIntegral (T.evθ m h1 θ Nu / T.evθ m h1 θ De) := fun hf ↦ by
  obtain ⟨r, gs, hr, -⟩ := T.thTM_nec hmon hdeg m hn hc Pp θ hθ hgen Nu De rts h1 W none h hf
  cases hr

/-- **With `some (W, some (ρ, _))`, the integral is elementary iff that of `ρ ∈ F_m` is.** -/
theorem thTM_iff (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true)
    (Pp : List (GPoly (LC m))) (θ : L)
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (Nu De : GPoly (LC (m + 1))) (rts : List (LC m × ℕ)) (h1 : T.Tr (m + 1))
    (W : GPoly (LC m)) (r : LC m) (gs : List (LC m))
    (h : thTM Fc ks lv m Pp Nu De rts = some (W, some (r, gs))) :
    HasElementaryIntegral (T.evθ m h1 θ Nu / T.evθ m h1 θ De) ↔
      HasElementaryIntegral (T.ev m r) := by
  constructor
  · intro hf
    obtain ⟨r', gs', hr', hel⟩ :=
      T.thTM_nec hmon hdeg m hn hc Pp θ hθ hgen Nu De rts h1 W _ h hf
    cases hr'
    exact hel
  · exact T.thTM_suff m h1 θ Pp hθ Nu De rts W r gs h

/-- **The decision**: `elMWFR` on `ρ` decides the integral of `Nu(θ)/De(θ)`. -/
theorem thTM_decides (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true)
    (Pp : List (GPoly (LC m))) (θ : L)
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (Nu De : GPoly (LC (m + 1))) (rts : List (LC m × ℕ)) (h1 : T.Tr (m + 1))
    (W : GPoly (LC m)) (r : LC m) (gs : List (LC m))
    (h : thTM Fc ks lv m Pp Nu De rts = some (W, some (r, gs)))
    (N : ℕ) (o0 : Option (ADW (m + 1)))
    (hτ : elMWFR Fc ks lv (m + 1) ([r], [(MOr Fc ks m).one]) N = some o0) :
    HasElementaryIntegral (T.evθ m h1 θ Nu / T.evθ m h1 θ De) ↔ o0.isSome = true := by
  rw [T.thTM_iff hmon hdeg m hn hc Pp θ hθ hgen Nu De rts h1 W r gs h,
    ← T.ev_lift233 m h1.of_succ r]
  exact Front.tauP_iff hmon hdeg hsh m T hn hc θ
    (T.th_integralM m h1 θ Pp hθ Nu De rts _ h) hgen _ N o0 hτ

end MTower

end Curves.MT
