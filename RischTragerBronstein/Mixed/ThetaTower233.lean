import RischTragerBronstein.Mixed.ThetaDec233
import RischTragerBronstein.Mixed.ThetaIrr233
import RischTragerBronstein.Mixed.MTBaseLine
import RischTragerBronstein.Mixed.NKTrace
import RischTragerBronstein.Mixed.FrontNKP193

/-!
# (a233) The decision in `θ` over a tower: `∑ pᵢ(t) θⁱ = 0` of degree one in `t = exp a`

Over a tower `F₀ ⊆ … ⊆ F_m ⊆ F_m(t)`, `t = exp a` the top generator, and a curve
`A₀(θ) + c₁ t = 0` (`A₀ ∈ F_m[Y]`, `c₁ ∈ F_m`), for an integrand that is a polynomial in `θ` over
`F_m` (after `t = −A₀(θ)/c₁`):

* `thT` — the decision of `Mixed/ThetaDec233.lean` with the Risch equations over `F_m` solved by
  `prdeC` (`slvT`; only its refusals are trusted, `slvT_none`);
* **`thT_E`**: an answer `some (W, some r)` is the identity `f = (W(θ))′ + r`, `r ∈ F_m`;
* `thIrr`, **`thIrr_spec`**: at `m = 0` over a line, `P = κ (α(Y) + c + d·x)` with `κ ≠ 0` a constant, `α`
  monic with constant coefficients and `d ≠ 0` a constant: `P/κ` is irreducible in every realization (over every
  field of constants);
* **`thT_nec`**: with that gate, if `∫ f` is elementary then the answer is `some (W, some r)` and
  `∫ r` is elementary — so an answer `some (W, none)` proves that `∫ f` is not elementary, and
  with `some (W, some r)` the integral of `f` is elementary iff that of `r ∈ F_m` is
  (**`thT_iff`**), which `elMWFR` decides (**`thT_decides`**).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

section Defs

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m)

/-- `A₀`: the part of the curve without `t`. -/
def thA0 (m : ℕ) (Pp : List (GPoly (LC m))) : GPoly (LC m) :=
  Pp.map fun p ↦ p.getD 0 (MOr Fc ks m).zero

/-- `A₁`: the coefficient of `t` in the curve, a polynomial in `Y`. -/
def thA1 (m : ℕ) (Pp : List (GPoly (LC m))) : GPoly (LC m) :=
  Pp.map fun p ↦ p.getD 1 (MOr Fc ks m).zero

/-- `c₁`: the coefficient of `t`, when `A₁` is a constant. -/
def thC1 (m : ℕ) (Pp : List (GPoly (LC m))) : LC m :=
  (thA1 Fc ks m Pp).getD 0 (MOr Fc ks m).zero

/-- `P = −A₀/c₁`: `P(θ) = t`. -/
def thP (m : ℕ) (Pp : List (GPoly (LC m))) : GPoly (LC m) :=
  GPoly.mul (MOr Fc ks m) [(MOr Fc ks m).neg ((MOr Fc ks m).inv (thC1 Fc ks m Pp))]
    (thA0 Fc ks m Pp)

/-- The Risch equation `b′ + (i/n)(a′ − pₙ′/pₙ) b = g` over `F_m`, by `prdeC`. -/
def slvT (m : ℕ) (a : LC m) (D : T233.TD (LC m)) (i : ℕ) (g : LC m) : Option (LC m) :=
  match (prdeC Fc ks lv m
      ⟨(MOr Fc ks m).mul (P193.qC (MOr Fc ks m) ((i : ℚ) / D.n)) a,
        [(P193.qC (MOr Fc ks m) (-((i : ℚ) / D.n)), D.Pc.getD D.n (MOr Fc ks m).zero)]⟩
      [g]).find? (fun r ↦ decide (r.1.getD 0 0 ≠ 0)) with
  | some r => some ((MOr Fc ks m).mul (P193.qC (MOr Fc ks m) (r.1.getD 0 0)⁻¹) r.2)
  | none => none

/-- The integrand `Nu/De` as a quotient of polynomials in `θ` over `F_m`. -/
def thND (m : ℕ) (Pp : List (GPoly (LC m))) (Nu De : GPoly (LC (m + 1))) : L223.Fr (LC m) :=
  L223.fdiv (MOr Fc ks m)
    (L223.yfr (MOr Fc ks m) (thA0 Fc ks m Pp) [thC1 Fc ks m Pp] Nu)
    (L223.yfr (MOr Fc ks m) (thA0 Fc ks m Pp) [thC1 Fc ks m Pp] De)

/-- **The decision in `θ` over the tower.** `some (W, some r)`: `f = (W(θ))′ + r`;
`some (W, none)`: no Liouville form (when the place above `t = 0` is single, `thIrr`). -/
def thT (m : ℕ) (Pp : List (GPoly (LC m))) (Nu De : GPoly (LC (m + 1))) :
    Option (GPoly (LC m) × Option (LC m)) :=
  match ks m with
  | .prim _ => none
  | .exp a =>
    if Pp.all (fun p ↦ decide (p.length ≤ 2)) && T233.degLe (MOr Fc ks m) (thA1 Fc ks m Pp) 0 &&
        !GPoly.isZero (MOr Fc ks m)
          (L223.yfr (MOr Fc ks m) (thA0 Fc ks m Pp) [thC1 Fc ks m Pp] Nu).2 &&
        !GPoly.isZero (MOr Fc ks m)
          (L223.yfr (MOr Fc ks m) (thA0 Fc ks m Pp) [thC1 Fc ks m Pp] De).2 then
      T233.thRun (MOr Fc ks m) (slvT Fc ks lv m a) (wKC (MO Fc ks m) (.exp a))
        (thA0 Fc ks m Pp) [thC1 Fc ks m Pp] (thND Fc ks m Pp Nu De)
    else none

/-- **A single place above `t = 0`**, at level `0` over a line: `P = κ (α(Y) + c + d·x)`, `κ ≠ 0`
a constant, `α` monic with constant coefficients, `d ≠ 0` a constant. -/
def thIrr0 (Pp : List (GPoly (LC 0))) : Bool :=
  let O := MOr Fc ks 0
  let Pc := thP Fc ks 0 Pp
  let n := Pc.length - 1
  isLine Fc && decide (1 ≤ n) && T233.degLe O Pc n &&
    !O.isZero (Pc.getD n O.zero) &&
    (List.range n).all (fun j ↦ O.isZero (O.deriv (Pc.getD (j + 1) O.zero))) &&
    !O.isZero (O.deriv (Pc.getD 0 O.zero)) && O.isZero (O.deriv (O.deriv (Pc.getD 0 O.zero)))

/-- The gate at any level (`false` above level `0`). -/
def thIrr : (m : ℕ) → List (GPoly (LC m)) → Bool
  | 0, Pp => thIrr0 Fc ks Pp
  | _ + 1, _ => false

end Defs

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

lemma deriv_ratCast233 {K : Type*} [Field K] [Differential K] [CharZero K] (q : ℚ) :
    ((q : K))′ = 0 := by
  rw [Rat.cast_def, Derivation.leibniz_div]
  simp

lemma thT_unfold (m : ℕ) (Pp : List (GPoly (LC m))) (Nu De : GPoly (LC (m + 1)))
    (x : GPoly (LC m) × Option (LC m)) (h : thT Fc ks lv m Pp Nu De = some x) :
    ∃ a, ks m = .exp a ∧ (∀ p ∈ Pp, p.length ≤ 2) ∧
      T233.degLe (MOr Fc ks m) (thA1 Fc ks m Pp) 0 = true ∧
      GPoly.isZero (MOr Fc ks m)
        (L223.yfr (MOr Fc ks m) (thA0 Fc ks m Pp) [thC1 Fc ks m Pp] Nu).2 = false ∧
      GPoly.isZero (MOr Fc ks m)
        (L223.yfr (MOr Fc ks m) (thA0 Fc ks m Pp) [thC1 Fc ks m Pp] De).2 = false ∧
      T233.thRun (MOr Fc ks m) (slvT Fc ks lv m a) (wKC (MO Fc ks m) (.exp a))
        (thA0 Fc ks m Pp) [thC1 Fc ks m Pp] (thND Fc ks m Pp Nu De) = some x := by
  unfold thT at h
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

/-- The hypotheses of `Mixed/ThetaDec233.lean` on a root `θ` of the curve. -/
lemma th_base (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (Pp : List (GPoly (LC m)))
    (hlen : ∀ p ∈ Pp, p.length ≤ 2)
    (hA1 : T233.degLe (MOr Fc ks m) (thA1 Fc ks m Pp) 0 = true)
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (a : LC m) (hk : ks m = .exp a) :
    Transcendental (T.F m) (T.ts m) ∧
    (T.ts m)′ = L223.τ (T.MPr m h1.of_succ) (T.ts m) (wKC (MO Fc ks m) (.exp a)) ∧
    L223.ε (T.MPr m h1.of_succ) θ (thA0 Fc ks m Pp) +
      L223.ε (T.MPr m h1.of_succ) θ [thC1 Fc ks m Pp] * T.ts m = 0 := by
  have htr : Transcendental (T.F m) (T.ts m) := h1 m (Nat.lt_succ_self m)
  refine ⟨htr, ?_, ?_⟩
  · rw [← hk, L223.τ, T.toPoly_MPr223, T.toPoly_wKC m h1.of_succ (T.lt_of_transcendental htr)]
    exact T.deriv_ts_aeval m
  · have h0 := (T.lin_rel m h1.of_succ θ Pp hlen).trans hθ
    have e : L223.ε (T.MPr m h1.of_succ) θ (thA1 Fc ks m Pp) =
        L223.ε (T.MPr m h1.of_succ) θ [thC1 Fc ks m Pp] := by
      simp only [L223.ε]
      congr 1
      rw [eq_C_of_natDegree_le_zero (T233.degLe_spec (T.MPr m h1.of_succ) _ _ hA1),
        T233.coeffG, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero]
      rfl
    rw [← e]
    exact h0

/-- What an answer of `thT` establishes on a root `θ`: the gate and the value of the integrand. -/
lemma th_gs (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (Pp : List (GPoly (LC m)))
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (Nu De : GPoly (LC (m + 1))) (x : GPoly (LC m) × Option (LC m))
    (h : thT Fc ks lv m Pp Nu De = some x) :
    ∃ a D, ks m = .exp a ∧
      T233.thGate (MOr Fc ks m) (wKC (MO Fc ks m) (.exp a)) (thA0 Fc ks m Pp) [thC1 Fc ks m Pp]
        (thND Fc ks m Pp Nu De) = some D ∧
      T233.GS (T.MPr m h1.of_succ) θ (T.ts m) (wKC (MO Fc ks m) (.exp a)) (thA0 Fc ks m Pp)
        [thC1 Fc ks m Pp] (thND Fc ks m Pp Nu De) D ∧
      L223.V (T.MPr m h1.of_succ) θ (thND Fc ks m Pp Nu De) =
        T.evθ m h1 θ Nu / T.evθ m h1 θ De ∧
      T233.thRun (MOr Fc ks m) (slvT Fc ks lv m a) (wKC (MO Fc ks m) (.exp a))
        (thA0 Fc ks m Pp) [thC1 Fc ks m Pp] (thND Fc ks m Pp Nu De) = some x := by
  obtain ⟨a, hk, hlen, hA1, hnu, hde, hrun⟩ := thT_unfold m Pp Nu De x h
  obtain ⟨htr, ht, hrel⟩ := T.th_base m h1 θ Pp hlen hA1 hθ a hk
  obtain ⟨D, hg⟩ := T233.thRun_gate _ _ _ _ _ _ hrun
  have G := T233.gate_spec (fun _ ↦ rfl) (T.MPr m h1.of_succ) θ (T.ts m) htr _ _ _ ht hrel _ D hg
  refine ⟨a, D, hk, hg, G, ?_, hrun⟩
  rw [thND, L223.V_fdiv, L223.V_yfr _ θ (T.ts m) G.H Nu (G.H.inj _ hnu),
    L223.V_yfr _ θ (T.ts m) G.H De (G.H.inj _ hde), T.valY_MPr m h1, T.valY_MPr m h1]

/-- **An answer `some (W, some r)` is an identity**: `Nu(θ)/De(θ) = (W(θ))′ + r`. -/
theorem thT_E (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (Pp : List (GPoly (LC m)))
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (Nu De : GPoly (LC (m + 1))) (W : GPoly (LC m)) (r : LC m)
    (h : thT Fc ks lv m Pp Nu De = some (W, some r)) :
    T.evθ m h1 θ Nu / T.evθ m h1 θ De =
      (L223.ε (T.MPr m h1.of_succ) θ W)′ + T.ev m r := by
  obtain ⟨a, hk, hlen, hA1, hnu, hde, hrun⟩ := thT_unfold m Pp Nu De _ h
  obtain ⟨htr, ht, hrel⟩ := T.th_base m h1 θ Pp hlen hA1 hθ a hk
  obtain ⟨a', D, -, -, -, hV, -⟩ := T.th_gs m h1 θ Pp hθ Nu De _ h
  have key := T233.th_E (fun _ ↦ rfl) (T.MPr m h1.of_succ) θ (T.ts m) _ htr _ _ _ ht hrel _ W r hrun
  rw [← hV, key, ← T.coe_sem_MPr m h1.of_succ]
  rfl

/-- **Only the refusals of the solver are trusted**: `slvT … = none` means that the Risch equation
has no solution in `F_m`. -/
lemma slvT_none (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hm : m ≤ T.n) (hc : certC Fc ks lv m = true) (h : T.Tr m) (a : LC m)
    (D : T233.TD (LC m)) (i : ℕ) (g : LC m) (hs : slvT Fc ks lv m a D i g = none) (y : T.F m) :
    y′ + ((i : T.F m) * ((((T.MPr m h).sem a)′ -
      logDeriv ((T.MPr m h).sem (D.Pc.getD D.n (MOr Fc ks m).zero))) / (D.n : T.F m))) * y ≠
        (T.MPr m h).sem g := by
  intro heq
  have MS := T.mspecs hmon hdeg lv m hm hc
  set fr : FRep (LC m) := ⟨(MOr Fc ks m).mul (P193.qC (MOr Fc ks m) ((i : ℚ) / D.n)) a,
    [(P193.qC (MOr Fc ks m) (-((i : ℚ) / D.n)), D.Pc.getD D.n (MOr Fc ks m).zero)]⟩ with hfr
  have hq : ∀ q : ℚ, (T.MP m MS.hyp.tr).sem (P193.qC (MOr Fc ks m) q) = (q : T.F m) :=
    fun q ↦ sem_qC (MOr Fc ks m) (T.MPr m h) q
  have hok : FRepOK (T.MP m MS.hyp.tr) fr := by
    intro cw hcw
    rw [hfr, List.mem_singleton] at hcw
    subst hcw
    change ((T.MP m MS.hyp.tr).sem (P193.qC (MOr Fc ks m) (-((i : ℚ) / D.n))))′ = 0
    rw [hq, deriv_ratCast233]
  have hiff := T.rdeOKFr_iff m MS.hyp.tr fr (MS.rde fr hok) g
  have hsem : (T.MP m MS.hyp.tr).sem (fCode (MO Fc ks m) fr) =
      (i : T.F m) * ((((T.MPr m h).sem a)′ -
        logDeriv ((T.MPr m h).sem (D.Pc.getD D.n (MOr Fc ks m).zero))) / (D.n : T.F m)) := by
    rw [sem_fCode, hfr, logSumV]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hq]
    have e1 : (T.MP m MS.hyp.tr).sem ((MOr Fc ks m).mul
        (P193.qC (MOr Fc ks m) ((i : ℚ) / D.n)) a) = (((i : ℚ) / D.n : ℚ) : T.F m) *
          (T.MPr m h).sem a := by
      change (T.MPr m h).sem _ = _
      rw [(T.MPr m h).sem_mul, sem_qC]
    rw [e1, Derivation.leibniz, deriv_ratCast233]
    simp only [smul_eq_mul, mul_zero, add_zero]
    change _ + _ * logDeriv ((T.MPr m h).sem _) = _
    push_cast
    ring
  have hok' := hiff.mp ⟨y, by rw [hsem]; exact heq⟩
  unfold rdeOKFr at hok'
  rw [List.any_eq_true] at hok'
  obtain ⟨r, hr, hp⟩ := hok'
  unfold slvT at hs
  cases hf : (prdeC Fc ks lv m fr [g]).find? (fun r ↦ decide (r.1.getD 0 0 ≠ 0)) with
  | some r' => rw [← hfr, hf] at hs; simp at hs
  | none => exact List.find?_eq_none.mp hf r hr hp

/-- **Completeness over the tower**: with `P` monic and irreducible over `F_m`, a Liouville form
of the integrand over `F_m(θ)` forces the answer `some (W, some r)` and gives a Liouville form of
`r` over `F_m`. -/
theorem thT_form (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : m + 1 ≤ T.n) (hc : certC Fc ks lv (m + 1) = true) (h1 : T.Tr (m + 1)) (θ : L)
    (Pp : List (GPoly (LC m)))
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (Nu De : GPoly (LC (m + 1)))
    (hirr : ∃ (κ : T.F m) (q : (T.F m)[X]), κ ≠ 0 ∧ κ′ = 0 ∧
      GPoly.toPoly (T.MPr m h1.of_succ) (thP Fc ks m Pp) = C κ * q ∧ Irreducible q ∧ q.Monic)
    {ι : Type*} (s : Finset ι) (c : ι → T.F m) (hcc : ∀ i ∈ s, (c i)′ = 0) (u : ι → L)
    (hu : ∀ i ∈ s, u i ≠ 0 ∧ u i ∈ (T.F m)⟮θ⟯) (v : L) (hv : v ∈ (T.F m)⟮θ⟯)
    (hL : T.evθ m h1 θ Nu / T.evθ m h1 θ De =
      ∑ i ∈ s, algebraMap (T.F m) L (c i) * logDeriv (u i) + v′)
    (W : GPoly (LC m)) (o : Option (LC m)) (h : thT Fc ks lv m Pp Nu De = some (W, o)) :
    ∃ r a, o = some r ∧ ks m = .exp a ∧ ∃ (b₀ : T.F m) (e : ι → T.F m) (γ : T.F m),
      (∀ i ∈ s, e i ≠ 0) ∧ γ′ = 0 ∧
      (T.MPr m h1.of_succ).sem r =
        b₀′ + (∑ i ∈ s, c i * logDeriv (e i) + γ * (T.val m a)′) := by
  obtain ⟨a, hk, hlen, hA1, hnu, hde, hrun⟩ := thT_unfold m Pp Nu De _ h
  obtain ⟨htr, ht, hrel⟩ := T.th_base m h1 θ Pp hlen hA1 hθ a hk
  obtain ⟨a', D, -, -, -, hV, -⟩ := T.th_gs m h1 θ Pp hθ Nu De _ h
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
  obtain ⟨r, hr, b₀, e, γ, he, hγ, hsem⟩ := T233.th_form (fun _ ↦ rfl) (T.MPr m h1.of_succ) θ
    (T.ts m) (slvT Fc ks lv m a) htr _ _ _ ht hrel _
    (fun D' hD' ↦ by rw [(T233.thGate_Pc _ _ _ _ D' hD').1]; exact hirr) hhom
    (fun D' hD' i g hs y ↦ by
      have h3 := T.slvT_none hmon hdeg m (by omega) hcm h1.of_succ a D' i g hs y
      have h4 : (T.MPr m h1.of_succ).sem a = T.val m a := T.sem_MP_F m h1.of_succ a
      rw [h4] at h3
      rw [hη]
      exact h3)
    s c hcc u hu v hv (hV.trans hL) W o hrun
  exact ⟨r, a, hr, hk, b₀, e, γ, he, hγ, by rw [hsem, hη]⟩

/-- **A single place above `t = 0`** in every realization: `P = κ q` with `κ ≠ 0` a constant and
`q` monic and irreducible over `F₀ = Cc(x)`. -/
theorem thIrr_spec (h : T.Tr 0) (Pp : List (GPoly (LC 0))) (hI : thIrr0 Fc ks Pp = true) :
    ∃ (κ : T.F 0) (q : (T.F 0)[X]), κ ≠ 0 ∧ κ′ = 0 ∧
      GPoly.toPoly (T.MPr 0 h) (thP Fc ks 0 Pp) = C κ * q ∧ Irreducible q ∧ q.Monic := by
  classical
  unfold thIrr0 at hI
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at hI
  obtain ⟨⟨⟨⟨⟨⟨hl, hn1⟩, hdeg⟩, hlead⟩, hcst⟩, hd0⟩, hdd⟩ := hI
  set M := T.MPr 0 h with hM
  set O := MOr Fc ks 0 with hO
  set Pc := thP Fc ks 0 Pp with hPc
  set n := Pc.length - 1 with hn
  set P0 := GPoly.toPoly M Pc with hP0
  have hP0n : P0.natDegree ≤ n := T233.degLe_spec M _ _ hdeg
  set κ := P0.coeff n with hκ
  have hκ0 : κ ≠ 0 := by
    intro h0
    have : M.sem (Pc.getD n O.zero) = 0 := by rw [← T233.coeffG]; exact h0
    rw [(M.isZero_iff _).mpr this] at hlead
    cases hlead
  have hc0d : ∀ j, 1 ≤ j → (P0.coeff j)′ = 0 := by
    intro j hj
    by_cases hjn : j ≤ n
    · have := hcst (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at this
      have h2 := (M.isZero_iff _).mp this
      rw [M.sem_deriv] at h2
      rw [hP0, T233.coeffG]
      exact h2
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact Derivation.map_zero _
  have hκd : κ′ = 0 := hc0d n hn1
  have hκi : (κ⁻¹)′ = 0 := by rw [Derivation.leibniz_inv, hκd, smul_zero]
  set P := C κ⁻¹ * P0 with hP
  have hcf : ∀ j, P.coeff j = κ⁻¹ * P0.coeff j := fun j ↦ by rw [hP, coeff_C_mul]
  have hcfd : ∀ j, (P.coeff j)′ = κ⁻¹ * (P0.coeff j)′ := fun j ↦ by
    rw [hcf, Derivation.leibniz, hκi]; simp
  have hPn : P.natDegree ≤ n := (natDegree_C_mul_le _ _).trans hP0n
  have hcn : P.coeff n = 1 := by rw [hcf]; exact inv_mul_cancel₀ hκ0
  have hmon : P.Monic := monic_of_natDegree_le_of_coeff_eq_one n hPn hcn
  have hnat : P.natDegree = n :=
    le_antisymm hPn (le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero))
  refine ⟨κ, P, hκ0, hκd,
    by rw [hP, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hκ0, C_1, one_mul], ?_, hmon⟩
  -- the constants of `F₀`
  have hDA : ∀ z : T.F 0, (algebraMap (T.F 0) L z)′ = algebraMap (T.F 0) L z′ := fun _ ↦ rfl
  have hinjL : Function.Injective (algebraMap (T.F 0) L) := (algebraMap (T.F 0) L).injective
  have hconst : ∀ z : T.F 0, z′ = 0 → ∃ c : Cc, algebraMap Cc (T.F 0) c = z := by
    intro z hz
    obtain ⟨c, hc⟩ := T.hconst (z : L) (by
      have := hDA z
      rw [hz, map_zero] at this
      exact this)
    exact ⟨c, Subtype.ext hc⟩
  have hCK : ∀ c : Cc, (algebraMap Cc (T.F 0) c)′ = 0 := fun c ↦ by
    apply hinjL
    rw [← hDA, map_zero]
    have e2 : (algebraMap Cc L c)′ = algebraMap Cc L c′ := deriv_algebraMap c
    rw [T.hC, map_zero] at e2
    exact e2
  -- `x`
  have hxm : T.S.x ∈ T.F 0 := by
    change T.S.x ∈ Cc⟮T.S.x⟯⟮T.S.y⟯
    exact IntermediateField.algebraMap_mem _
      (⟨T.S.x, mem_adjoin_simple_self Cc T.S.x⟩ : Cc⟮T.S.x⟯)
  set x : T.F 0 := ⟨T.S.x, hxm⟩ with hx
  have hx' : x′ = 1 := by
    apply hinjL
    rw [← hDA, map_one]
    exact T.hx
  have hxtr : Transcendental Cc x :=
    (transcendental_algebraMap_iff hinjL).mp (by exact T.S.htr)
  have hgenx : ∀ z : T.F 0, ∃ a b : Cc[X], z = aeval x a / aeval x b := by
    intro z
    have hz : (z : L) ∈ Cc⟮T.S.x⟯⟮T.S.y⟯ := z.2
    have hy : T.S.y ∈ (⊥ : IntermediateField Cc⟮T.S.x⟯ L) := by
      rw [IntermediateField.mem_bot]
      refine ⟨⟨T.S.y, ?_⟩, rfl⟩
      rw [T.line_y hl]
      refine neg_mem ?_
      rw [← aeval_map_algebraMap Cc, aeval_eq_sum_range]
      exact sum_mem fun i _ ↦
        (Cc⟮T.S.x⟯).toSubalgebra.smul_mem (pow_mem (mem_adjoin_simple_self Cc T.S.x) i) _
    rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr hy, IntermediateField.mem_bot] at hz
    obtain ⟨w, hw⟩ := hz
    obtain ⟨a, b, hab⟩ := (IntermediateField.mem_adjoin_simple_iff Cc (w : L)).mp w.2
    refine ⟨a, b, Subtype.ext ?_⟩
    have e1 : ∀ p : Cc[X], ((aeval x p : T.F 0) : L) = aeval T.S.x p := fun p ↦
      (aeval_algebraMap_apply L x p).symm
    rw [IntermediateField.coe_div, e1, e1, ← hab]
    exact hw.symm
  -- the coefficients
  have hcoefd : ∀ j, 1 ≤ j → (P.coeff j)′ = 0 := fun j hj ↦ by
    rw [hcfd, hc0d j hj, mul_zero]
  obtain ⟨d, hd⟩ : ∃ d : Cc, algebraMap Cc (T.F 0) d = (P.coeff 0)′ := by
    refine hconst _ ?_
    have h2 := (M.isZero_iff _).mp hdd
    rw [M.sem_deriv, M.sem_deriv] at h2
    have h3 : (P0.coeff 0)′′ = 0 := by rw [hP0, T233.coeffG]; exact h2
    rw [hcfd, Derivation.leibniz, hκi, h3]; simp
  have hd0' : d ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hd
    have h4 : (P0.coeff 0)′ = 0 := by
      have h5 := hd.symm
      rw [hcfd] at h5
      exact (mul_eq_zero.mp h5).resolve_left (inv_ne_zero hκ0)
    have : M.sem (O.deriv (Pc.getD 0 O.zero)) = 0 := by
      rw [M.sem_deriv, ← T233.coeffG]
      exact h4
    rw [(M.isZero_iff _).mpr this] at hd0
    cases hd0
  obtain ⟨c0, hc0⟩ : ∃ c0 : Cc, algebraMap Cc (T.F 0) c0 = P.coeff 0 - algebraMap Cc (T.F 0) d * x := by
    refine hconst _ ?_
    rw [map_sub, Derivation.leibniz, hCK, hx', hd]
    simp
  set Q : (T.F 0)[X] := P - C (algebraMap Cc (T.F 0) d * x) with hQ
  have hn1' : 1 ≤ P.natDegree := by rw [hnat]; exact hn1
  have hQmon : Q.Monic := by
    refine hmon.sub_of_left (lt_of_le_of_lt degree_C_le ?_)
    rw [degree_eq_natDegree hmon.ne_zero]
    exact_mod_cast hn1'
  have hQnat : Q.natDegree = P.natDegree := natDegree_sub_C
  have hQl : Q ∈ lifts (algebraMap Cc (T.F 0)) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨c0, by rw [hc0, hQ, coeff_sub, coeff_C_zero]⟩
    · obtain ⟨cj, hcj⟩ := hconst _ (hcoefd j hj)
      exact ⟨cj, by rw [hcj, hQ, coeff_sub, coeff_C, if_neg (by omega), sub_zero]⟩
  obtain ⟨α, hα, hαd, hαm⟩ := lifts_and_natDegree_eq_and_monic hQl hQmon
  have key := Th233.irr_const_add_x x hxtr hgenx α hαm (by rw [hαd, hQnat]; exact hn1') d hd0'
  rw [hα, hQ, sub_add_cancel] at key
  exact key

/-- The gate at any level. -/
theorem thIrr_gen : ∀ (m : ℕ) (h : T.Tr m) (Pp : List (GPoly (LC m))),
    thIrr Fc ks m Pp = true →
    ∃ (κ : T.F m) (q : (T.F m)[X]), κ ≠ 0 ∧ κ′ = 0 ∧
      GPoly.toPoly (T.MPr m h) (thP Fc ks m Pp) = C κ * q ∧ Irreducible q ∧ q.Monic
  | 0, h, Pp, hI => T.thIrr_spec h Pp hI
  | _ + 1, _, _, hI => by simp [thIrr] at hI

/-- An element of `F_m` as a code of level `m + 1`. -/
lemma ev_lift233 (m : ℕ) (h : T.Tr m) (r : LC m) :
    T.ev (m + 1) ([r], [(MOr Fc ks m).one]) = T.ev m r := by
  have h1 : T.ev m (MOr Fc ks m).one = 1 := by
    rw [← T.coe_sem_MPr m h, (T.MPr m h).sem_one]; rfl
  change evPL _ T.ts m [r] / evPL _ T.ts m [(MOr Fc ks m).one] = _
  simp only [evPL, List.foldr_cons, List.foldr_nil, mul_zero, add_zero]
  rw [show evL _ T.ts m (MOr Fc ks m).one = (1 : L) from h1, div_one]

/-- `θ` is algebraic over `F_{m+1}`. -/
lemma th_integral (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (Pp : List (GPoly (LC m)))
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (Nu De : GPoly (LC (m + 1))) (x : GPoly (LC m) × Option (LC m))
    (h : thT Fc ks lv m Pp Nu De = some x) : IsIntegral (T.F (m + 1)) θ := by
  obtain ⟨a, D, hk, hg', G, hV, hrun⟩ := T.th_gs m h1 θ Pp hθ Nu De _ h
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
/-- **The decision in `θ` is complete.** With a single place above `t = 0` (`thIrr`): if the
integral of `Nu(θ)/De(θ)` is elementary, the answer of `thT` is `some (W, some r)` and the integral
of `r ∈ F_m` is elementary. -/
theorem thT_nec (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true)
    (Pp : List (GPoly (LC m))) (hI : thIrr Fc ks m Pp = true) (θ : L)
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (Nu De : GPoly (LC (m + 1))) (h1 : T.Tr (m + 1))
    (W : GPoly (LC m)) (o : Option (LC m)) (h : thT Fc ks lv m Pp Nu De = some (W, o))
    (hf : HasElementaryIntegral (T.evθ m h1 θ Nu / T.evθ m h1 θ De)) :
    ∃ r, o = some r ∧ HasElementaryIntegral (T.ev m r) := by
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
  obtain ⟨a, D, hk, hg', G, hV, hrun⟩ := TE.th_gs m hTE (ψ θ) Pp hθE Nu De _ h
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
  obtain ⟨r, a', hr, hk', b₀, e, γ, he, hγ, hsem⟩ := TE.thT_form hmon hdeg m (by omega) hc hTE
    (ψ θ) Pp hθE Nu De (TE.thIrr_gen m hTEm Pp hI) s' c₁ (fun i _ ↦ hc₁d i) u
    (fun i hi ↦ ⟨(hdata i hi).2.2, hCT _ (hdata i hi).2.1⟩) v (hCT v hv) hL W o h
  refine ⟨r, hr, ?_⟩
  -- the Liouville form of `r`, in `E₁`
  set l : List (E₁ × E₁) := s'.toList.map fun i ↦ (((c₁ i : TE.F m) : E₁), ((e i : TE.F m) : E₁))
    with hl0
  have hl : ∀ p ∈ l, p.1′ = 0 ∧ p.2 ≠ 0 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hi' := Finset.mem_toList.mp hi
    refine ⟨?_, fun h0 ↦ he i hi' (Subtype.ext h0)⟩
    have h2 : (algebraMap (TE.F m) E₁ (c₁ i))′ = algebraMap (TE.F m) E₁ (c₁ i)′ := rfl
    rw [hc₁d i, map_zero] at h2
    exact h2
  have hform := hasElementaryIntegral_of_liouville_form
    (((b₀ + γ * TE.val m a' : TE.F m) : E₁)) l hl
  have hK : (b₀ + γ * TE.val m a')′ + ∑ i ∈ s', c₁ i * logDeriv (e i) =
      b₀′ + (∑ i ∈ s', c₁ i * logDeriv (e i) + γ * (TE.val m a')′) := by
    rw [map_add, Derivation.leibniz, hγ]
    simp only [smul_eq_mul, mul_zero, add_zero]
    ring
  have hsumeq : (((b₀ + γ * TE.val m a' : TE.F m) : E₁))′ +
      (l.map fun p ↦ p.1 * logDeriv p.2).sum = ψ (T.ev m r) := by
    rw [← hTEev, ← TE.coe_sem_MPr m hTEm, hsem, ← hK, hl0, List.map_map, Finset.sum_map_toList]
    have e3 : (((b₀ + γ * TE.val m a')′ + ∑ i ∈ s', c₁ i * logDeriv (e i) : TE.F m) : E₁) =
        (((b₀ + γ * TE.val m a')′ : TE.F m) : E₁) +
          ∑ i ∈ s', ((c₁ i * logDeriv (e i) : TE.F m) : E₁) := by
      rw [IntermediateField.coe_add, AddSubmonoidClass.coe_finsetSum]
    rw [e3]
    congr 1
  rw [hsumeq] at hform
  exact HasElementaryIntegral.of_extension hE₁ hform

/-- **An answer `some (W, none)` proves that the integral is not elementary.** -/
theorem thT_not (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true)
    (Pp : List (GPoly (LC m))) (hI : thIrr Fc ks m Pp = true) (θ : L)
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (Nu De : GPoly (LC (m + 1))) (h1 : T.Tr (m + 1))
    (W : GPoly (LC m)) (h : thT Fc ks lv m Pp Nu De = some (W, none)) :
    ¬ HasElementaryIntegral (T.evθ m h1 θ Nu / T.evθ m h1 θ De) := fun hf ↦ by
  obtain ⟨r, hr, -⟩ := T.thT_nec hmon hdeg m hn hc Pp hI θ hθ hgen Nu De h1 W none h hf
  cases hr

/-- **With `some (W, some r)`, the integral is elementary iff that of `r ∈ F_m` is.** -/
theorem thT_iff (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true)
    (Pp : List (GPoly (LC m))) (hI : thIrr Fc ks m Pp = true) (θ : L)
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (Nu De : GPoly (LC (m + 1))) (h1 : T.Tr (m + 1))
    (W : GPoly (LC m)) (r : LC m) (h : thT Fc ks lv m Pp Nu De = some (W, some r)) :
    HasElementaryIntegral (T.evθ m h1 θ Nu / T.evθ m h1 θ De) ↔
      HasElementaryIntegral (T.ev m r) := by
  constructor
  · intro hf
    obtain ⟨r', hr', hel⟩ := T.thT_nec hmon hdeg m hn hc Pp hI θ hθ hgen Nu De h1 W _ h hf
    cases hr'
    exact hel
  · intro hr
    rw [T.thT_E m h1 θ Pp hθ Nu De W r h]
    exact (hasElementaryIntegral_of_deriv _).add hr

/-- **The decision**: `elMWFR` on `r` decides the integral of `Nu(θ)/De(θ)`. -/
theorem thT_decides (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true)
    (Pp : List (GPoly (LC m))) (hI : thIrr Fc ks m Pp = true) (θ : L)
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (Nu De : GPoly (LC (m + 1))) (h1 : T.Tr (m + 1))
    (W : GPoly (LC m)) (r : LC m) (h : thT Fc ks lv m Pp Nu De = some (W, some r))
    (N : ℕ) (o0 : Option (ADW (m + 1)))
    (hτ : elMWFR Fc ks lv (m + 1) ([r], [(MOr Fc ks m).one]) N = some o0) :
    HasElementaryIntegral (T.evθ m h1 θ Nu / T.evθ m h1 θ De) ↔ o0.isSome = true := by
  rw [T.thT_iff hmon hdeg m hn hc Pp hI θ hθ hgen Nu De h1 W r h, ← T.ev_lift233 m h1.of_succ r]
  exact Front.tauP_iff hmon hdeg hsh m T hn hc θ (T.th_integral m h1 θ Pp hθ Nu De _ h) hgen _ N o0 hτ

/-- **The positive direction needs no gate**: with `some (W, some r)` and `∫ r` elementary, the
integral is elementary. -/
theorem thT_pos (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true)
    (Pp : List (GPoly (LC m))) (θ : L)
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (Nu De : GPoly (LC (m + 1))) (h1 : T.Tr (m + 1))
    (W : GPoly (LC m)) (r : LC m) (h : thT Fc ks lv m Pp Nu De = some (W, some r))
    (N : ℕ) (w : ADW (m + 1))
    (hτ : elMWFR Fc ks lv (m + 1) ([r], [(MOr Fc ks m).one]) N = some (some w)) :
    HasElementaryIntegral (T.evθ m h1 θ Nu / T.evθ m h1 θ De) := by
  rw [T.thT_E m h1 θ Pp hθ Nu De W r h, ← T.ev_lift233 m h1.of_succ r]
  exact (hasElementaryIntegral_of_deriv _).add
    ((Front.tauP_iff hmon hdeg hsh m T hn hc θ (T.th_integral m h1 θ Pp hθ Nu De _ h) hgen _ N _ hτ).mpr
      rfl)

end MTower

end Curves.MT
