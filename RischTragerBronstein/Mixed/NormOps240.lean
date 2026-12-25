import RischTragerBronstein.Mixed.TrigTopDecide231
import RischTragerBronstein.Computable.GReduce

/-!
# The equations at the top of a tower, with reduced coefficients (a240)

`rdeTop` (a231) solves `y′ + κ n u′ y = A / D` over the last generator by division from the
top, with the operations `(MO k).cplx` of the pairs of codes of the level below — fractions that
are never reduced: on `∫ d/dx (cos(x log x + eˣ)/(x² + 1) + …)` the codes grow until the solver
needs minutes (the "performance hole" of a231's report).

`MON m`: the operations of level `m` with every fraction divided by the gcd of its numerator and
denominator after each operation (`GPoly.redFrac`, at every level). `MTower.MPNs`: they have a
model with the same values as `MO m` (`MP m`), in every realization.

`rdeTopB`: either solver, by a flag (`rdeTopB_iff'`); `rtb` runs the two side by side.

`rdeTopN`: `rdeTop` with the operations `(MON k).cplx` inside the division loop, on the same
data. `rdeTopN_isSome`: it succeeds exactly when `rdeTop` does (`GPoly.rdeNC_isSome_congr`: the
loop is sound and complete for every model of its operations, and the two models have the same
values), hence `rdeTopN_iff'`: the statement of `rdeTop_iff'` for the fast solver.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace GPoly

variable {α K : Type*} [Field K] [Differential K] {O O' : COps α}

/-- Two models with the same values give the same polynomials. -/
lemma toPoly_congr (M : CField α K O) (M' : CField α K O') (h : ∀ a, M'.sem a = M.sem a) :
    ∀ p : GPoly α, toPoly M' p = toPoly M p
  | [] => rfl
  | a :: p => by rw [toPoly_cons, toPoly_cons, h, toPoly_congr M M' h p]

variable [Differential K[X]]

/-- **The division loop succeeds for one model of its operations iff it does for another** with
the same values. -/
theorem rdeNC_isSome_congr (M : CField α K O) (M' : CField α K O') (h : ∀ a, M'.sem a = M.sem a)
    (w g A D : GPoly α) (hD : ∀ P : K[X], P′ = implicitDeriv (toPoly M w) P)
    (hder : ∀ P : K[X], (P′).natDegree ≤ P.natDegree)
    (hg : 1 ≤ (toPoly M g).natDegree) (hD0 : toPoly M D ≠ 0) :
    (rdeNC O' w g A D).isSome = (rdeNC O w g A D).isSome := by
  have hT := toPoly_congr M M' h
  have hg0 : toPoly M g ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hg; omega
  have hD' : ∀ P : K[X], P′ = implicitDeriv (toPoly M' w) P := fun P ↦ by rw [hT]; exact hD P
  rw [Bool.eq_iff_iff]
  constructor
  · intro hs
    obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp hs
    have h1 := rdeNC_sound M' w g A D hD' hY
    simp only [hT] at h1
    obtain ⟨Y', hY'⟩ := rdeNC_complete M w g A D hD hder hg hg0 hD0 _ h1
    rw [hY']
    rfl
  · intro hs
    obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp hs
    have h1 := rdeNC_sound M w g A D hD hY
    obtain ⟨Y', hY'⟩ := rdeNC_complete M' w g A D hD' hder (by rw [hT]; exact hg)
      (by rw [hT]; exact hg0) (by rw [hT]; exact hD0) (toPoly M Y) (by
        simp only [hT]
        exact h1)
    rw [hY']
    rfl

end GPoly

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

section Defs

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- **The operations of level `m` with reduced fractions.** -/
def MON : (m : ℕ) → COps (LC m)
  | 0 => MO Fc ks 0
  | m + 1 => ((MON m).monomial (wKC (MO Fc ks m) (ks m))).normalizeBy (GPoly.redFrac (MON m))

/-- **The solver of `y′ + κ n u′ y = A / D`** over the last generator, the division loop with
reduced coefficients. -/
def rdeTopN (k : ℕ) (bn : GPoly (LC k)) (n : ℤ) (A D : GPoly (LC k × LC k)) :
    Option (GPoly (LC k × LC k)) :=
  match ks k with
  | .prim η => GPoly.rdeNC (MON Fc ks k).cplx (embRe (MO Fc ks k) (wKC (MO Fc ks k) (.prim η)))
      (gCode Fc ks k bn n) A D
  | .exp a =>
    let sp := GPoly.splitX (MO Fc ks k).cplx D
    GPoly.rdeNC (MON Fc ks k).cplx (embRe (MO Fc ks k) (wKC (MO Fc ks k) (.exp a)))
      (GPoly.sub (MO Fc ks k).cplx (gCode Fc ks k bn n)
        (RTB231.mEta (MO Fc ks k).cplx ((MO Fc ks k).deriv a, (MO Fc ks k).zero) sp.1)) A sp.2

/-- The solver chosen by a flag: with reduced coefficients (`true`) or `rdeTop` (`false`). The
two succeed on the same equations (`MTower.rdeTopN_isSome`); neither is always the faster. -/
def rdeTopB (fast : Bool) (k : ℕ) (bn : GPoly (LC k)) (n : ℤ) (A D : GPoly (LC k × LC k)) :
    Option (GPoly (LC k × LC k)) :=
  if fast then rdeTopN Fc ks k bn n A D else rdeTop Fc ks k bn n A D

end Defs

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- The models of the reduced operations, with the values of `MP`. -/
noncomputable def MPNs : (m : ℕ) → (h : T.Tr m) →
    {M : CField (LC m) (T.F m) (MON Fc ks m) // ∀ q, M.sem q = (T.MP m h).sem q}
  | 0, h => ⟨T.MP 0 h, fun _ ↦ rfl⟩
  | m + 1, h =>
    let M := (MPNs m h.of_succ).1
    have hM := (MPNs m h.of_succ).2
    have hT : ∀ p, GPoly.toPoly M p = GPoly.toPoly (T.MP m h.of_succ) p :=
      GPoly.toPoly_congr (T.MP m h.of_succ) M hM
    have hw : GPoly.toPoly M (wKC (MO Fc ks m) (ks m)) = T.wPoly m := by
      rw [hT]
      exact T.toPoly_wKC m h.of_succ (T.lt_of_transcendental (h m (by omega)))
    have hinj : ∀ p : GPoly (LC m), T.phi m (GPoly.toPoly M p) = 0 → GPoly.toPoly M p = 0 :=
      fun p hp ↦ T.phi_injective (h m (by omega)) (hp.trans (map_zero _).symm)
    let M1 := M.monomialVia (wKC (MO Fc ks m) (ks m)) (T.phi m) hinj
      (fun P ↦ by rw [hw]; exact T.deriv_phi m P)
    have hred : ∀ a : GFrac (LC m), M1.sem (GPoly.redFrac (MON Fc ks m) a) = M1.sem a := by
      intro a
      change T.phi m (GPoly.toPoly M (GPoly.redFrac (MON Fc ks m) a).1) /
          T.phi m (GPoly.toPoly M (GPoly.redFrac (MON Fc ks m) a).2) =
        T.phi m (GPoly.toPoly M a.1) / T.phi m (GPoly.toPoly M a.2)
      by_cases ha : GPoly.toPoly M a.2 = 0
      · have hz : GPoly.isZero (MON Fc ks m) a.2 = true := (GPoly.isZero_iff M _).mpr ha
        rw [GPoly.redFrac, if_pos hz]
      · obtain ⟨h1, h2⟩ := GPoly.redFrac_spec M a ha
        have hne : ∀ p : GPoly (LC m), GPoly.toPoly M p ≠ 0 → T.phi m (GPoly.toPoly M p) ≠ 0 :=
          fun p hp h0 ↦ hp (hinj p h0)
        rw [div_eq_div_iff (hne _ h2) (hne _ ha), ← map_mul, ← map_mul, h1]
    ⟨M1.normalizeBy (GPoly.redFrac (MON Fc ks m)) hred, fun q ↦ by
      rw [T.sem_MP_succ]
      change T.phi m (GPoly.toPoly M q.1) / T.phi m (GPoly.toPoly M q.2) = _
      rw [hT, hT]⟩

/-- **The model of the pairs with reduced operations.** -/
noncomputable def MCN (m : ℕ) (h : T.Tr m) (κ : Cc) (hκ : κ ^ 2 = -1) :
    CField (LC m × LC m) (T.F m) (MON Fc ks m).cplx :=
  (T.MPNs m h).1.cplx (algebraMap Cc (T.F m) κ) (by rw [← map_pow, hκ, map_neg, map_one])
    (T.deriv_algebraMap_Cc κ) (fun a b h0 ↦ by
      rw [(T.MPNs m h).2, (T.MPNs m h).2] at h0 ⊢
      exact T.pair_inj m h κ hκ a b h0)

lemma sem_MCN (m : ℕ) (h : T.Tr m) (κ : Cc) (hκ : κ ^ 2 = -1) (p : LC m × LC m) :
    (T.MCN m h κ hκ).sem p = (T.MC m h κ hκ).sem p := by
  change (T.MPNs m h).1.sem p.1 + algebraMap Cc (T.F m) κ * (T.MPNs m h).1.sem p.2 = _
  rw [(T.MPNs m h).2, (T.MPNs m h).2]
  rfl

set_option maxHeartbeats 1600000 in
/-- **The solver with reduced coefficients succeeds exactly when `rdeTop` does**, in every
realization. -/
theorem rdeTopN_isSome (k : ℕ) (hM : T.MixHyp (k + 1)) (κ : Cc) (hκ : κ ^ 2 = -1)
    (bn : GPoly (LC k)) (hdb : degOK Fc ks k bn = true) (n : ℤ) (hn : n ≠ 0)
    (A D : GPoly (LC k × LC k))
    (hD0 : GPoly.toPoly (T.MC k hM.tr.of_succ κ hκ) D ≠ 0) :
    (rdeTopN Fc ks k bn n A D).isSome = (rdeTop Fc ks k bn n A D).isSome := by
  classical
  have hk : T.Tr k := hM.tr.of_succ
  have htr : Transcendental (T.F k) (T.ts k) := hM.tr k (by omega)
  have hkn : k < T.n := T.lt_of_transcendental htr
  set O := MO Fc ks k with hO
  set M := T.MP k hk with hMdef
  set M₂ := T.MC k hk κ hκ with hM₂
  have hg := T.natDegree_gCode k hk κ hκ bn hdb n hn
  set g := gCode Fc ks k bn n with hgdef
  rcases hka : ks k with η | a
  · -- a primitive level
    simp only [rdeTop, rdeTopN, hka, RTB231.rdeP]
    set ηv := M.sem η with hηv
    have hWp : GPoly.toPoly M₂ (embRe O (wKC O (.prim η))) = C ηv := by
      rw [hM₂, T.toPoly_embRe]
      simp [wKC, hηv, hMdef]
    letI dP : Differential (T.F k)[X] := polynomialOfDeriv (C ηv)
    have hDW : ∀ P : (T.F k)[X],
        P′ = implicitDeriv (GPoly.toPoly M₂ (embRe O (wKC O (.prim η)))) P :=
      fun P ↦ by rw [hWp]; rfl
    have hder : ∀ P : (T.F k)[X], (P′).natDegree ≤ P.natDegree := fun P ↦
      Tower.natDegree_implicitDeriv_C_le ηv P
    exact GPoly.rdeNC_isSome_congr M₂ (T.MCN k hk κ hκ) (T.sem_MCN k hk κ hκ) _ g A D hDW hder
      hg hD0
  · -- an exponential level
    simp only [rdeTop, rdeTopN, hka, RTB231.rdeE]
    set ηv : T.F k := (M.sem a)′ with hηv
    have hsemη : M₂.sem (O.deriv a, O.zero) = ηv := by
      rw [hM₂, T.sem_MC, ← hMdef, M.sem_zero, mul_zero, add_zero, M.sem_deriv]
    have hWp : GPoly.toPoly M₂ (embRe O (wKC O (.exp a))) = C ηv * X := by
      rw [hM₂, T.toPoly_embRe]
      simp only [wKC, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero]
      rw [← hMdef, M.sem_zero, M.sem_deriv, C_0, zero_add, mul_comm]
    letI dP : Differential (T.F k)[X] := polynomialOfDeriv (C ηv * X)
    have hDW : ∀ P : (T.F k)[X],
        P′ = implicitDeriv (GPoly.toPoly M₂ (embRe O (wKC O (.exp a)))) P :=
      fun P ↦ by rw [hWp]; rfl
    have hder : ∀ P : (T.F k)[X], (P′).natDegree ≤ P.natDegree := fun P ↦
      Tower.natDegree_implicitDeriv_C_mul_X_le ηv P
    have hsp := GPoly.toPoly_splitX M₂ D
    generalize GPoly.splitX O.cplx D = sp at hsp
    have hD₁0 : GPoly.toPoly M₂ sp.2 ≠ 0 := fun h0' ↦ hD0 (by rw [hsp, h0', mul_zero])
    have hg' : 1 ≤ (GPoly.toPoly M₂ (GPoly.sub O.cplx g
        (RTB231.mEta O.cplx (O.deriv a, O.zero) sp.1))).natDegree := by
      rw [GPoly.toPoly_sub, RTB231.toPoly_mEta, natDegree_sub_C]
      exact hg
    exact GPoly.rdeNC_isSome_congr M₂ (T.MCN k hk κ hκ) (T.sem_MCN k hk κ hκ) _ _ A sp.2 hDW hder
      hg' hD₁0

/-- **The top-level equations are decided by the solver with reduced coefficients**, on
values. -/
theorem rdeTopN_iff' (k : ℕ) (hM : T.MixHyp (k + 1))
    (hck : ∀ a, ks k = .exp a →
      ∀ u ∈ mrel Fc ks k ((MO Fc ks k).deriv a :: gensDC Fc ks k), u.getD 0 0 = 0)
    (κ : Cc) (hκ : κ ^ 2 = -1) (bn : GPoly (LC k)) (hdb : degOK Fc ks k bn = true)
    (n : ℤ) (hn : n ≠ 0) (A D : GPoly (LC k × LC k))
    (hD : GPoly.isZero (MO Fc ks k).cplx D = false) :
    (∃ y : L, y ∈ T.F (k + 1) ∧
      y′ + algebraMap Cc L κ * (n : L) * (T.ev (k + 1) (bCode Fc ks k bn))′ * y =
        T.evPC κ k A / T.evPC κ k D) ↔
      (rdeTopN Fc ks k bn n A D).isSome = true := by
  have hD0 : GPoly.toPoly (T.MC k hM.tr.of_succ κ hκ) D ≠ 0 := fun h0 ↦ by
    rw [(GPoly.isZero_iff _ D).mpr h0] at hD
    exact Bool.noConfusion hD
  rw [T.rdeTopN_isSome k hM κ hκ bn hdb n hn A D hD0]
  exact T.rdeTop_iff' k hM hck κ hκ bn hdb n hn A D hD

/-- **The top-level equations are decided by either solver.** -/
theorem rdeTopB_iff' (fast : Bool) (k : ℕ) (hM : T.MixHyp (k + 1))
    (hck : ∀ a, ks k = .exp a →
      ∀ u ∈ mrel Fc ks k ((MO Fc ks k).deriv a :: gensDC Fc ks k), u.getD 0 0 = 0)
    (κ : Cc) (hκ : κ ^ 2 = -1) (bn : GPoly (LC k)) (hdb : degOK Fc ks k bn = true)
    (n : ℤ) (hn : n ≠ 0) (A D : GPoly (LC k × LC k))
    (hD : GPoly.isZero (MO Fc ks k).cplx D = false) :
    (∃ y : L, y ∈ T.F (k + 1) ∧
      y′ + algebraMap Cc L κ * (n : L) * (T.ev (k + 1) (bCode Fc ks k bn))′ * y =
        T.evPC κ k A / T.evPC κ k D) ↔
      (rdeTopB Fc ks fast k bn n A D).isSome = true := by
  cases fast
  · exact T.rdeTop_iff' k hM hck κ hκ bn hdb n hn A D hD
  · exact T.rdeTopN_iff' k hM hck κ hκ bn hdb n hn A D hD

end MTower

end Curves.MT
