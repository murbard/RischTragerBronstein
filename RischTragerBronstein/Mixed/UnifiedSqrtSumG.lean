import RischTragerBronstein.Mixed.KEEvenWK
import RischTragerBronstein.Mixed.UnifiedSqrtBranch
import RischTragerBronstein.Mixed.UnifiedSqrtPell
import RischTragerBronstein.Mixed.FrontSqrtSumP

/-!
# A rational part beside `e₁ √a` over an exponential, for every exponential-level solver

The pole-free square-root deciders over an exponential (`uDecideKP`: odd degree, `A(0) ≠ 0`, the
Manin certificate at `t = 0`; `uDecideKEK`, `uDecideKEW`, `uDecideKEWK`: even degree;
`uDecideKB`: a branch point above `t = 0`) ask that the integrand is `e₁ √a`: the part `e₀` of
`e = e₀ + e₁ √a` (`SE.split`) must be the expression `0`. Here the part `e₀` is any element of
the tower.

* `SqrtRadOK Fc E a`: what the front ends `frontSqrtPEWith`, `frontSqrtPEvenWith`,
  `frontSqrtPAnyWith` certify about the radicand when they answer (their `_data` lemmas): the
  tower of `E` is certified, `a` compiles to a squarefree polynomial of positive degree in the
  last node. `sqrtRadOK_irr`: then `√a` is not in the tower.
* `sumWith r₁ E e₀ e₁ N` and **`sumWith_sound`**: from an answer `r₁` on `e₁ √a` (any front end
  whose answer is correct in the tower of `E` and gives `SqrtRadOK`), the decision of
  `e₀ + e₁ √a`: *not elementary* at once when `r₁ = some false` (the components of an
  elementary integrand are elementary, `kl_componentsW`: `e₀` is not looked at, it only has to
  compile); when `r₁ = some true`, the answer of `elM` on `e₀` at the bound `N`.
* The solver contracts of the pole-free deciders, on every certified tower:
  `kePellSolve_sound` (`SqrtPoleExpSound`), `keEvenSolveK_sound`, `keEvenSolveW_sound`,
  `keEvenSolveWK_sound`, `keBrSolve_sound` (`SqrtPoleExpSoundE`), `SqrtPoleExpSoundE.orElse`,
  and their chain `keAllSolve`, `keAllSolve_sound`.
* `Uni.runSqrtSumG solve aU pre cs N e`, **`Uni.runSqrtSumG_spec`**: for every
  exponential-level solver with the contract `SqrtPoleExpSoundE` (poles `cs` allowed),
  `e = e₀ + e₁ √aU` with any `e₀`. `Uni.uDecideKSW pre N` (the chain `keAllSolve`, no pole, the
  prefix chosen by any function `pre`), **`Uni.uDecideKSW_spec`**, `Uni.uDecideKSW_ok` (the
  shape of `uDecideS_spec`); `Uni.uDecideKS N` (no prefix), `Uni.uDecideKSP N` (the prefix
  `Uni.preOf`), `uDecideKS_ok`, `uDecideKSP_ok`.

The radicand must have positive degree in the *last* node of the tower of `pre`, `a`, `e₁`, the
poles and `e₀` (in that order). The prefix `pre` is any expression (`Uni.preOf`, untrusted: the
exponentials and logarithms of `e` that are not nodes of the radicand), so that a node of `e₀`
that does not depend on the exponential of the radicand comes below it; a node of `e₀` that
depends on it (`log(eˣ + 1)`) comes after it and the front end then gives no answer. With a
prefix the exponential of the radicand is above level `0`, and there the search of the Manin
certificate of `keDecidePell` is not bounded in time (measured: no answer in 100 s on
`log x + 1/√(e⁵ˣ − e³ˣ + x²)`): `uDecideKS` (no prefix) refuses such an input at once,
`uDecideKSP` is for a caller with a time limit.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

universe u

section Gen

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- **What an answering square-root front end certifies about the radicand** `a` in the tower of
`E`: the tower is certified and `a` is a squarefree polynomial of positive degree in the last
node, up to a non-zero element one level down. -/
def SqrtRadOK (E a : EE) : Prop :=
  ∃ (m : ℕ) (qa : LC (m + 1)), E.nodesOf.length = m + 1 ∧
    certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true ∧
    comp Fc E.nodesOf (ksOf Fc E) (m + 1) a = some qa ∧
    degG (MO Fc (ksOf Fc E) m) qa.2 = 0 ∧ GPoly.isZero (MO Fc (ksOf Fc E) m) qa.2 = false ∧
    GPoly.squarefreeCheck (MO Fc (ksOf Fc E) m)
      (qa.1.map ((MO Fc (ksOf Fc E) m).mul ((MO Fc (ksOf Fc E) m).inv
        (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero)))) = true ∧
    0 < degG (MO Fc (ksOf Fc E) m)
      (qa.1.map ((MO Fc (ksOf Fc E) m).mul ((MO Fc (ksOf Fc E) m).inv
        (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero))))

/-- **The decision of `e₀ + e₁ √a` from an answer `r₁` on `e₁ √a`** in the tower of `E`: not
elementary when `r₁ = some false`; the answer of `elM` on `e₀` when `r₁ = some true`. -/
def sumWith (r1 : Option Bool) (E e0 e1 : EE) (N : ℕ) : Option Bool :=
  match r1 with
  | none => none
  | some b1 =>
    match E.nodesOf.length with
    | 0 => none
    | m + 1 =>
      if curveShape Fc = false then none else
      match comp Fc E.nodesOf (ksOf Fc E) (m + 1) e0,
        comp Fc E.nodesOf (ksOf Fc E) (m + 1) e1 with
      | some f0, some _ =>
        if b1 = false then some false
        else elM Fc (ksOf Fc E) (lvOf Fc E) (m + 1) f0 N
      | _, _ => none

/-- The exponential-level solver `kePellSolve` with the test that the degree is odd (its
contract `SqrtPoleExpSound` has the parity as a hypothesis). -/
def kePellSolveO : SqrtPoleExpSolver := fun K lv m g A B kt l cq ↦
  if degG (MO Fc K m) A % 2 = 1 then kePellSolve Fc K lv m g A B kt l cq else none

/-- **The pole-free exponential-level solvers in a chain**: odd degree with `A(0) ≠ 0` (the
Manin certificate at `0`), even degree (`keDecideEvenG`, `keDecideEvW`, `keDecideEvWK`), a
branch point above `t = 0` (`keDecideBr`). -/
def keAllSolve : SqrtPoleExpSolver := fun K lv m g A B kt l cq ↦
  ((((kePellSolveO Fc K lv m g A B kt l cq).orElse fun _ ↦
    keEvenSolveK Fc K lv m g A B kt l cq).orElse fun _ ↦
    keEvenSolveW Fc K lv m g A B kt l cq).orElse fun _ ↦
    keEvenSolveWK Fc K lv m g A B kt l cq).orElse fun _ ↦
    keBrSolve Fc K lv m g A B kt l cq

variable {Fc} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **`√a` is not in the tower** for accepted radicand data. -/
lemma sqrtRadOK_irr (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (E a : EE) (hdata : SqrtRadOK Fc E a)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length)
    (θ : L) (hθ : θ ^ 2 = evE Fc T E.nodesOf a) :
    ∀ u v : L, u ∈ T.F T.n → v ∈ T.F T.n → u = v * θ → v = 0 := by
  classical
  obtain ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos⟩ := hdata
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hva := comp_spec Fc T E.nodesOf (m + 1) hTr a qa hqa
  have hθA : θ ^ 2 = T.evP m (qa.1.map ((MO Fc (ksOf Fc E) m).mul
      ((MO Fc (ksOf Fc E) m).inv (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero)))) := by
    rw [hθ, ← hva, ev_constDen T m hTm qa hd hz]
  have hnot := theta_notMem T m hTr _ hsqc hdegpos θ hθA
  intro u v hu hv huv
  by_contra hv0
  apply hnot
  have : θ = u / v := by rw [huv]; field_simp
  rw [this, ← hlen, ← hn]
  exact div_mem hu hv

set_option maxHeartbeats 1600000 in
-- `kl_componentsW` and `elM_sound` on the compiled tower
/-- **Every answer of `sumWith` is correct**: for every realization `T` of the tower of `E` and
every square root `θ` of `a` generating `L` over it, if the answer `r₁` is correct for
`∫ e₁ θ` and the radicand data are accepted, `∫ (e₀ + e₁ θ)` is elementary iff the answer is
`true`. -/
theorem sumWith_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (r1 : Option Bool) (E a e0 e1 : EE) (N : ℕ) (b : Bool)
    (hb : sumWith Fc r1 E e0 e1 N = some b) (hdata : SqrtRadOK Fc E a)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length)
    (θ : L) (hθ : θ ^ 2 = evE Fc T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ})
    (h1 : ∀ b1, r1 = some b1 →
      (HasElementaryIntegral (evE Fc T E.nodesOf e1 * θ) ↔ b1 = true)) :
    HasElementaryIntegral (evE Fc T E.nodesOf e0 + evE Fc T E.nodesOf e1 * θ) ↔ b = true := by
  classical
  obtain ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos⟩ := hdata
  unfold sumWith at hb
  rcases r1 with _ | b1
  · cases hb
  have hs1 := h1 b1 rfl
  dsimp only at hb
  rw [hlen] at hb hn hgen
  dsimp only at hb
  by_cases hsh : curveShape Fc = false
  · rw [if_pos hsh] at hb; cases hb
  rw [if_neg hsh] at hb
  have hsh' : curveShape Fc = true := by simpa using hsh
  rcases hf0 : comp Fc E.nodesOf (ksOf Fc E) (m + 1) e0 with _ | f0
  · rw [hf0] at hb; cases hb
  rcases hq1 : comp Fc E.nodesOf (ksOf Fc E) (m + 1) e1 with _ | q1
  · rw [hf0, hq1] at hb; cases hb
  rw [hf0, hq1] at hb
  dsimp only at hb
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hva := comp_spec Fc T E.nodesOf (m + 1) hTr a qa hqa
  have hv0 := comp_spec Fc T E.nodesOf (m + 1) hTr e0 f0 hf0
  have hv1 := comp_spec Fc T E.nodesOf (m + 1) hTr e1 q1 hq1
  have hθA : θ ^ 2 = T.evP m (qa.1.map ((MO Fc (ksOf Fc E) m).mul
      ((MO Fc (ksOf Fc E) m).inv (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero)))) := by
    rw [hθ, ← hva, ev_constDen T m hTm qa hd hz]
  -- the components of an elementary integrand are elementary
  have hfwd : HasElementaryIntegral (evE Fc T E.nodesOf e0 + evE Fc T E.nodesOf e1 * θ) →
      HasElementaryIntegral (T.ev (m + 1) f0) ∧
        HasElementaryIntegral (evE Fc T E.nodesOf e1 * θ) := by
    intro hf
    rw [← hv0, ← hv1] at hf
    set cs : ℕ → LC (m + 1) := fun j ↦ if j = 0 then f0 else q1 with hcs
    have hf' : HasElementaryIntegral (∑ j ∈ Finset.range 2, T.ev (m + 1) (cs j) * θ ^ j) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcs, zero_add, pow_zero, mul_one,
        pow_one, one_ne_zero, if_false]
      exact hf
    have hcomp := T.kl_componentsW hmon hdeg m hn hc _ 2 two_pos hsqc hdegpos θ hθA hgen cs hf'
    have hc0 := hcomp 0 two_pos
    have hc1 := hcomp 1 one_lt_two
    simp only [hcs, if_pos rfl, pow_zero, mul_one, one_ne_zero, if_false, pow_one] at hc0 hc1
    rw [hv1] at hc1
    exact ⟨hc0, hc1⟩
  by_cases hb1 : b1 = false
  · rw [if_pos hb1] at hb
    obtain rfl := Option.some.inj hb
    constructor
    · intro hf
      have := hs1.mp (hfwd hf).2
      rw [hb1] at this
      exact this
    · intro h; cases h
  rw [if_neg hb1] at hb
  have hb1t : b1 = true := by simpa using hb1
  -- `L` is algebraic and elementary over `Fₘ₊₁`
  have hθmem : θ ^ 2 ∈ T.F (m + 1) := by
    rw [hθA, ← T.sem_poly_code m hTr]
    exact SetLike.coe_mem _
  have hθi : IsIntegral (T.F (m + 1)) θ := by
    refine ⟨X ^ 2 - C ⟨θ ^ 2, hθmem⟩, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp [eval₂_sub, eval₂_X_pow, eval₂_C]
  have halg : Algebra.IsAlgebraic (T.F (m + 1)) L := ⟨fun z ↦ by
    have := IntermediateField.isAlgebraic_adjoin_simple hθi
    exact (IntermediateField.isAlgebraic_iff (x := (⟨z, hgen z⟩ :
      IntermediateField.adjoin (T.F (m + 1)) {θ}))).mp (Algebra.IsAlgebraic.isAlgebraic _)⟩
  have hE := T.isElementary_alg hmon hdeg (m + 1) hn hc θ hθi hgen (m + 1) le_rfl
  -- the part `e₀` in the subtower
  obtain ⟨T', hT'n, hT'ev, hT'gen, -⟩ := T.exists_sub (m + 1) (by omega)
  have hs0 := elM_sound hmon hdeg hsh' T' (m + 1) hT'n hc hT'gen f0 N b hb
  have hT'v : algebraMap (T.F (m + 1)) L (T'.ev (m + 1) f0) = T.ev (m + 1) f0 :=
    hT'ev (m + 1) le_rfl f0
  have h0 : HasElementaryIntegral (T.ev (m + 1) f0) ↔ b = true := by
    rw [← hT'v, hasElementaryIntegral_isAlgebraic_iff halg]
    exact hs0.1
  constructor
  · intro hf
    exact h0.mp (hfwd hf).1
  · intro hbt
    have hIn : HasElementaryIntegralIn (T.ev (m + 1) f0) := by
      rw [← hT'v]
      exact HasElementaryIntegralIn.of_base hE (hs0.2 hbt)
    rw [← hv0, add_comm]
    exact (hs1.mpr hb1t).add_in hIn

/-! ### The contracts of the pole-free solvers -/

variable {lv : (m : ℕ) → LC m}

/-- **`kePellSolve` has the contract `SqrtPoleExpSound`** on every certified tower. -/
lemma kePellSolve_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (T : MTower Fc ks Cc L) : SqrtPoleExpSound (kePellSolve Fc) lv T := by
  intro m hn hc g hk A hsq hp hcop θ hθ hgen B kt l cq b hb
  cases cq with
  | cons c cs => cases hb
  | nil =>
    have hTr : T.Tr (m + 1) := (T.mspecs hmon hdeg _ (m + 1) (by omega) hc).hyp.tr
    have key := T.keDecidePell_correct hmon hdeg m hn hc hk A hsq hp hcop θ hθ hgen B kt l b hb
    rw [show T.ev (m + 1) ((B, kxDen Fc _ m A kt l []) : LC (m + 1)) =
      T.evP m B / T.evP m (kxDen Fc _ m A kt l []) from rfl,
      evP_kxDen_nil T m hTr.of_succ]
    exact key

/-- **`kePellSolveO` has the contract without parity.** -/
lemma kePellSolveO_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (T : MTower Fc ks Cc L) : SqrtPoleExpSoundE (kePellSolveO Fc) lv T := by
  intro m hn hc g hk A hsq hp θ hθ hgen B kt l cq b hb
  unfold kePellSolveO at hb
  split_ifs at hb with hodd
  have hcop : Nat.Coprime 2 (degG (MO Fc ks m) A) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  exact kePellSolve_sound hmon hdeg T m hn hc hk A hsq hp hcop θ hθ hgen B kt l cq b hb

lemma keEvenSolveK_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (T : MTower Fc ks Cc L) : SqrtPoleExpSoundE (keEvenSolveK Fc) lv T := by
  intro m hn hc g hk A hsq hp θ hθ hgen B kt l cq b hb
  cases cq with
  | cons c cs => cases hb
  | nil =>
    have hTr : T.Tr (m + 1) := (T.mspecs hmon hdeg _ (m + 1) (by omega) hc).hyp.tr
    have key := T.keDecideEvenG_correct hmon hdeg m hn hc hk A hsq hp θ hθ hgen B kt l b hb
    rw [show T.ev (m + 1) ((B, kxDen Fc _ m A kt l []) : LC (m + 1)) =
      T.evP m B / T.evP m (kxDen Fc _ m A kt l []) from rfl,
      evP_kxDen_nil T m hTr.of_succ]
    exact key

lemma keEvenSolveW_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (T : MTower Fc ks Cc L) : SqrtPoleExpSoundE (keEvenSolveW Fc) lv T := by
  intro m hn hc g hk A hsq hp θ hθ hgen B kt l cq b hb
  cases cq with
  | cons c cs => cases hb
  | nil =>
    have hTr : T.Tr (m + 1) := (T.mspecs hmon hdeg _ (m + 1) (by omega) hc).hyp.tr
    have key := T.keDecideEvW_correct hmon hdeg m hn hc hk A hsq hp θ hθ hgen B kt l b hb
    rw [show T.ev (m + 1) ((B, kxDen Fc _ m A kt l []) : LC (m + 1)) =
      T.evP m B / T.evP m (kxDen Fc _ m A kt l []) from rfl,
      evP_kxDen_nil T m hTr.of_succ]
    exact key

lemma keEvenSolveWK_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (T : MTower Fc ks Cc L) : SqrtPoleExpSoundE (keEvenSolveWK Fc) lv T := by
  intro m hn hc g hk A hsq hp θ hθ hgen B kt l cq b hb
  cases cq with
  | cons c cs => cases hb
  | nil =>
    have hTr : T.Tr (m + 1) := (T.mspecs hmon hdeg _ (m + 1) (by omega) hc).hyp.tr
    have key := T.keDecideEvWK_correct hmon hdeg m hn hc hk A hsq hp θ hθ hgen B kt l b hb
    rw [show T.ev (m + 1) ((B, kxDen Fc _ m A kt l []) : LC (m + 1)) =
      T.evP m B / T.evP m (kxDen Fc _ m A kt l []) from rfl,
      evP_kxDen_nil T m hTr.of_succ]
    exact key

lemma keBrSolve_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (T : MTower Fc ks Cc L) : SqrtPoleExpSoundE (keBrSolve Fc) lv T := by
  intro m hn hc g hk A hsq hp θ hθ hgen B kt l cq b hb
  cases cq with
  | cons c cs => cases hb
  | nil =>
    have hTr : T.Tr (m + 1) := (T.mspecs hmon hdeg _ (m + 1) (by omega) hc).hyp.tr
    have key := T.keDecideBr_correct hmon hdeg m hn hc hk A hsq hp θ hθ hgen B kt l b hb
    rw [show T.ev (m + 1) ((B, kxDen Fc _ m A kt l []) : LC (m + 1)) =
      T.evP m B / T.evP m (kxDen Fc _ m A kt l []) from rfl,
      evP_kxDen_nil T m hTr.of_succ]
    exact key

/-- **Two solvers with the contract, one after the other.** -/
lemma SqrtPoleExpSoundE.orElse {s1 s2 : SqrtPoleExpSolver} {T : MTower Fc ks Cc L}
    (h1 : SqrtPoleExpSoundE s1 lv T) (h2 : SqrtPoleExpSoundE s2 lv T) :
    SqrtPoleExpSoundE (fun K lv m g A B kt l cq ↦
      (s1 K lv m g A B kt l cq).orElse fun _ ↦ s2 K lv m g A B kt l cq) lv T := by
  intro m hn hc g hk A hsq hp θ hθ hgen B kt l cq b hb
  rcases h : s1 ks lv m g A B kt l cq with _ | b'
  · have hb2 : s2 ks lv m g A B kt l cq = some b := by
      have hb' := hb
      simp only [h] at hb'
      exact hb'
    exact h2 m hn hc hk A hsq hp θ hθ hgen B kt l cq b hb2
  · have hbb : b' = b := by
      have hb' := hb
      simp only [h] at hb'
      exact Option.some.inj hb'
    subst hbb
    exact h1 m hn hc hk A hsq hp θ hθ hgen B kt l cq b' h

/-- **The chain `keAllSolve` has the contract** on every certified tower. -/
lemma keAllSolve_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (T : MTower Fc ks Cc L) : SqrtPoleExpSoundE (keAllSolve Fc) lv T :=
  ((((kePellSolveO_sound hmon hdeg T).orElse (keEvenSolveK_sound hmon hdeg T)).orElse
    (keEvenSolveW_sound hmon hdeg T)).orElse (keEvenSolveWK_sound hmon hdeg T)).orElse
    (keBrSolve_sound hmon hdeg T)

end Gen

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- The tower expression of `runSqrtSumG`: the nodes of the prefix `pre` first, then those of
the radicand, of `e₁`, of the poles and of `e₀`. -/
def sgE (pre ae : EE) (s : SE) (cs : List EE) : EE := EE.add pre (sapE ae s cs)

/-- **A square root over an exponential with any part `e₀`**, for an exponential-level solver
`solve`, poles `cs` and a prefix `pre` (any expression: it only fixes the order of the nodes):
`e` has the one node `√aU` over exponentials and logarithms, `e = e₀ + e₁ √a` (`SE.split`); the
front end `frontSqrtPAnyWith` with `solve` on `e₁ √a` in the tower of `sgE pre a s cs`, then
`sumWith`. -/
def runSqrtSumG (solve : SqrtPoleExpSolver) (aU : UE) (pre : EE) (cs : List EE) (N : ℕ)
    (e : UE) : Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).bind fun s ↦
    if towerOK 2 aU e ae s (sgE pre ae s cs) = true then
      sumWith (lineC [0, -1])
        (frontSqrtPAnyWith (lineC [0, -1]) solve (sgE pre ae s cs) ae (s.split ae).2 cs)
        (sgE pre ae s cs) (s.split ae).1 (s.split ae).2 N
    else none

/-- The prefix of `uDecideKS` (untrusted): the sum of the exponentials and logarithms of `e`
that are not nodes of the radicand, so that they come below the exponential of the radicand. -/
def preOf (aU e : UE) : EE :=
  ((e.nodes.eraseDups.filter fun u ↦ u.isExpLog && !decide (u ∈ aU.nodes)).filterMap
    toEEt).foldr EE.add (EE.cst 0)

universe u

section Spec

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runSqrtSumG` is correct**, for every exponential-level solver with the
contract `SqrtPoleExpSoundE` on the towers over the constants of `E`. -/
theorem runSqrtSumG_spec (solve : SqrtPoleExpSolver)
    (hsolve : ∀ (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m)
      (T : MTower (lineC [0, -1]) ks (constants E) E), SqrtPoleExpSoundE solve lv T)
    (aU : UE) (pre : EE) (cs : List EE) (N : ℕ) (e : UE) (ans : Bool)
    (h : runSqrtSumG solve aU pre cs N e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtSumG at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 aU e ae s _ hae hs hok hC x ρ hx hR hG
  rcases hr1 : frontSqrtPAnyWith (lineC [0, -1]) solve (sgE pre ae s cs) ae (s.split ae).2 cs
    with _ | b1
  · rw [hr1] at h
    simp [sumWith] at h
  have hdata : SqrtRadOK (lineC [0, -1]) (sgE pre ae s cs) ae :=
    frontSqrtPAnyWith_data solve (sgE pre ae s cs) ae (s.split ae).2 cs b1 hr1
  have hirr := sqrtRadOK_irr (lineC_monic [0, -1]) (lineC_deg [0, -1]) (sgE pre ae s cs) ae hdata T
    hTn (ρ (.root 2 aU)) hθ
  have key := sumWith_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) _ (sgE pre ae s cs) ae
    (s.split ae).1 (s.split ae).2 N ans h hdata T hTn (ρ (.root 2 aU)) hθ hgen
    (fun b1' hb1' ↦ frontSqrtPAnyWith_sound solve (lineC_monic [0, -1]) (lineC_deg [0, -1])
      (sgE pre ae s cs) ae (s.split ae).2 cs b1' hb1' T hTn (ρ (.root 2 aU)) hθ hgen
      (hsolve _ _ T))
  rw [← hval, SE.split_spec T _ ae (ρ (.root 2 aU)) hθ (T.F T.n : Set E) (evE_mem T _) hirr s]
  exact key.symm

/-- **A square root over one exponential without poles, with any part `e₀`**, the prefix chosen
by `pre` (any function): the one node of `e` that is not an exponential or a logarithm is
`√aU`; the chain `keAllSolve` on `e₁ √aU`, `elM` at the bound `N` on `e₀`. -/
def uDecideKSW (pre : UE → UE → EE) (N : ℕ) (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] => runSqrtSumG (keAllSolve (lineC [0, -1])) aU (pre aU e) [] N e
  | _ => none

/-- **`uDecideKSW` is correct** for every choice of the prefix (the shape of `uDecideS_spec`). -/
theorem uDecideKSW_spec (pre : UE → UE → EE) (N : ℕ) (e : UE) (ans : Bool)
    (h : uDecideKSW pre N e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideKSW at h
  split at h
  · exact runSqrtSumG_spec _ (fun ks lv T ↦ keAllSolve_sound (lineC_monic [0, -1])
      (lineC_deg [0, -1]) T) _ _ [] N e ans h hC x ρ hx hR hG
  · cases h

end Spec

theorem uDecideKSW_ok (pre : UE → UE → EE) (N : ℕ) : UOK (uDecideKSW pre N) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKSW_spec pre N e ans h hC hc x ρ hx hR hG

/-- **No prefix**: the tower of the radicand, of `e₁`, then of `e₀`. It answers only when `e₀`
has no node above the exponential of the radicand, at once otherwise. -/
def uDecideKS (N : ℕ) : UE → Option Bool := uDecideKSW (fun _ _ ↦ EE.cst 0) N

theorem uDecideKS_ok (N : ℕ) : UOK (uDecideKS N) := uDecideKSW_ok _ N

/-- **The prefix `preOf`**: the other exponentials and logarithms of `e` below the exponential
of the radicand. The solvers then run above level `0`, where the search of the Manin
certificate (`kePellChk`, odd degree with `A(0) ≠ 0`) has no bound on its time: to be called
under a time limit. -/
def uDecideKSP (N : ℕ) : UE → Option Bool := uDecideKSW preOf N

theorem uDecideKSP_ok (N : ℕ) : UOK (uDecideKSP N) := uDecideKSW_ok _ N

end Uni
