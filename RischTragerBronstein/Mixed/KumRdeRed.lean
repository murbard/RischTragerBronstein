import RischTragerBronstein.Mixed.KumTowerDeg

/-!
# The Risch equation of a root over an exponential on top of a tower, in reasonable time (a187)

`krDecideC` answers, when `A(0)` is not a constant times an `n`-th power one level down (`krZ`
finds nothing), by the Risch equation `y′ + (j/n)(A′/A) y = B/(tᵏ Aˡ)` over the tower
(`rdeOKFr`, the solver `prdeC`). a182 measured 40 s and more on `1/∛(eˣ + log x)` and concluded
that the solver was the obstacle. Profiled (a187, `notes`): the degree bounds and the number of
equations are small; the time is spent on **unreduced codes**. The coefficient loop of
`prdeExpC` hands the right-hand sides of the equations one level down as fractions without any
cancellation (`residE`, `O.mul (rk b) (O.inv lcA)`), and takes the solutions back as they come:
for `∫ e^{2x} (eˣ + log x)^{-2/3}` the second equation, `y₀′ + y₀/3 = −(3/4) log x − 1/(4x)`,
arrives one level down with a numerator of degree 77 and a denominator of degree 38 in `log x`
(57 s); reduced, degree 1 (a few ms).

* `prdeRedC`: `prdeC` one level down on reduced right-hand sides (`redL`), with reduced
  solutions; **`RdeSpecK.red`**: a solver between reductions satisfies the same specification;
* `prdeTopN`: `prdeExpC` at the top level over `prdeRedC`; **`MTower.prdeTopN_spec`**;
* `rdeOKN`, **`MTower.rdeOKN_iff`**, **`MTower.rdeOKFr_eq_rdeOKN`**: the same decision as
  `rdeOKFr` (both are the solvability of the equation);
* `krPlain` (the branch of `krDecideC` without an `n`-th root of `A(0)`, the equation decided by
  `rdeOKN`), **`MTower.krPlain_correct`**: its answers, **positive or negative**, are the
  decision of `∫ B θʲ/(tᵏ Aˡ)`, `θⁿ = A`, for `B` of any degree (`krDecideC_correct`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Tower.NestM

open Tower.NestP

section Generic

variable {α : Type} {K Cs : Type*} [Field K] [Differential K] [CharZero K] [Field Cs] [CharZero Cs]
variable (ι : Cs →+* K) {O : COps α} (M : CField α K O)

lemma sQ_map_red (red : α → α) (hred : ∀ q, M.sem (red q) = M.sem q) (e : List ℚ)
    (ws : List α) : sQ M e (ws.map red) = sQ M e ws := by
  unfold sQ
  rw [List.length_map]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [List.getD_eq_getElem (ws.map red) _ (by rw [List.length_map]; exact hi'), List.getElem_map,
    hred, List.getD_eq_getElem ws _ hi']

lemma sC_map_red (red : α → α) (hred : ∀ q, M.sem (red q) = M.sem q) (c : List Cs)
    (ws : List α) : sC ι M c (ws.map red) = sC ι M c ws := by
  unfold sC
  rw [List.length_map]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [List.getD_eq_getElem (ws.map red) _ (by rw [List.length_map]; exact hi'), List.getElem_map,
    hred, List.getD_eq_getElem ws _ hi']

/-- **A solver between two reductions satisfies the same specification**: `red` keeps the values;
the right-hand sides are reduced before the solver, the solutions after. -/
theorem RdeSpecK.red {f : K} {lowerk : List α → List (List ℚ × α)} (h : RdeSpecK ι M f lowerk)
    (red : α → α) (hred : ∀ q, M.sem (red q) = M.sem q) :
    RdeSpecK ι M f (fun ws ↦ (lowerk (ws.map red)).map fun r ↦ (r.1, red r.2)) := by
  refine ⟨fun ws r hr ↦ ?_, fun ws c hc z hz ↦ ?_⟩
  · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    change (M.sem (red r0.2))′ + f * M.sem (red r0.2) = sQ M r0.1 ws
    rw [hred, h.sound _ r0 hr0, sQ_map_red M red hred]
  · obtain ⟨β, hβ1, hβ2⟩ := h.complete (ws.map red) c (by rwa [List.length_map]) z
      (by rw [hz, sC_map_red ι M red hred])
    have hget : ∀ k < (lowerk (ws.map red)).length,
        ((lowerk (ws.map red)).map fun r ↦ (r.1, red r.2)).getD k ([], O.zero) =
          (((lowerk (ws.map red)).getD k ([], O.zero)).1,
            red ((lowerk (ws.map red)).getD k ([], O.zero)).2) := by
      intro k hk
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk), List.getElem_map,
        List.getD_eq_getElem _ _ hk]
    refine ⟨β, fun i ↦ ?_, ?_⟩
    · rw [hβ1 i, List.length_map]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hget k (Finset.mem_range.mp hk)]
    · rw [hβ2, List.length_map]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hget k (Finset.mem_range.mp hk), hred]

end Generic

end Tower.NestM

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m)

/-- **`prdeC` between two reductions**: reduced right-hand sides, reduced solutions. -/
def prdeRedC (m : ℕ) (fr : FRep (LC m)) (ws : List (LC m)) : List (List ℚ × LC m) :=
  (prdeC Fc ks lv m fr (ws.map (redL Fc ks m))).map fun r ↦ (r.1, redL Fc ks m r.2)

/-- **The parametric Risch equation at the top level, an exponential, over `prdeRedC`** (below a
logarithm: `prdeC`). -/
def prdeTopN : (m : ℕ) → FRep (LC m) → List (LC m) → List (List ℚ × LC m)
  | 0, fr, W => prdeC Fc ks lv 0 fr W
  | m + 1, fr, W =>
    match ks m with
    | .exp a => prdeExpC Fc ks m a (prdeRedC Fc ks lv m) fr (W.map (redL Fc ks (m + 1)))
    | .prim _ => prdeC Fc ks lv (m + 1) fr W

/-- The Risch equation `y′ + f y = w` has a solution, by `prdeTopN`. -/
def rdeOKN (m : ℕ) (fr : FRep (LC m)) (w : LC m) : Bool :=
  (prdeTopN Fc ks lv m fr [w]).any fun r ↦ decide (r.1.getD 0 0 ≠ 0)

variable {Fc ks lv} {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

lemma sem_redL (m : ℕ) (h : T.Tr m) (q : LC m) :
    (T.MP m h).sem (redL Fc ks m q) = (T.MP m h).sem q := by
  apply Subtype.ext
  rw [T.sem_MP m h, T.sem_MP m h, T.ev_redL m h]

/-- **The specification of `prdeTopN`** at a certified level whose top generator is an
exponential. -/
theorem prdeTopN_spec (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : m + 1 ≤ T.n) (hc : certC Fc ks lv (m + 1) = true) {a : LC m} (hk : ks m = .exp a)
    (hTr : T.Tr (m + 1)) (fr : FRep (LC (m + 1))) (hok : FRepOK (T.MP (m + 1) hTr) fr) :
    RdeSpecK (algebraMap Cc (T.F (m + 1))) (T.MP (m + 1) hTr)
      ((T.MP (m + 1) hTr).sem (fCode (MO Fc ks (m + 1)) fr)) (prdeTopN Fc ks lv (m + 1) fr) := by
  have hc' := hc
  rw [certX_succ, Bool.and_eq_true] at hc'
  have IH := T.mspecs hmon hdeg lv m (by omega) hc'.1
  have hM := T.mixHyp_succ lv m IH.hyp (by omega) IH.lim hc'.2
  have hc2 := certLevel_exp hk hc'.2
  have e : prdeTopN Fc ks lv (m + 1) fr = fun W ↦
      prdeExpC Fc ks m a (prdeRedC Fc ks lv m) fr (W.map (redL Fc ks (m + 1))) := by
    funext W; simp only [prdeTopN, hk]
  rw [e]
  have hlow : ∀ fr' : FRep (LC m), FRepOK (T.MX m hM.tr) fr' →
      RdeSpecK (algebraMap Cc (T.F m)) (T.MX m hM.tr)
        ((T.MX m hM.tr).sem (fCode (MO Fc ks m) fr')) (prdeRedC Fc ks lv m fr') := by
    intro fr' hok'
    exact RdeSpecK.red _ _ (IH.rde fr' hok') (redL Fc ks m) (fun q ↦ T.sem_redL m _ q)
  have hS := T.prdeExpX_spec m hM hk hc2 (prdeRedC Fc ks lv m) hlow fr hok
  refine ⟨fun ws r hr ↦ ?_, fun ws c hcl z hz ↦ ?_⟩
  · rw [hS.sound _ r hr, sQ_map_red _ _ (fun q ↦ T.sem_redL (m + 1) hTr q)]
  · have := hS.complete (ws.map (redL Fc ks (m + 1))) c (by rwa [List.length_map]) z
      (by rw [hz, sC_map_red _ _ _ (fun q ↦ T.sem_redL (m + 1) hTr q)])
    exact this

/-- **The Risch-equation check by `prdeTopN`** (as `rdeOKFr_iff`). -/
theorem rdeOKN_iff (m : ℕ) (h : T.Tr m) (fr : FRep (LC m))
    (hs : RdeSpecK (algebraMap Cc (T.F m)) (T.MP m h) ((T.MP m h).sem (fCode (MO Fc ks m) fr))
      (prdeTopN Fc ks lv m fr)) (w : LC m) :
    (∃ y : T.F m, y′ + (T.MP m h).sem (fCode (MO Fc ks m) fr) * y = (T.MP m h).sem w) ↔
      rdeOKN Fc ks lv m fr w = true := by
  classical
  set M := T.MP m h
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨β, hβ, -⟩ := hs.complete [w] [1] (fun i hi ↦ by
      rcases i with _ | i
      · simp at hi
      · rfl) y (by
        rw [hy, sC]
        simp)
    have h1 := hβ 0
    rw [List.getD_cons_zero] at h1
    unfold rdeOKN
    rw [List.any_eq_true]
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      have : ((prdeTopN Fc ks lv m fr [w]).getD k ([], (MO Fc ks m).zero)).1.getD 0 0 = 0 := by
        have hmem : (prdeTopN Fc ks lv m fr [w]).getD k ([], (MO Fc ks m).zero) ∈
            prdeTopN Fc ks lv m fr [w] := by
          rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'
        simpa using hall _ hmem
      rw [this, map_zero, mul_zero]] at h1
    exact one_ne_zero h1
  · intro hok
    unfold rdeOKN at hok
    obtain ⟨r, hr, hr0⟩ := List.any_eq_true.mp hok
    simp only [decide_eq_true_eq] at hr0
    have hsd := hs.sound [w] r hr
    rw [sQ] at hsd
    simp only [List.length_cons, List.length_nil, zero_add, Finset.range_one,
      Finset.sum_singleton, List.getD_cons_zero] at hsd
    have hq : ((r.1.getD 0 0 : ℚ) : T.F m) ≠ 0 := by exact_mod_cast hr0
    refine ⟨M.sem r.2 / ((r.1.getD 0 0 : ℚ) : T.F m), ?_⟩
    rw [Derivation.leibniz_div, T.deriv_ratCast]
    simp only [smul_eq_mul, mul_zero, sub_zero]
    field_simp
    linear_combination hsd

/-- **`rdeOKFr` and `rdeOKN` agree** at a certified exponential level: both are the solvability
of the Risch equation. -/
theorem rdeOKFr_eq_rdeOKN (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : m + 1 ≤ T.n) (hc : certC Fc ks lv (m + 1) = true) {a : LC m} (hk : ks m = .exp a)
    (fr : FRep (LC (m + 1))) (hTr : T.Tr (m + 1)) (hok : FRepOK (T.MP (m + 1) hTr) fr)
    (w : LC (m + 1)) :
    rdeOKFr Fc ks lv (m + 1) fr w = rdeOKN Fc ks lv (m + 1) fr w := by
  have MS := T.mspecs hmon hdeg lv (m + 1) hn hc
  have h1 := T.rdeOKFr_iff (m + 1) hTr fr (MS.rde fr hok) w
  have h2 := T.rdeOKN_iff (m + 1) hTr fr (T.prdeTopN_spec hmon hdeg m hn hc hk hTr fr hok) w
  rw [Bool.eq_iff_iff, ← h1, ← h2]

end MTower

variable (Fc) [Fact (Irreducible (toPoly (fKc Fc)))] (ks) (lv)

/-- **The decision of `∫ B θʲ/(tᵏ Aˡ)`, `θⁿ = A`, when `A(0)` is not a constant times an `n`-th
power one level down**: the branch `krZ = none` of `krDecideC`, its Risch equation decided by
`rdeOKN` (reduced codes); `none` when `A(0)` has such a root (the branch of the torsion oracle,
left to `krDecideC`). -/
def krPlain (m n j : ℕ) (A B : GPoly (LC m)) (kt l : ℕ) : Option Bool :=
  if !(decide (1 < n) && decide (0 < j) && decide (j < n) && decide (Nat.Coprime j n)) then none
  else if (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) then none
  else
    match krZ Fc ks lv m n A with
    | none => some (rdeOKN Fc ks lv (m + 1) (kpFr Fc ks m j n A)
        ((B, denC Fc ks m kt l A) : LC (m + 1)))
    | some _ => none

namespace MTower

variable {Fc} {ks} {lv}
variable (T : MTower Fc ks Cc L)

open Classical in
/-- **`krPlain` is correct**: its answer is `krDecideC`'s (the two solvers of the Risch equation
agree), hence the decision of `∫ B θʲ/(tᵏ Aˡ)` for every realization of the tower and every
`n`-th root `θ` of `A` generating the field. Positive and negative answers, `B` of any degree. -/
theorem krPlain_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g) (n j : ℕ)
    [Fact (Irreducible (toPoly (cycK Fc m n)))]
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (b : Bool)
    (hdec : krPlain Fc ks lv m n j A B k l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ ^ j) ↔ b = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  unfold krPlain at hdec
  split_ifs at hdec with h1 h2
  rcases hz : krZ Fc ks lv m n A with _ | z
  swap
  · rw [hz] at hdec; cases hdec
  rw [hz] at hdec
  have heq := T.rdeOKFr_eq_rdeOKN hmon hdeg m (by omega) hc hk (kpFr Fc ks m j n A) hTr
    (T.kpFr_ok m hTr j n A) ((B, denC Fc ks m k l A) : LC (m + 1))
  have hdec' : krDecideC Fc ks lv m n j A B k l (fun fK ↦ searchCert fK n) [] 0 (fun _ ↦ 0) =
      some b := by
    unfold krDecideC
    dsimp only
    rw [if_neg h1, if_neg h2, hz, heq]
    exact hdec
  exact T.krDecideC_correct hmon hdeg m hn hc hk n j A hsqc hdegpos hcop θ hθ hgen B k l [] 0
    (fun _ ↦ 0) _ b hdec'

end MTower

end Curves.MT
