import RischTragerBronstein.Mixed.CompleteXS
import RischTragerBronstein.Mixed.FrontSqrtPoleAccepted
import RischTragerBronstein.Mixed.MTCanon
import RischTragerBronstein.Mixed.FirstSome

/-!
# (a248) `e₁ √a` over one exponential, `a` a cubic, poles with constant residues: a total decision

`uDecideSQ` (`Mixed/UnifiedSqrtQuick.lean`) answers on a pole of `e₁` with a constant squared
residue only when a search finds a *Manin certificate* (`kxPellLOK`, `kxPellDOK`, `kxPellEOK`:
`PellManin.pellLChk`, `pellDChk`). Nothing in the library proves that such a certificate exists
(that is a theorem of the kernel of Manin's map for the Jacobian of `θ² = A(t)`), and the
searches are cut by fixed caps on the size of the codes, so `(uDecideSQ e).isSome` cannot be
proved there (see `notes/totality-census.md`).

For a radicand of **degree 3** in the exponential the library has another decider with a proved
eventual answer, which needs no theorem of the kernel: `kxDecideNC` (`Mixed/KXAllLevels.lean`),
complete by the exact canonical height on the elliptic curve (`ExH.hint_htor`,
`ExH.certQ_exists_nc`, and `kxDecideDK0_decides`, `kxDecideDKS_decides` on the curves that are
constant up to scaling), and its front end `frontSqrtPAuto` with
`frontSqrtPAuto_decides` (`Mixed/FrontSqrtPoleAccepted.lean`): on the Boolean check
`frontSqrtPCubicCheck`, in every realization, `frontSqrtPAuto … N` answers from some `N` on.
This file turns that into a statement with no realization and no bound:

* `Differential.exists_sqrt_gen`: a differential field `L` has an extension `L(√d)` for any `d`
  (`L` itself, or `L[X]/(X² − d)` with its derivation);
* `Curves.MT.Front.evE_lift`, `exists_sqrt_real`: over the line, the tower of any kinds has a
  realization of any height with a square root `θ` of the value of a given expression, which
  generates the field (`MTower.exists_line`, `MTower.exists_lift`);
* **`Curves.MT.Front.frontSqrtPAuto_total`**: on `frontSqrtPCubicCheck`, there is `N` with
  `frontSqrtPAuto [0, −1] a e₁ cs M = some b` for every `M ≥ N` — no realization in the statement;
* `Uni.runSqrtG_ex`; `Uni.clsSQ3At c e`: the checks of `runSqrtG` (the tower, the split
  `e = e₁ √a`, the reduced coefficient of `sqrtRedQ` equal to the coefficient read) and
  `frontSqrtPCubicCheck` (an exponential on top, the radicand squarefree of degree 3 in it,
  at least one pole, `kxOK`, `kxRepOK` when the squared residues are constants, the codes well
  formed); **`Uni.runSQ3_total`**; `Uni.decideSQ3At` (the first bound at which `frontSqrtPAuto`
  answers: `firstSome`, i.e. `Nat.find`), **`Uni.decideSQ3At_spec`**;
* `Uni.clsSQ3`, `Uni.decSQ3`, **`Uni.decSQ3_total`**, `Uni.decSQ3_spec`, `Uni.decSQ3_ok`: on the
  data of `sqrtRedQ` (the data on which `uDecideSQ` runs), behind the gate `sqrtHeavy`.

The class is a check on the input: no Risch equation is solved, no certificate is searched and
no height is computed in it. What the class does **not** contain is said in the notes: a
radicand of degree `≥ 4` (two places at infinity, or genus `≥ 2`).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Differential

/-- **A square root of any element, in an extension of differential fields**: every element of
`L'` is `u + v s` with `u, v` in `L`. -/
theorem exists_sqrt_gen {L : Type} [Field L] [Differential L] [CharZero L] (d : L) :
    ∃ (L' : Type) (_ : Field L') (_ : Differential L') (_ : Algebra L L')
      (_ : DifferentialAlgebra L L') (_ : CharZero L'),
        ∃ s : L', s ^ 2 = algebraMap L L' d ∧
          ∀ z : L', ∃ u v : L, z = algebraMap L L' u + algebraMap L L' v * s := by
  by_cases hsq : ∃ s : L, s ^ 2 = d
  · obtain ⟨s, hs⟩ := hsq
    exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, s,
      by simpa using hs, fun z ↦ ⟨z, 0, by simp⟩⟩
  · push Not at hsq
    set p : L[X] := X ^ 2 - C d with hp
    have hpdeg : p.natDegree = 2 := by rw [hp]; compute_degree!
    have hmon : p.Monic := by rw [hp]; monicity!
    have hirr : Irreducible p := by
      refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hpdeg]; decide) fun x hx ↦ ?_
      apply hsq x
      have := hx.eq_zero
      simp only [hp, eval_sub, eval_pow, eval_X, eval_C] at this
      linear_combination this
    have : Fact (Irreducible p) := ⟨hirr⟩
    have : Fact p.Monic := ⟨hmon⟩
    have : Module.Finite L (AdjoinRoot p) := hmon.finite_adjoinRoot
    have : FiniteDimensional L (AdjoinRoot p) := this
    have : CharZero (AdjoinRoot p) :=
      charZero_of_injective_algebraMap (algebraMap L (AdjoinRoot p)).injective
    have hroot : AdjoinRoot.root p ^ 2 = algebraMap L (AdjoinRoot p) d := by
      have := AdjoinRoot.eval₂_root p
      simp only [hp, eval₂_sub, eval₂_X_pow, eval₂_C] at this
      rw [← AdjoinRoot.algebraMap_eq] at this
      linear_combination this
    refine ⟨AdjoinRoot p, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, AdjoinRoot.root p, hroot, ?_⟩
    intro z
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
    have hmod : AdjoinRoot.mk p q = AdjoinRoot.mk p (q %ₘ p) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨q /ₘ p, ?_⟩
      have := modByMonic_add_div q p
      linear_combination -this
    have hdeg : (q %ₘ p).natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt q hmon (by intro h; rw [h] at hpdeg; simp at hpdeg)
      rw [hpdeg] at this; omega
    rw [hmod, eq_X_add_C_of_natDegree_le_one hdeg]
    refine ⟨(q %ₘ p).coeff 0, (q %ₘ p).coeff 1, ?_⟩
    simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rw [AdjoinRoot.algebraMap_eq]
    ring

end Differential

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

/-- **The value of an expression in a lifted realization** is the image of its value. -/
lemma evE_lift {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m}
    {Cc L : Type} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
    [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (T : MTower Fc ks Cc L) (E : Type) [Field E] [Differential E]
    [Algebra L E] [DifferentialAlgebra L E] [CharZero E]
    (T' : MTower Fc ks (constants E) E)
    (hts : ∀ i, T'.ts i = algebraMap L E (T.ts i))
    (hev : ∀ m q, T'.ev m q = algebraMap L E (T.ev m q)) (nodes : List EE) (e : EE) :
    evE Fc T' nodes e = algebraMap L E (evE Fc T nodes e) := by
  induction e with
  | x =>
    rw [evE, evE, ← ev0_x Fc T', ← ev0_x Fc T]
    exact hev 0 _
  | y =>
    rw [evE, evE, ← ev0_y Fc T', ← ev0_y Fc T]
    exact hev 0 _
  | cst c => simp only [evE, map_ratCast]
  | add a b iha ihb => simp only [evE, map_add, iha, ihb]
  | mul a b iha ihb => simp only [evE, map_mul, iha, ihb]
  | neg a iha => simp only [evE, map_neg, iha]
  | inv a iha => simp only [evE, map_inv₀, iha]
  | exp a _ =>
    simp only [evE]
    cases nodes.idxOf? (EE.exp a) with
    | none => exact (map_zero _).symm
    | some i => exact hts i
  | log a _ =>
    simp only [evE]
    cases nodes.idxOf? (EE.log a) with
    | none => exact (map_zero _).symm
    | some i => exact hts i

/-- **A realization with a square root**: over the line, the tower of the kinds `K` has a
realization of height `n` in a field generated over it by a square root of the value of `a`. -/
theorem exists_sqrt_real (c0 : CPoly ℚ) (K : (m : ℕ) → KindC m) (nodes : List EE) (n : ℕ)
    (a : EE) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : CharZero L)
      (T : MTower ([c0, [1]] : BPoly ℚ) K (constants L) L) (θ : L), T.n = n ∧
        θ ^ 2 = evE [c0, [1]] T nodes a ∧
        ∀ z : L, z ∈ IntermediateField.adjoin (T.F n) {θ} := by
  obtain ⟨Cc, L, _, _, _, _, _, _, _, _, T, hTn, hgenT⟩ := MTower.exists_line c0 K n
  obtain ⟨L', _, _, _, _, _, θ, hθ, hrep⟩ :=
    Differential.exists_sqrt_gen (evE [c0, [1]] T nodes a)
  obtain ⟨T', hn', hts', hev', hF'⟩ := T.exists_lift L'
  refine ⟨L', inferInstance, inferInstance, inferInstance, T', θ, by rw [hn', hTn], ?_, ?_⟩
  · rw [evE_lift T L' T' hts' hev' nodes a]
    exact hθ
  · intro z
    obtain ⟨u, v, rfl⟩ := hrep z
    have hmem : ∀ w : L, algebraMap L L' w ∈ T'.F n := fun w ↦ by
      have := hF' T.n w (hgenT w)
      rwa [hTn] at this
    have hin : ∀ w : L, algebraMap L L' w ∈ IntermediateField.adjoin (T'.F n) {θ} := fun w ↦
      (IntermediateField.adjoin (T'.F n) {θ}).algebraMap_mem (⟨_, hmem w⟩ : T'.F n)
    exact add_mem (hin u) (mul_mem (hin v) (IntermediateField.mem_adjoin_simple_self _ θ))

/-- **The complete cubic front end answers from some bound on**, on the Boolean check
`frontSqrtPCubicCheck`: `frontSqrtPAuto_decides` with the realization of `exists_sqrt_real`. -/
theorem frontSqrtPAuto_total (a e1 : EE) (cs : List EE)
    (h : frontSqrtPCubicCheck [0, -1] (spE a e1 cs) a e1 cs = true) :
    ∃ N b, ∀ M, N ≤ M → frontSqrtPAuto [0, -1] a e1 cs M = some b := by
  obtain ⟨L, _, _, _, T, θ, hTn, hθ, hgen⟩ :=
    exists_sqrt_real [0, -1] (ksOf [[0, -1], [1]] (spE a e1 cs)) (spE a e1 cs).nodesOf
      (spE a e1 cs).nodesOf.length a
  obtain ⟨N0, b, hN, -⟩ := frontSqrtPAuto_decides [0, -1] (lineC_monic [0, -1])
    (lineC_deg [0, -1]) a e1 cs h T hTn θ hθ hgen
  exact ⟨N0, b, hN⟩

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- The complete cubic front end at the bound `N`. -/
def fPA (N : ℕ) (a e1 : EE) (cs : List EE) : Option Bool := frontSqrtPAuto [0, -1] a e1 cs N

/-- The check `frontSqrtPCubicCheck` as a front end: `some true` exactly when it passes. -/
def fPAchk (a e1 : EE) (cs : List EE) : Option Bool :=
  if frontSqrtPCubicCheck [0, -1] (spE a e1 cs) a e1 cs = true then some true else none

/-- **`runSqrtG` answers at some index** when it answers with a front end whose answers imply
an answer of the family at some index (on the given coefficient and poles). -/
theorem runSqrtG_ex {F₁ : EE → EE → List EE → Option Bool}
    {F₂ : ℕ → EE → EE → List EE → Option Bool} (aU : UE) (e1 : EE) (cs : List EE) (e : UE)
    (hF : ∀ a, (F₁ a e1 cs).isSome = true → ∃ N, (F₂ N a e1 cs).isSome = true)
    (h : (runSqrtG F₁ aU e1 cs e).isSome = true) :
    ∃ N, (runSqrtG (F₂ N) aU e1 cs e).isSome = true := by
  unfold runSqrtG at h
  rcases hae : toEEt aU with _ | ae
  · rw [hae] at h
    exact absurd h (by simp)
  rcases hs : toSEr (.root 2 aU) e with _ | s
  · rw [hae, hs] at h
    exact absurd h (by simp)
  rw [hae, hs] at h
  simp only [Option.bind_some] at h
  split_ifs at h with hok
  · obtain ⟨N, hN⟩ := hF ae h
    refine ⟨N, ?_⟩
    unfold runSqrtG
    rw [hae, hs]
    simp only [Option.bind_some]
    rw [ite_eq_left hok]
    exact hN
  · exact absurd h (by simp)

/-- **The class of the complete cubic front end on given data** `c = (√a, e₁, poles)`: the
checks of `runSqrtG` and `frontSqrtPCubicCheck`. -/
def clsSQ3At (c : UE × EE × List EE) (e : UE) : Bool :=
  (runSqrtG fPAchk c.1 c.2.1 c.2.2 e).isSome

/-- **On the class, the complete cubic front end answers at some bound.** -/
theorem runSQ3_total (c : UE × EE × List EE) (e : UE) (h : clsSQ3At c e = true) :
    ∃ N, (runSqrtG (fPA N) c.1 c.2.1 c.2.2 e).isSome = true := by
  refine runSqrtG_ex c.1 c.2.1 c.2.2 e (fun a ha ↦ ?_) h
  unfold fPAchk at ha
  by_cases hc : frontSqrtPCubicCheck [0, -1] (spE a c.2.1 c.2.2) a c.2.1 c.2.2 = true
  · obtain ⟨N, b, hN⟩ := frontSqrtPAuto_total a c.2.1 c.2.2 hc
    refine ⟨N, ?_⟩
    unfold fPA
    rw [hN N le_rfl]
    rfl
  · rw [ite_eq_right hc] at ha
    exact absurd ha (by simp)

/-- **The total decision on the class**: the answer at the first bound at which the complete
cubic front end answers. No bound, no search argument. -/
def decideSQ3At (c : UE × EE × List EE) (e : UE) (h : clsSQ3At c e = true) : Bool :=
  firstSome (fun N ↦ runSqrtG (fPA N) c.1 c.2.1 c.2.2 e) (runSQ3_total c e h)

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma frontOK_PA (N : ℕ) : FrontOK E (fPA N) := fun a e1 cs b hb T hn θ hθ ↦
  ⟨fun hgen ↦ frontSqrtPAuto_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) a e1 cs N
      b hb T hn θ hθ hgen,
    frontSqrtPAuto_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) a e1 cs N b hb T hn θ
      hθ⟩

/-- **`decideSQ3At` is the decision**, in every realization. -/
theorem decideSQ3At_spec (c : UE × EE × List EE) (e : UE) (h : clsSQ3At c e = true)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    decideSQ3At c e h = true ↔ HasElementaryIntegral (val x ρ e) :=
  runSqrtG_spec _ (frontOK_PA _) c.1 c.2.1 c.2.2 e _
    (firstSome_spec (fun N ↦ runSqrtG (fPA N) c.1 c.2.1 c.2.2 e) (runSQ3_total c e h))
    hC x ρ hx hR hG

/-- The data on which the class is tested: those of `sqrtRedQ` (the node `√a`, the reduced
coefficient, its poles) when there is a pole, behind the gate `sqrtHeavy` of `uDecideSQ`. -/
def sq3Cands (e : UE) : List (UE × EE × List EE) :=
  if sqrtHeavy e then [] else
    match sqrtRedQ e with
    | some c => if c.2.2.isEmpty then [] else [c]
    | none => []

/-- **The class `clsSQ3`**: `e₁ √a` over one exponential, `a` squarefree of degree `3` in it,
`e₁` with poles; the checks of `runSqrtG` and `frontSqrtPCubicCheck` on the data of `sqrtRedQ`. -/
def clsSQ3 (e : UE) : Bool := (sq3Cands e).any fun c ↦ clsSQ3At c e

/-- The total decision on `clsSQ3`, `none` outside. -/
def decSQ3 (e : UE) : Option Bool :=
  (sq3Cands e).findSome? fun c ↦
    if h : clsSQ3At c e = true then some (decideSQ3At c e h) else none

/-- **`decSQ3` answers on `clsSQ3`.** -/
theorem decSQ3_total (e : UE) (h : clsSQ3 e = true) : (decSQ3 e).isSome = true :=
  findSome_isSome_of_any (fun c hc ↦ by rw [dite_eq_left hc]; rfl) h

/-- **Every answer of `decSQ3` is the decision.** -/
theorem decSQ3_spec (e : UE) (ans : Bool) (h : decSQ3 e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hc with h1
  cases hc
  exact decideSQ3At_spec c e h1 hC x ρ hx hR hG

lemma decSQ3_ok : UOK decSQ3 :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦ decSQ3_spec e ans h hC x ρ hx hR hG

end Uni
