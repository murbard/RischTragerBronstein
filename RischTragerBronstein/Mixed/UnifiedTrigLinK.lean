import RischTragerBronstein.Mixed.UnifiedTrigLin
import RischTragerBronstein.Mixed.UnifiedClassDec

/-!
# Integer relations between the arguments, then a class rule under `W ≠ 0`

`2 sin(x + eˣ) sin(eˣ) + 2 cos(x + 2eˣ) + cos(x + 2eˣ + 1)` is
`cos x + cos(x + 2eˣ) + cos(x + 2eˣ + 1)` in the function semantics of the sines and the cosines
(`TrigRel`, `TL.trigLin`). Its class `{e^{i(x + 2v)}, e^{i(x + 2v + 1)}}` is elementary only for
`1 + e^{i} = 0`: the answer *not elementary* holds under the hypothesis `W = 1 + e^{i} ≠ 0`
(Lindemann–Weierstrass), which the deciders of `TOKN` give (`tDecideXBCK`, `tDecideXBMK`, …).
`TL.trigLin` takes only `TOK` deciders; this file runs the `TOKN` deciders after the linearization.

* `TL.LinHyp x ρ bs ns S C w`: the hypothesis `w ≠ 0` in the function semantics: in every field
  `M` with `φ : E → M` and `i² = −1`, for every assignment `ρ′` with `ρ′ κ = i`,
  `ρ′(exp(i u)) = ∏ (φ Cⱼ + i φ Sⱼ)^{βⱼ}` for the nodes `exp(i u)` of `w` and an integer vector `β`
  with `u = ∑ βⱼ bⱼ`, and `ρ′ = φ ∘ ρ` on the nodes `ns`, the value of `w` is not zero (for the
  real functions, `ρ′(exp(i u)) = exp(i u)`: `W` is the constant it denotes);
* `TL.TOKNR T`: `TOKN` with `TrigRel` and the hypothesis in the form `LinHyp`;
* `TL.linRunK T` (**`TL.linRunK_toknr`**: `TOKN T → TOKNR (linRunK T)`): the linearization of
  `linRun`, then `T`; a hypothesis `w` is kept only when every node `exp(i u)` of `w` has its
  argument `u` in the new list (`tauIn`), and the new arguments get the values
  `∏ (Cⱼ + i Sⱼ)^{γⱼ}` of their vectors, mapped to `M` by `a + b i ↦ φ a + i φ b` (`qimg`);
* `TL.trigDepKR_spec`: `trigDepK` for a `TOKNR` decider (`TrigRel` carried to the normal form);
* `TL.trigLinK T` = `trigDepK (linRunK T)` after `normDep`, else `linRunK T`;
  **`TL.trigLinK_spec`**: for `T` correct (`TOKN`), an answer `some r` means *not elementary*
  under `RealizesF` and `TrigRel`, provided `LinHypT` (`LinHyp` for the normal form when
  `normDep` applies) when `r = some w`.
-/

open Polynomial Differential IntermediateField
open scoped QuadraticAlgebra

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace TL

/-! ### The image of `E[i]` in a field with a square root of `−1` -/

section Img

variable {E M : Type*} [Field E] [Field M] (φ : E →+* M) (i : M)

/-- `a + b i ↦ φ a + i φ b`. -/
def qimg (z : QA E) : M := φ z.re + i * φ z.im

lemma qimg_one : qimg φ i (1 : QA E) = 1 := by
  simp [qimg]

lemma qimg_mul (hi : i ^ 2 = -1) (z w : QA E) :
    qimg φ i (z * w) = qimg φ i z * qimg φ i w := by
  simp only [qimg, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, map_neg,
    map_one, map_zero]
  linear_combination (-(φ z.im * φ w.im)) * hi

/-- The image as a monoid morphism. -/
def qimgH (hi : i ^ 2 = -1) : QA E →* M where
  toFun := qimg φ i
  map_one' := qimg_one φ i
  map_mul' := qimg_mul φ i hi

lemma qimg_zp (hi : i ^ 2 = -1) (S C : ℕ → E) (j : ℕ) (hSC : S j ^ 2 + C j ^ 2 = 1) (k : ℤ) :
    qimg φ i (zp S C j k) = (φ (C j) + i * φ (S j)) ^ k := by
  have h1 : φ (S j) ^ 2 + φ (C j) ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, hSC, map_one]
  have ht : (φ (C j) + i * φ (S j)) * (φ (C j) - i * φ (S j)) = 1 := by
    linear_combination h1 - φ (S j) ^ 2 * hi
  have hinv : (φ (C j) + i * φ (S j))⁻¹ = φ (C j) - i * φ (S j) :=
    (eq_inv_of_mul_eq_one_right ht).symm
  have htp : qimg φ i (tp S C j) = φ (C j) + i * φ (S j) := rfl
  have htc : qimg φ i (tc S C j) = φ (C j) - i * φ (S j) := by
    simp only [qimg, tc, map_neg]
    ring
  unfold zp
  split_ifs with hk
  · have h2 : qimg φ i (tp S C j ^ k.toNat) = qimgH φ i hi (tp S C j ^ k.toNat) := rfl
    rw [h2, map_pow]
    change qimg φ i (tp S C j) ^ k.toNat = _
    rw [htp]
    conv_rhs => rw [← Int.toNat_of_nonneg hk]
    rw [zpow_natCast]
  · have h2 : qimg φ i (tc S C j ^ (-k).toNat) = qimgH φ i hi (tc S C j ^ (-k).toNat) := rfl
    rw [h2, map_pow]
    change qimg φ i (tc S C j) ^ (-k).toNat = _
    rw [htc, ← hinv]
    have hk' : k = -(((-k).toNat : ℕ) : ℤ) := by omega
    conv_rhs => rw [hk']
    rw [zpow_neg, zpow_natCast, inv_pow]

lemma qimg_pw (hi : i ^ 2 = -1) (n : ℕ) (S C : ℕ → E) (hN : ∀ j < n, S j ^ 2 + C j ^ 2 = 1)
    (β : List ℤ) :
    qimg φ i (pw n S C β) = ∏ j ∈ Finset.range n, (φ (C j) + i * φ (S j)) ^ (vget β j) := by
  have h2 : qimg φ i (pw n S C β) = qimgH φ i hi (pw n S C β) := rfl
  rw [h2, pw, map_prod]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  exact qimg_zp φ i hi S C j (hN j (Finset.mem_range.mp hj)) _

end Img

/-! ### The hypothesis and the decision functions -/

/-- **The hypothesis `w ≠ 0` in the function semantics**: in every field `M` with `φ : E → M` and
`i² = −1`, for every assignment `ρ′` with `ρ′ κ = i`, `ρ′(exp(i u)) = ∏ (φ Cⱼ + i φ Sⱼ)^{βⱼ}` for
every node `exp(i u)` of `w` and some integer vector `β` with `u = ∑ βⱼ bⱼ`, and `ρ′ = φ ∘ ρ` on
the nodes `ns`, the value of `w` is not zero. -/
def LinHyp {E : Type} [Field E] [CharZero E] (x : E) (ρ : UE → E) (bs ns : List UE)
    (S C : ℕ → E) (w : UE) : Prop :=
  ∀ (M : Type) [Field M] (φ : E →+* M) (i : M), i ^ 2 = -1 →
    ∀ ρ' : UE → M, ρ' UT.kap = i →
      (∀ u, UT.tau u ∈ w.nodes → ∃ β : List ℤ,
        UE.val x ρ u = ∑ j ∈ Finset.range bs.length, (vget β j : E) * UE.val x ρ (UTN.arg bs j) ∧
        ρ' (UT.tau u) = ∏ j ∈ Finset.range bs.length, (φ (C j) + i * φ (S j)) ^ (vget β j)) →
      (∀ s ∈ ns, ρ' s = φ (ρ s)) → UE.val (φ x) ρ' w ≠ 0

/-- **A decision function answering *not elementary* under `w ≠ 0`, correct under the function
semantics of the sines and the cosines** (`TOKN` with `TrigRel`, the hypothesis as `LinHyp`). -/
def TOKNR (T : List UE → UTN → Option (Option UE)) : Prop :=
  ∀ (bs : List UE) (e : UTN) (r : Option UE), T bs e = some r →
    ∀ (Kc E : Type) [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
      [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E],
    (∀ c : Kc, c′ = 0) → ∀ (x : E) (ρ : UE → E) (S C : ℕ → E), x′ = 1 →
      Realizes x ρ (e.shadow bs) →
      (∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j) →
      (∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j)) →
      (∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1) →
      TrigRel x ρ bs S C →
      (∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
        C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) →
      (∀ w, r = some w → LinHyp x ρ bs (e.shadow bs).nodes S C w) →
      ¬ HasElementaryIntegral (e.val x ρ S C)

/-- The argument of a node `exp(i u)`. -/
def untau : UE → Option UE
  | .exp (.mul (.root 2 (.cst c)) u) => if c = -1 then some u else none
  | _ => none

lemma untau_tau (u : UE) : untau (UT.tau u) = some u := by
  simp [untau, UT.tau, UT.kap]

/-- Every node `exp(i u)` of `w` has its argument `u` in the list. -/
def tauIn (bs : List UE) (w : UE) : Bool :=
  w.nodes.all fun s ↦ match untau s with
    | some u => decide (u ∈ bs)
    | none => true

lemma tauIn_spec {bs : List UE} {w : UE} (h : tauIn bs w = true) :
    ∀ u, UT.tau u ∈ w.nodes → u ∈ bs := by
  intro u hu
  have h1 := List.all_eq_true.mp h _ hu
  simpa [untau_tau] using h1

/-- The answer of the decider, the hypothesis kept when its nodes `exp(i u)` are arguments. -/
def chkW (bs : List UE) : Option UE → Option (Option UE)
  | none => some none
  | some w => if tauIn bs w then some (some w) else none

lemma chkW_spec {bs : List UE} {r₀ r : Option UE} (h : chkW bs r₀ = some r) :
    r = r₀ ∧ ∀ w, r = some w → tauIn bs w = true := by
  cases r₀ with
  | none =>
    simp only [chkW, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun w hw ↦ by cases hw⟩
  | some w₀ =>
    simp only [chkW] at h
    split_ifs at h with ht
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun w hw ↦ by cases hw; exact ht⟩

/-- **The decision under a hypothesis after the linearization.** -/
def linRunK (T : List UE → UTN → Option (Option UE)) (bs : List UE) (e : UTN) :
    Option (Option UE) :=
  (linPlan bs e).bind fun P ↦
    if P.ok bs e then (T (bs ++ P.nw) (buildE P.L P.asg P.js P.ns)).bind (chkW (bs ++ P.nw))
    else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the new arguments and their sines and cosines
/-- **The linearization is correct under `TrigRel`, for an answer under a hypothesis.** -/
theorem linRunK_toknr (T : List UE → UTN → Option (Option UE)) (hT : TOKN T) :
    TOKNR (linRunK T) := by
  intro bs e r h Kc E _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hTR hG hw
  obtain ⟨P, -, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨r₀, hr₀, hck⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hrr, htau⟩ := chkW_spec hck
  rw [hrr] at hw htau
  simp only [Plan.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hlin, hlen⟩, hnew⟩, hterms⟩, hsub⟩, hsup⟩, -⟩ := hok
  obtain ⟨e', he'⟩ : ∃ e', e' = buildE P.L P.asg P.js P.ns := ⟨_, rfl⟩
  obtain ⟨bs', hbs'⟩ : ∃ bs', bs' = bs ++ P.nw := ⟨_, rfl⟩
  rw [← he', ← hbs'] at hsub hsup hr₀
  rw [← hbs'] at htau
  set n := bs.length with hn
  set A := UE.x :: (e.shadow bs).nodes with hA
  have hAne := atoms_ne x ρ (e.shadow bs) hR hx
  have hN : ∀ j < n, S j ^ 2 + C j ^ 2 = 1 := hSC
  -- the new sines and cosines
  set S' : ℕ → E := fun m ↦ (pw n S C (gam n P.gs m)).im with hS'
  set C' : ℕ → E := fun m ↦ (pw n S C (gam n P.gs m)).re with hC'
  have hold : ∀ m < n, pw n S C (gam n P.gs m) = tp S C m := by
    intro m hm
    rw [gam, if_pos hm, pw_vunit n S C m hm, zp, if_pos (by norm_num)]
    simp
  have hSo : ∀ m < n, S' m = S m := fun m hm ↦ by simp only [hS', hold m hm, tp]
  have hCo : ∀ m < n, C' m = C m := fun m hm ↦ by simp only [hC', hold m hm, tp]
  simp only [newOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hnew
  obtain ⟨hnwl, hnwk⟩ := hnew
  have hlen' : bs'.length = n + P.gs.length := by
    rw [hbs', List.length_append, hnwl]
  -- the value of each new argument is `γ·b`
  have hargv : ∀ m < bs'.length, UE.val x ρ (UTN.arg bs' m) =
      ∑ j ∈ Finset.range n, (vget (gam n P.gs m) j : E) * UE.val x ρ (UTN.arg bs j) := by
    intro m hm
    by_cases hmn : m < n
    · rw [hbs', arg_append_lt bs P.nw m hmn, gam, if_pos hmn]
      rw [Finset.sum_eq_single m]
      · rw [vget_vunit n m 1 m hmn, if_pos rfl]; simp
      · intro i hi him
        rw [vget_vunit n m 1 i (Finset.mem_range.mp hi), if_neg him]; simp
      · intro hm'; exact absurd (Finset.mem_range.mpr hmn) hm'
    · push_neg at hmn
      rw [hbs', arg_append_ge bs P.nw m hmn, gam, if_neg (by omega)]
      have hk : m - n < P.nw.length := by rw [hlen'] at hm; rw [hnwl]; omega
      have h0 := zt_spec x ρ A hAne _ (hnwk (m - n) hk)
      simp only [UE.val] at h0
      rw [← val_linC x ρ bs]
      linear_combination -h0
  -- the derivative of the new arguments
  have hb' : ∀ m < bs'.length, (UE.val x ρ (UTN.arg bs' m))′ =
      ∑ j ∈ Finset.range n, (vget (gam n P.gs m) j : E) * (UE.val x ρ (UTN.arg bs j))′ := by
    intro m hm
    rw [hargv m hm, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Derivation.leibniz, Derivation.map_intCast, smul_eq_mul, smul_eq_mul]
    ring
  have hqd : ∀ m, qd (pw n S C (gam n P.gs m)) = ii (∑ j ∈ Finset.range n,
      (vget (gam n P.gs m) j : E) * (UE.val x ρ (UTN.arg bs j))′) * pw n S C (gam n P.gs m) :=
    fun m ↦ qd_pw S C n (fun j ↦ (UE.val x ρ (UTN.arg bs j))′) (fun j hj ↦ hS j hj)
      (fun j hj ↦ hCd j hj) (gam n P.gs m) n le_rfl
  have hS'd : ∀ m < bs'.length, (S' m)′ = (UE.val x ρ (UTN.arg bs' m))′ * C' m := by
    intro m hm
    have h1 := congrArg QuadraticAlgebra.im (hqd m)
    simp only [qd, ii, QuadraticAlgebra.im_mul, zero_mul, zero_add, add_zero] at h1
    simp only [hS', hC']
    rw [h1, hb' m hm]
  have hC'd : ∀ m < bs'.length, (C' m)′ = -((UE.val x ρ (UTN.arg bs' m))′ * S' m) := by
    intro m hm
    have h1 := congrArg QuadraticAlgebra.re (hqd m)
    simp only [qd, ii, QuadraticAlgebra.re_mul, zero_mul, zero_add] at h1
    simp only [hS', hC']
    rw [h1, hb' m hm]
    ring
  have hSC' : ∀ m < bs'.length, S' m ^ 2 + C' m ^ 2 = 1 :=
    fun m _ ↦ pw_norm n S C hN (gam n P.gs m)
  -- realization and generation
  have hR' : Realizes x ρ (e'.shadow bs') := realizes_mono (nodesSub_spec hsub) hR
  have hG' : ∀ z : E, z ∈ adjoin Kc (insert x ((S' '' {j | j < bs'.length} ∪
      C' '' {j | j < bs'.length}) ∪ ρ '' {s | s ∈ (e'.shadow bs').nodes})) := by
    intro z
    refine adjoin.mono Kc _ _ ?_ (hG z)
    have hnl : n ≤ bs'.length := by rw [hlen']; omega
    rintro w (rfl | (((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)) | ⟨s, hs, rfl⟩))
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ (Or.inl (Or.inl ⟨j, lt_of_lt_of_le hj hnl, ?_⟩))
      exact hSo j hj
    · refine Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨j, lt_of_lt_of_le hj hnl, ?_⟩))
      exact hCo j hj
    · exact Set.mem_insert_of_mem _ (Or.inr ⟨s, nodesSub_spec hsup s hs, rfl⟩)
  -- the value
  have hval : e'.val x ρ S' C' = e.val x ρ S C := by
    rw [← lin_val n x ρ S C hN e P.L hlin, he', buildE, sumU_val, List.map_append,
      List.sum_append, padU_val, add_zero, lfVal]
    have hz : ∀ (L : LF) (asg : List (Option (ℕ × Bool))), L.length = asg.length →
        (∀ ta ∈ L.zip asg, termOK A bs P.gs ta = true) →
        (((L.zip asg).map termU).map fun u ↦ u.val x ρ S' C').sum =
          (L.map (tval n x ρ S C)).sum := by
      intro L
      induction L with
      | nil => intro asg _ _; simp
      | cons t L ih =>
        intro asg hl hok
        cases asg with
        | nil => simp at hl
        | cons a asg =>
          simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
          rw [ih asg (by simpa using hl) fun ta hta ↦ hok ta (List.mem_cons_of_mem _ hta)]
          congr 1
          have hta := hok (t, a) (List.mem_cons_self ..)
          unfold termOK at hta
          unfold termU
          rcases a with _ | ⟨m, s⟩
          · simp only at hta ⊢
            have h0 := zt_spec x ρ A hAne _ hta
            rw [val_linC] at h0
            have h1 := hTR t.1 h0
            have h1' : pw n S C t.1 = 1 := h1
            simp only [UTN.val, tval, h1', QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
            ring
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hta
            have h0 := zt_spec x ρ A hAne _ hta.2
            rw [val_linC] at h0
            have h1 := hTR _ h0
            have h2 := pw_of_rel n S C hN t.1 (gam n P.gs m) s h1
            simp only [UTN.val, tval, UT.csK, hS', hC']
            cases s
            · simp only [if_false, Bool.false_eq_true, val_negS] at h2 ⊢
              rw [h2]
              simp only [cj]
              ring
            · simp only [if_true] at h2 ⊢
              rw [h2]
              ring
    exact hz P.L P.asg hlen (fun ta hta ↦ by
      simp only [List.all_eq_true] at hterms; exact hterms ta hta)
  -- the hypothesis: the new arguments get the values of their vectors
  have hw' : ∀ w, r₀ = some w → ∀ (M : Type) [Field M] (φ : E →+* M) (i : M), i ^ 2 = -1 →
      ∀ ρ' : UE → M, ρ' UT.kap = i →
        (∀ j < bs'.length, ρ' (UT.tau (UTN.arg bs' j)) = φ (C' j) + i * φ (S' j)) →
        (∀ s ∈ (e'.shadow bs').nodes, ρ' s = φ (ρ s)) → UE.val (φ x) ρ' w ≠ 0 := by
    intro w hwr M _ φ i hi ρ' hκ hτ hsh
    refine hw w hwr M φ i hi ρ' hκ ?_ (fun s hs ↦ hsh s (nodesSub_spec hsup s hs))
    intro u hu
    have hub : u ∈ bs' := tauIn_spec (htau w hwr) u hu
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hub
    have harg : UTN.arg bs' m = bs'[m] := by rw [UTN.arg, List.getD_eq_getElem _ _ hm]
    refine ⟨gam n P.gs m, by rw [← harg]; exact hargv m hm, ?_⟩
    rw [← harg, hτ m hm]
    exact qimg_pw φ i hi n S C hN (gam n P.gs m)
  have key := hT _ _ r₀ hr₀ Kc E hC x ρ S' C' hx hR' hS'd hC'd hSC' hG' hw'
  rw [hval] at key
  exact key

set_option maxHeartbeats 1600000 in
-- the field generated over the sines and the cosines
/-- **`trigDepK` for a decision function correct under `TrigRel`** (the proof of
`trigDepK_spec`, `TrigRel` carried to the normal form: the arguments keep their values). -/
theorem trigDepKR_spec (T : List UE → UTN → Option (Option UE)) (hT : TOKNR T)
    (bs : List UE) (e : UTN) (r : Option UE)
    (h : trigDepK T bs e = some r) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hRF : RealizesF x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hTR : TrigRel x ρ bs S C)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes})))
    (hw : ∀ w, r = some w → LinHyp x ((depPlan (e.shadow bs)).rho (e.shadow bs) ρ)
      (bs.map (depPlan (e.shadow bs)).sub) ((depPlan (e.shadow bs)).sub (e.shadow bs)).nodes
      S C w) :
    ¬ HasElementaryIntegral (e.val x ρ S C) := by
  unfold trigDepK at h
  split_ifs at h with hd
  simp only [depOK, Bool.and_eq_true] at hd
  obtain ⟨D, hDdef⟩ : ∃ D : DepPlan, D = depPlan (e.shadow bs) := ⟨_, rfl⟩
  rw [← hDdef] at h hd hw
  have hok := DepPlan.ok_spec _ hd.1
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = D.rho (e.shadow bs) ρ := ⟨_, rfl⟩
  rw [← hρ'] at hw
  have hR' : Realizes x ρ' ((e.mapU D.sub).shadow (bs.map D.sub)) := by
    rw [shadow_mapU, hρ']
    exact DepPlan.realizes_sub hok x ρ hRF
  have hvs : ∀ u : UE, (∀ t ∈ u.nodes, t ∈ (e.shadow bs).nodes) →
      UE.val x ρ' (D.sub u) = UE.val x ρ u := fun u hu ↦ by
    rw [hρ']
    exact DepPlan.val_sub hok x ρ hRF u hu
  have hlen : (bs.map D.sub).length = bs.length := List.length_map _
  have harg : ∀ j < bs.length,
      UE.val x ρ' (UTN.arg (bs.map D.sub) j) = UE.val x ρ (UTN.arg bs j) := fun j hj ↦ by
    rw [arg_map]
    exact hvs _ fun s hs ↦
      List.mem_append_left _ (UTN.nodes_sumL bs _ (UTN.arg_mem bs j hj) s hs)
  have hval : ∀ e' : UTN, (∀ s ∈ (e'.core).nodes, s ∈ (e.shadow bs).nodes) →
      (e'.mapU D.sub).val x ρ' S C = e'.val x ρ S C := by
    intro e'
    induction e' with
    | u w => intro hw; exact hvs w hw
    | add a c iha ihc =>
      intro hw
      simp only [UTN.mapU, UTN.val]
      rw [iha (fun s hs ↦ hw s (List.mem_append_left _ hs)),
        ihc (fun s hs ↦ hw s (List.mem_append_right _ hs))]
    | mul a c iha ihc =>
      intro hw
      simp only [UTN.mapU, UTN.val]
      rw [iha (fun s hs ↦ hw s (List.mem_append_left _ hs)),
        ihc (fun s hs ↦ hw s (List.mem_append_right _ hs))]
    | neg a iha =>
      intro hw
      simp only [UTN.mapU, UTN.val]
      rw [iha hw]
    | inv a iha =>
      intro hw
      simp only [UTN.mapU, UTN.val]
      rw [iha hw]
    | sinK j k => intro _; rfl
    | cosK j k => intro _; rfl
  have hG' : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < (bs.map D.sub).length} ∪
      C '' {j | j < (bs.map D.sub).length}) ∪
        ρ' '' {s | s ∈ ((e.mapU D.sub).shadow (bs.map D.sub)).nodes})) := by
    rw [shadow_mapU, hlen]
    intro z
    obtain ⟨SC, hSCdef⟩ : ∃ SC : Set E,
        SC = S '' {j | j < bs.length} ∪ C '' {j | j < bs.length} := ⟨_, rfl⟩
    rw [← hSCdef] at hG ⊢
    have hG1 : Gen (adjoin Kc SC) x ρ (e.shadow bs) := by
      intro w
      have h1 := hG w
      rw [← Set.union_insert, ← adjoin_adjoin_left] at h1
      exact h1
    have h3 : z ∈ (adjoin (adjoin Kc SC)
        (insert x (ρ' '' {t | t ∈ (D.sub (e.shadow bs)).nodes}))).restrictScalars Kc := by
      rw [hρ']
      exact DepPlan.gen_sub hok x ρ hRF hG1 z
    rw [adjoin_adjoin_left, Set.union_insert] at h3
    exact h3
  have hTR' : TrigRel x ρ' (bs.map D.sub) S C := by
    intro β hβ
    rw [hlen] at hβ ⊢
    refine hTR β ?_
    rw [← hβ]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [harg j (Finset.mem_range.mp hj)]
  have key := hT _ _ r h Kc E hC x ρ' S C hx hR'
    (fun j hj ↦ by rw [harg j (hlen ▸ hj)]; exact hS j (hlen ▸ hj))
    (fun j hj ↦ by rw [harg j (hlen ▸ hj)]; exact hCd j (hlen ▸ hj))
    (fun j hj ↦ hSC j (hlen ▸ hj)) hTR' hG'
    (fun w hw' ↦ by rw [shadow_mapU]; exact hw w hw')
  rw [hval e fun s hs ↦ List.mem_append_right _ hs] at key
  exact key

end Spec

/-- **The linearization after `normDep`, for a decider answering under a hypothesis.** -/
def trigLinK (T : List UE → UTN → Option (Option UE)) (bs : List UE) (e : UTN) :
    Option (Option UE) :=
  if depOK (e.shadow bs) then trigDepK (linRunK T) bs e else linRunK T bs e

/-- **The hypothesis of `trigLinK`**: `LinHyp` for the normal form of `normDep` when it applies
(the values of its nodes given by the plan), for the expression itself otherwise. -/
def LinHypT {E : Type} [Field E] [CharZero E] (x : E) (ρ : UE → E) (bs : List UE) (e : UTN)
    (S C : ℕ → E) (w : UE) : Prop :=
  if depOK (e.shadow bs) then
    LinHyp x ((depPlan (e.shadow bs)).rho (e.shadow bs) ρ) (bs.map (depPlan (e.shadow bs)).sub)
      ((depPlan (e.shadow bs)).sub (e.shadow bs)).nodes S C w
  else LinHyp x ρ bs (e.shadow bs).nodes S C w

section Spec2

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Integer relations between the arguments, then a class rule under a hypothesis.** For a
correct `T` (`TOKN`), an answer `some r` of `trigLinK T` means that the value of `e` has no
elementary integral, in every differential field generated over its constants by `x`, the values
`S j`, `C j` of the sines and the cosines of the arguments and the values of the other nodes, when
the exponentials and the roots satisfy `RealizesF` and the sines and the cosines satisfy
`TrigRel`, provided, when `r = some w`, that `w` does not vanish in the sense of `LinHypT`
(`exp(i u)` evaluated as `∏ (Cⱼ + i Sⱼ)^{βⱼ}` for `u = ∑ βⱼ bⱼ`). -/
theorem trigLinK_spec (T : List UE → UTN → Option (Option UE)) (hT : TOKN T)
    (bs : List UE) (e : UTN) (r : Option UE)
    (h : trigLinK T bs e = some r) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hRF : RealizesF x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hTR : TrigRel x ρ bs S C)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes})))
    (hw : ∀ w, r = some w → LinHypT x ρ bs e S C w) :
    ¬ HasElementaryIntegral (e.val x ρ S C) := by
  unfold trigLinK at h
  split_ifs at h with hd
  · exact trigDepKR_spec (linRunK T) (linRunK_toknr T hT) bs e r h hC x ρ S C hx hRF hS hCd
      hSC hTR hG (fun w hw' ↦ by
        have h1 := hw w hw'
        rw [LinHypT, if_pos hd] at h1
        exact h1)
  · exact linRunK_toknr T hT bs e r h Kc E hC x ρ S C hx hRF.realizes hS hCd hSC hTR hG
      (fun w hw' ↦ by
        have h1 := hw w hw'
        rw [LinHypT, if_neg hd] at h1
        exact h1)

/-- **Without hypothesis**: an answer `some none` of `trigLinK T` means *not elementary* under
`RealizesF` and `TrigRel` alone. -/
theorem trigLinK_none_spec (T : List UE → UTN → Option (Option UE)) (hT : TOKN T)
    (bs : List UE) (e : UTN)
    (h : trigLinK T bs e = some none) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hRF : RealizesF x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hTR : TrigRel x ρ bs S C)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ¬ HasElementaryIntegral (e.val x ρ S C) :=
  trigLinK_spec T hT bs e none h hC x ρ S C hx hRF hS hCd hSC hTR hG (fun w hw ↦ by cases hw)

end Spec2

end TL

end Uni
