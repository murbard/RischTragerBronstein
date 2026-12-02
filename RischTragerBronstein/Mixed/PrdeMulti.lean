import RischTragerBronstein.Mixed.ExpSumClassK
import RischTragerBronstein.Computable.PRDERational

/-!
# The parametric Risch equation over `R(x)` with several constants

`y′ + (Gn/Gd) y = A₀/D − ∑ⱼ cⱼ Aⱼ/D` for constants `c₁, …, c_m`: the elimination loop
`odeLoopGen` is run once per right-hand side (`A₀` and every `Aⱼ`); the loop is linear in the
right-hand side (`odeLoopGen_prel`, used for an extension of the constants and for the identity),
so the residual of `A₀ − ∑ cⱼ Aⱼ` is `Rm₀ − ∑ cⱼ Rmⱼ`, and the final condition is a linear system
in `(c, λ)` (`linSolve`, complete over every extension of the constants).

* `CPoly.prdeConsL` (`prdeConsL_complete_map`): `false` — no solution for any constants in any
  extension `S` of the coefficient field;
* `CPoly.prdeRationalM` (**`prdeRationalM_complete`**): the same for the rational equation;
* **`Differential.XB.no_rde_of_prdeM`**: no constants `K₁, …, K_m` of a differential field `E`
  and no `y ∈ C_E(x)` with `y′ + χ y = A₀/D + ∑ Kⱼ Aⱼ/D` (`χ ≠ 0` a polynomial);
* **`Differential.XB.hei_class_red`**: the class of a term `s` of non-zero character, the class
  members that are elementary removed: if the sum is elementary, so is
  `(∑ a_u m_u/m_s) m_s` over the remaining members `u` (`s` among them).
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace CPoly

open Differential

variable {R : Type*} [Field R] [DecidableEq R] [CharZero R]

/-- **Is `P₁ Y′ + P₀ Y = A₀ − ∑ cⱼ Aⱼ` solvable for some constants `cⱼ`?** (`false`: no.) -/
def prdeConsL (P₁ P₀ A₀ : CPoly R) (As : List (CPoly R)) (dg : ℕ) (piv : ℕ → R) (N : ℕ) :
    Bool :=
  match (odeLoopGen P₁ P₀ dg piv N ⟨[], A₀, none⟩).hom with
  | none => (linSolve (As.map fun A ↦ (odeLoopGen P₁ P₀ dg piv N ⟨[], A, none⟩).Rm)
      (odeLoopGen P₁ P₀ dg piv N ⟨[], A₀, none⟩).Rm).isSome
  | some yh => (linSolve ((As.map fun A ↦ (odeLoopGen P₁ P₀ dg piv N ⟨[], A, none⟩).Rm) ++
      [neg yh.2]) (odeLoopGen P₁ P₀ dg piv N ⟨[], A₀, none⟩).Rm).isSome

/-- The bound on the degrees of the right-hand sides. -/
def degL (A₀ : CPoly R) (As : List (CPoly R)) : ℕ :=
  As.foldr (fun A m ↦ max m ((trim A).length - 1)) ((trim A₀).length - 1)

/-- The packaged form (`P₀ ≠ 0`, `kb` bounding the zero of the pivot). -/
def prdeConsFull (P₁ P₀ A₀ : CPoly R) (As : List (CPoly R)) (kb : ℕ) : Bool :=
  prdeConsL P₁ P₀ A₀ As (odeDg P₁ P₀) (odePiv P₁ P₀) (max (degL A₀ As - odeDg P₁ P₀) kb + 1)

/-- **`y′ + (Gn/Gd) y = A₀/D − ∑ cⱼ Aⱼ/D` solvable for some constants?** -/
def prdeRationalM (Gn Gd A₀ : CPoly R) (As : List (CPoly R)) (D : CPoly R) : Bool :=
  prdeConsFull (mul Gd D) (sub (mul Gn D) (mul Gd (deriv D))) (mul (mul A₀ D) Gd)
    (As.map fun A ↦ mul (mul A D) Gd) ((trim D).length - 1)

variable {S : Type*} [Field S] [DecidableEq S] [CharZero S] (ι : R →+* S)

/-- `∑ cⱼ Aⱼ` as a list over `S`. -/
def lsumS : List S → List (CPoly R) → CPoly S
  | c :: cs, A :: As => add (smul c (A.map ι)) (lsumS cs As)
  | _, _ => []

lemma toPoly_lsumS : ∀ (cs : List S) (As : List (CPoly R)),
    toPoly (lsumS ι cs As) = lcombS ι cs As
  | c :: cs, A :: As => by
    rw [lsumS, toPoly_add, toPoly_smul, toPoly_listMap, toPoly_lsumS cs As]
    simp [lcombS, List.zipWith_cons_cons]
  | [], _ => by simp [lsumS, lcombS]
  | _ :: _, [] => by simp [lsumS, lcombS]

lemma lcombS_cons (c : S) (cs : List S) (A : CPoly R) (As : List (CPoly R)) :
    lcombS ι (c :: cs) (A :: As) = C c * (toPoly A).map ι + lcombS ι cs As := by
  simp [lcombS, List.zipWith_cons_cons]

lemma lcombS_append_one : ∀ (cs : List S) (vs : List (CPoly R)), cs.length = vs.length →
    ∀ (c : S) (v : CPoly R), lcombS ι (cs ++ [c]) (vs ++ [v]) =
      lcombS ι cs vs + C c * (toPoly v).map ι
  | [], [], _, c, v => by simp [lcombS]
  | c' :: cs, v' :: vs, h, c, v => by
    rw [List.cons_append, List.cons_append, lcombS_cons, lcombS_cons,
      lcombS_append_one cs vs (by simpa using h) c v]
    ring
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

/-- The loop over `S` is linear in the right-hand side. -/
lemma loop_lin (P₁ P₀ : CPoly S) (dg : ℕ) (piv : ℕ → S) (N : ℕ) (c : S) (B₀ B₁ BS : CPoly S)
    (hB : toPoly BS = toPoly B₀ - C c * toPoly B₁) :
    toPoly (odeLoopGen P₁ P₀ dg piv N ⟨[], BS, none⟩).Rm =
        toPoly (odeLoopGen P₁ P₀ dg piv N ⟨[], B₀, none⟩).Rm -
          C c * toPoly (odeLoopGen P₁ P₀ dg piv N ⟨[], B₁, none⟩).Rm ∧
      ((odeLoopGen P₁ P₀ dg piv N ⟨[], BS, none⟩).hom = none ↔
        (odeLoopGen P₁ P₀ dg piv N ⟨[], B₀, none⟩).hom = none) ∧
      ∀ yhS yh, (odeLoopGen P₁ P₀ dg piv N ⟨[], BS, none⟩).hom = some yhS →
        (odeLoopGen P₁ P₀ dg piv N ⟨[], B₀, none⟩).hom = some yh →
        toPoly yhS.2 = toPoly yh.2 := by
  have h := odeLoopGen_prel (RingHom.id S) P₁ P₀ dg piv c N ⟨[], BS, none⟩ ⟨[], B₀, none⟩
    ⟨[], B₁, none⟩ ⟨by simp, by simp [hB], by simp, fun _ _ h _ ↦ by simp at h⟩
  have e1 : ∀ Q : CPoly S, Q.map (RingHom.id S) = Q := fun Q ↦ by simp
  have e2 : (fun k ↦ (RingHom.id S) (piv k)) = piv := rfl
  rw [e1, e1, e2] at h
  obtain ⟨-, hR, hn, hs⟩ := h
  refine ⟨by simpa using hR, hn, fun yhS yh h1 h2 ↦ by simpa using (hs yhS yh h1 h2).2⟩

/-- The loop over `S` on a right-hand side from `R`. -/
lemma loop_map (P₁ P₀ : CPoly R) (dg : ℕ) (piv : ℕ → R) (N : ℕ) (A : CPoly R) (BS : CPoly S)
    (hB : toPoly BS = (toPoly A).map ι) :
    toPoly (odeLoopGen (P₁.map ι) (P₀.map ι) dg (fun k ↦ ι (piv k)) N ⟨[], BS, none⟩).Rm =
        (toPoly (odeLoopGen P₁ P₀ dg piv N ⟨[], A, none⟩).Rm).map ι ∧
      ((odeLoopGen (P₁.map ι) (P₀.map ι) dg (fun k ↦ ι (piv k)) N ⟨[], BS, none⟩).hom = none ↔
        (odeLoopGen P₁ P₀ dg piv N ⟨[], A, none⟩).hom = none) ∧
      ∀ yhS yh,
        (odeLoopGen (P₁.map ι) (P₀.map ι) dg (fun k ↦ ι (piv k)) N ⟨[], BS, none⟩).hom =
          some yhS →
        (odeLoopGen P₁ P₀ dg piv N ⟨[], A, none⟩).hom = some yh →
        toPoly yhS.2 = (toPoly yh.2).map ι := by
  have h := odeLoopGen_prel ι P₁ P₀ dg piv 0 N ⟨[], BS, none⟩ ⟨[], A, none⟩
    ⟨[], A, none⟩ ⟨by simp, by simp [hB], by simp, fun _ _ h _ ↦ by simp at h⟩
  obtain ⟨-, hR, hn, hs⟩ := h
  exact ⟨by simpa using hR, hn, fun yhS yh h1 h2 ↦ (hs yhS yh h1 h2).2⟩

lemma loop_lcomb (P₁ P₀ : CPoly R) (dg : ℕ) (piv : ℕ → R) (N : ℕ) (A₀ : CPoly R) :
    ∀ (cs : List S) (As : List (CPoly R)), cs.length = As.length → ∀ BS : CPoly S,
      toPoly BS = (toPoly A₀).map ι - lcombS ι cs As →
      toPoly (odeLoopGen (P₁.map ι) (P₀.map ι) dg (fun k ↦ ι (piv k)) N ⟨[], BS, none⟩).Rm =
          (toPoly (odeLoopGen P₁ P₀ dg piv N ⟨[], A₀, none⟩).Rm).map ι -
            lcombS ι cs (As.map fun A ↦ (odeLoopGen P₁ P₀ dg piv N ⟨[], A, none⟩).Rm) ∧
        ((odeLoopGen (P₁.map ι) (P₀.map ι) dg (fun k ↦ ι (piv k)) N ⟨[], BS, none⟩).hom =
            none ↔ (odeLoopGen P₁ P₀ dg piv N ⟨[], A₀, none⟩).hom = none) ∧
        ∀ yhS yh,
          (odeLoopGen (P₁.map ι) (P₀.map ι) dg (fun k ↦ ι (piv k)) N ⟨[], BS, none⟩).hom =
            some yhS →
          (odeLoopGen P₁ P₀ dg piv N ⟨[], A₀, none⟩).hom = some yh →
          toPoly yhS.2 = (toPoly yh.2).map ι
  | [], [], _, BS, hB => by
    obtain ⟨h1, h2, h3⟩ := loop_map ι P₁ P₀ dg piv N A₀ BS (by simpa [lcombS] using hB)
    exact ⟨by simpa [lcombS] using h1, h2, h3⟩
  | c :: cs, A :: As, hl, BS, hB => by
    obtain ⟨B', hB'⟩ : ∃ B' : CPoly S, B' = add BS (smul c (A.map ι)) := ⟨_, rfl⟩
    have hB'p : toPoly B' = (toPoly A₀).map ι - lcombS ι cs As := by
      rw [hB', toPoly_add, toPoly_smul, toPoly_listMap, hB, lcombS_cons]
      ring
    obtain ⟨i1, i2, i3⟩ := loop_lcomb P₁ P₀ dg piv N A₀ cs As (by simpa using hl) B' hB'p
    obtain ⟨l1, l2, l3⟩ := loop_lin (P₁.map ι) (P₀.map ι) dg (fun k ↦ ι (piv k)) N c B'
      (A.map ι) BS (by rw [hB'p, toPoly_listMap, hB, lcombS_cons]; ring)
    obtain ⟨m1, -, -⟩ := loop_map ι P₁ P₀ dg piv N A (A.map ι) (toPoly_listMap ι A)
    refine ⟨?_, l2.trans i2, fun yhS yh h1 h2 ↦ ?_⟩
    · rw [l1, i1, m1, List.map_cons, lcombS_cons]
      ring
    · obtain ⟨yh', hyh'⟩ : ∃ yh', (odeLoopGen (P₁.map ι) (P₀.map ι) dg (fun k ↦ ι (piv k)) N
          ⟨[], B', none⟩).hom = some yh' := by
        cases hh : (odeLoopGen (P₁.map ι) (P₀.map ι) dg (fun k ↦ ι (piv k)) N
            ⟨[], B', none⟩).hom with
        | none => exact absurd (l2.mpr hh) (by rw [h1]; simp)
        | some yh' => exact ⟨yh', rfl⟩
      rw [l3 yhS yh' h1 hyh', i3 yh' yh hyh' h2]
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

/-- **Completeness of `prdeConsL`.** -/
theorem prdeConsL_complete_map {P₁ P₀ A₀ : CPoly R} {As : List (CPoly R)} {dg : ℕ}
    {piv : ℕ → R} {N : ℕ}
    (h1 : (toPoly P₁).natDegree ≤ dg + 1) (h0 : (toPoly P₀).natDegree ≤ dg)
    (hpiv : ∀ k, piv k = (k : R) * (toPoly P₁).coeff (dg + 1) + (toPoly P₀).coeff dg)
    (huniq : ∀ k k', piv k = 0 → piv k' = 0 → k = k')
    (cs : List S) (hcs : cs.length = As.length) (Ys : S[X])
    (hYs : opS ι P₁ P₀ Ys = (toPoly A₀).map ι - lcombS ι cs As)
    (hN : Ys.natDegree < N) :
    prdeConsL P₁ P₀ A₀ As dg piv N = true := by
  set AS : CPoly S := sub (A₀.map ι) (lsumS ι cs As) with hAS
  have hAS' : toPoly AS = (toPoly A₀).map ι - lcombS ι cs As := by
    rw [hAS, toPoly_sub, toPoly_listMap, toPoly_lsumS]
  obtain ⟨hR, hn, hs⟩ := loop_lcomb ι P₁ P₀ dg piv N A₀ cs As hcs AS hAS'
  have hS := odeSolveGen_complete_map (RingHom.id S) (P₁ := P₁.map ι) (P₀ := P₀.map ι) (A := AS)
    (dg := dg) (piv := fun k ↦ ι (piv k)) (N := N)
    (by rw [toPoly_listMap]; exact natDegree_map_le.trans h1)
    (by rw [toPoly_listMap]; exact natDegree_map_le.trans h0)
    (fun k ↦ by rw [hpiv, map_add, map_mul, map_natCast, toPoly_listMap, toPoly_listMap, coeff_map,
      coeff_map])
    (fun k k' hk hk' ↦ huniq k k' ((map_eq_zero ι).mp hk) ((map_eq_zero ι).mp hk')) Ys
    (by
      simp only [opS, toPoly_listMap, Polynomial.map_id, hAS']
      exact hYs) hN
  simp only [odeSolveGen] at hS
  set stS := odeLoopGen (P₁.map ι) (P₀.map ι) dg (fun k ↦ ι (piv k)) N ⟨[], AS, none⟩ with hstS
  set st₀ := odeLoopGen P₁ P₀ dg piv N ⟨[], A₀, none⟩ with hst₀
  set rs := As.map fun A ↦ (odeLoopGen P₁ P₀ dg piv N ⟨[], A, none⟩).Rm with hrs
  have hrsl : rs.length = As.length := by rw [hrs, List.length_map]
  unfold prdeConsL
  rw [← hst₀, ← hrs]
  cases hh : st₀.hom with
  | none =>
    have hhS : stS.hom = none := hn.mpr hh
    rw [hhS] at hS
    simp only at hS
    split_ifs at hS with hz
    swap
    · exact absurd rfl hS
    have hz' := (isZero_iff _).mp hz
    rw [hR] at hz'
    have hne := linSolve_complete_map ι rs st₀.Rm cs (by rw [hrsl, hcs])
      (by linear_combination -hz')
    simp only
    exact Option.isSome_iff_ne_none.mpr hne
  | some yh =>
    have hhS : ∃ yhS, stS.hom = some yhS := by
      cases hhS : stS.hom with
      | none => exact absurd (hn.mp hhS) (by rw [hh]; simp)
      | some yhS => exact ⟨yhS, rfl⟩
    obtain ⟨yhS, hhS⟩ := hhS
    have e2 := hs yhS yh hhS hh
    rw [hhS] at hS
    simp only at hS
    revert hS
    cases hcrit : limitedCrit stS.Rm [1] (neg yhS.2) [1] with
    | none => intro hS; exact absurd rfl hS
    | some l =>
      intro _
      have hl := limitedCrit_sound hcrit
      simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, C_1, mul_one, toPoly_neg] at hl
      rw [hR, e2] at hl
      have hne := linSolve_complete_map ι (rs ++ [neg yh.2]) st₀.Rm (cs ++ [l])
        (by simp [hrsl, hcs]) (by
          rw [lcombS_append_one ι cs rs (by rw [hrsl, hcs]), toPoly_neg, Polynomial.map_neg]
          linear_combination -hl)
      simp only
      exact Option.isSome_iff_ne_none.mpr hne

lemma natDegree_lcombS_le : ∀ (cs : List S) (As : List (CPoly R)) (A₀ : CPoly R),
    (lcombS ι cs As).natDegree ≤ degL A₀ As
  | c :: cs, A :: As, A₀ => by
    rw [lcombS_cons]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans
        ((natDegree_toPoly_le A).trans ?_))
      simp only [degL, List.foldr_cons]
      exact le_max_right _ _
    · refine (natDegree_lcombS_le cs As A₀).trans ?_
      simp only [degL, List.foldr_cons]
      exact le_max_left _ _
  | [], _, _ => by simp [lcombS]
  | _ :: _, [], _ => by simp [lcombS]

lemma le_degL (A₀ : CPoly R) : ∀ As : List (CPoly R), (trim A₀).length - 1 ≤ degL A₀ As
  | [] => le_rfl
  | A :: As => by
    simp only [degL, List.foldr_cons]
    exact (le_degL A₀ As).trans (le_max_left _ _)

/-- **Completeness of the packaged form.** -/
theorem prdeConsFull_complete_map {P₁ P₀ A₀ : CPoly R} {As : List (CPoly R)} {kb : ℕ}
    (hP₀ : trim P₀ ≠ []) (hkb : ∀ k, odePiv P₁ P₀ k = 0 → k ≤ kb)
    (cs : List S) (hcs : cs.length = As.length) (Ys : S[X])
    (hYs : (toPoly P₁).map ι * derivative Ys + (toPoly P₀).map ι * Ys =
      (toPoly A₀).map ι - lcombS ι cs As) :
    prdeConsFull P₁ P₀ A₀ As kb = true := by
  set dg := odeDg P₁ P₀ with hdg
  have h1 : (toPoly P₁).natDegree ≤ dg + 1 := by
    have := natDegree_toPoly_le P₁
    have : (trim P₁).length - 2 ≤ dg := le_max_left _ _
    omega
  have h0 : (toPoly P₀).natDegree ≤ dg := (natDegree_toPoly_le P₀).trans (le_max_right _ _)
  have hpiv : ∀ k, odePiv P₁ P₀ k =
      (k : R) * (toPoly P₁).coeff (dg + 1) + (toPoly P₀).coeff dg := fun k ↦ by
    rw [odePiv, coeff_toPoly, coeff_toPoly]
  obtain ⟨hd₀, hlc₀, hlc₀0⟩ := natDegree_toPoly_of_trim_ne_nil hP₀
  have hab : (toPoly P₁).coeff (dg + 1) ≠ 0 ∨ (toPoly P₀).coeff dg ≠ 0 := by
    by_cases hcase : (trim P₁).length - 2 ≤ (trim P₀).length - 1
    · right
      rw [hdg, odeDg, max_eq_right hcase, hlc₀]
      exact hlc₀0
    · left
      have hP₁ : trim P₁ ≠ [] := fun h0' ↦ by rw [h0'] at hcase; simp at hcase
      obtain ⟨-, hlc₁, hlc₁0⟩ := natDegree_toPoly_of_trim_ne_nil hP₁
      have : dg + 1 = (trim P₁).length - 1 := by
        rw [hdg, odeDg, max_eq_left (by omega)]
        omega
      rw [this, hlc₁]
      exact hlc₁0
  have huniq : ∀ k k', odePiv P₁ P₀ k = 0 → odePiv P₁ P₀ k' = 0 → k = k' := by
    intro k k' hk hk'
    rw [hpiv] at hk hk'
    by_cases ha : (toPoly P₁).coeff (dg + 1) = 0
    · rw [ha, mul_zero, zero_add] at hk
      exact absurd hk (hab.resolve_left (not_not.mpr ha))
    · have : ((k : R) - k') * (toPoly P₁).coeff (dg + 1) = 0 := by linear_combination hk - hk'
      have := (mul_eq_zero.mp this).resolve_right ha
      exact_mod_cast sub_eq_zero.mp this
  have hYs' : opS ι P₁ P₀ Ys = (toPoly A₀).map ι - lcombS ι cs As := hYs
  have hbound := natDegree_le_of_opS' ι h1 h0 hpiv (kb := kb)
    (fun k hk hz ↦ absurd (hkb k hz) (by omega)) Ys _ hYs'
  have hB : ((toPoly A₀).map ι - lcombS ι cs As).natDegree ≤ degL A₀ As := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_lcombS_le ι cs As A₀))
    exact natDegree_map_le.trans ((natDegree_toPoly_le A₀).trans (le_degL A₀ As))
  refine prdeConsL_complete_map ι h1 h0 hpiv huniq cs hcs Ys hYs' ?_
  have : max (((toPoly A₀).map ι - lcombS ι cs As).natDegree - dg) kb ≤
      max (degL A₀ As - dg) kb := max_le_max (by omega) le_rfl
  omega

variable [Differential S[X]] {K : Type*} [Field K] [Algebra S[X] K] [IsFractionRing S[X] K]
variable [Differential K] [DifferentialAlgebra S[X] K]

local notation "φ" => algebraMap S[X] K

lemma lcombS_mulD (D Gd : CPoly R) : ∀ (cs : List S) (As : List (CPoly R)),
    lcombS ι cs (As.map fun A ↦ mul (mul A D) Gd) =
      lcombS ι cs As * ((toPoly D).map ι * (toPoly Gd).map ι)
  | c :: cs, A :: As => by
    rw [List.map_cons, lcombS_cons, lcombS_cons, lcombS_mulD D Gd cs As, toPoly_mul, toPoly_mul,
      Polynomial.map_mul, Polynomial.map_mul]
    ring
  | [], _ => by simp [lcombS]
  | _ :: _, [] => by simp [lcombS]

/-- **Completeness of `prdeRationalM`**: if `y′ + (Gn/Gd) y = (A₀ − ∑ cⱼ Aⱼ)/D` has a solution
over an extension `S` of the constants (`Gn/Gd` in lowest terms without simple poles,
`deg Gn + 1 ≠ deg Gd`), `prdeRationalM` answers `true`. -/
theorem prdeRationalM_complete (hD : ∀ P : S[X], P′ = derivative P)
    {Gn Gd A₀ D G₁ : CPoly R} {As : List (CPoly R)} (hD0 : toPoly D ≠ 0)
    (hGn0 : toPoly Gn ≠ 0) (hGd0 : toPoly Gd ≠ 0) (hcop : IsCoprime (toPoly Gn) (toPoly Gd))
    (hr1 : toPoly G₁ ∣ toPoly Gd) (hr2 : toPoly G₁ ∣ derivative (toPoly Gd))
    (hr3 : toPoly Gd ∣ toPoly G₁ ^ 2)
    (hdeg : (toPoly Gn).natDegree + 1 ≠ (toPoly Gd).natDegree)
    (cs : List S) (hcs : cs.length = As.length) (y : K)
    (hy : y′ + φ ((toPoly Gn).map ι) / φ ((toPoly Gd).map ι) * y =
      φ ((toPoly A₀).map ι - lcombS ι cs As) / φ ((toPoly D).map ι)) :
    prdeRationalM Gn Gd A₀ As D = true := by
  have hDS : (toPoly D).map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hD0
  have hGdS : (toPoly Gd).map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hGd0
  have hsq := sq_dvd_of_repeated (Polynomial.map_dvd ι hr1)
    (by rw [derivative_map]; exact Polynomial.map_dvd ι hr2)
    (by rw [← Polynomial.map_pow]; exact Polynomial.map_dvd ι hr3)
  obtain ⟨Ys, hYs⟩ := (rde_rationalG_iff (K := K) hD _ _ _ _ hDS hGdS (hcop.map (mapRingHom ι))
    hsq).mp ⟨y, hy⟩
  set P₁ := mul Gd D with hP₁
  set P₀ := sub (mul Gn D) (mul Gd (deriv D)) with hP₀
  have hP₁poly : toPoly P₁ = toPoly Gd * toPoly D := by rw [hP₁, toPoly_mul]
  have hP₀poly : toPoly P₀ = toPoly Gn * toPoly D - toPoly Gd * derivative (toPoly D) := by
    rw [hP₀, toPoly_sub, toPoly_mul, toPoly_mul, toPoly_deriv]
  obtain ⟨hP₀ne, hpivot⟩ := rde_pivot (toPoly Gn) (toPoly Gd) (toPoly D) hGn0 hGd0 hD0 hdeg
  rw [← hP₀poly, ← hP₁poly] at hpivot
  rw [← hP₀poly] at hP₀ne
  have htP₀ : trim P₀ ≠ [] := fun h0 ↦ hP₀ne ((trim_eq_nil_iff _).mp h0)
  have hd₀ := (natDegree_toPoly_of_trim_ne_nil htP₀).1
  have hd₁ : ∀ hP : trim P₁ ≠ [], (toPoly P₁).natDegree = (trim P₁).length - 1 :=
    fun hP ↦ (natDegree_toPoly_of_trim_ne_nil hP).1
  have hP₁ne : toPoly P₁ ≠ 0 := by rw [hP₁poly]; exact mul_ne_zero hGd0 hD0
  have htP₁ : trim P₁ ≠ [] := fun h0 ↦ hP₁ne ((trim_eq_nil_iff _).mp h0)
  have hdgeq : odeDg P₁ P₀ = max ((toPoly P₁).natDegree - 1) (toPoly P₀).natDegree := by
    rw [odeDg, hd₀, hd₁ htP₁]
    congr 1
  have hDdeg : (toPoly D).natDegree ≤ (trim D).length - 1 := natDegree_toPoly_le D
  have hkb : ∀ k, odePiv P₁ P₀ k = 0 → k ≤ (trim D).length - 1 := fun k hk ↦ by
    rw [odePiv, ← coeff_toPoly, ← coeff_toPoly, hdgeq] at hk
    exact (hpivot k hk).trans hDdeg
  refine prdeConsFull_complete_map ι htP₀ hkb cs (by rw [List.length_map]; exact hcs) Ys ?_
  rw [hP₁poly, hP₀poly, lcombS_mulD]
  simp only [toPoly_mul, Polynomial.map_mul, Polynomial.map_sub, ← derivative_map]
  simp only [coe_mapRingHom] at hYs
  rw [hYs]
  ring

end CPoly

namespace Differential

namespace XB

open XP

section Prde

variable {E : Type} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

open CPoly in
/-- `∑ Kⱼ Aⱼ(x)/D(x)`. -/
noncomputable def sumKA {R : Type} [Field R] (ι : R →+* E) (x : E) (D : CPoly R) :
    List E → List (CPoly R) → E
  | k :: ks, A :: As => k * (eval₂ ι x (toPoly A) / eval₂ ι x (toPoly D)) + sumKA ι x D ks As
  | _, _ => 0

open CPoly in
set_option maxHeartbeats 1600000 in
-- the fraction field `C(x)` of `C[x]` inside `E`
/-- **No constants make the class elementary**: if `prdeRationalM χ 1 A₀ As D` is `false`
(`χ ≠ 0` a polynomial), then `y′ + χ y = A₀/D + ∑ Kⱼ Aⱼ/D` has no solution `y ∈ C(x)` for any
constants `Kⱼ` of `E`. -/
theorem no_rde_of_prdeM {R : Type} [Field R] [DecidableEq R] [CharZero R] (ι : R →+* E)
    (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1) (Gn A₀ D : CPoly R) (As : List (CPoly R))
    (hGn : toPoly Gn ≠ 0) (hD0 : toPoly D ≠ 0)
    (h : prdeRationalM Gn [1] A₀ As D = false) (ks : List E) (hks : ∀ k ∈ ks, k′ = 0)
    (hlen : ks.length = As.length) (y : E) (hy : y ∈ Fl x [])
    (heq : y′ + eval₂ ι x (toPoly Gn) * y =
      eval₂ ι x (toPoly A₀) / eval₂ ι x (toPoly D) + sumKA ι x D ks As) : False := by
  classical
  have htrx : Transcendental (constants E) x :=
    transcendental_of_deriv_ne_zero (fun _ ↦ rfl) (by rw [hx]; exact one_ne_zero)
  have hw : x′ = aeval x (1 : (constants E)[X]) := by rw [hx, map_one]
  let _ := algebraAdjoinSimple (F := constants E) x
  let _ : Differential (constants E)[X] := polynomialOfDeriv (1 : (constants E)[X])
  let _ : Differential (constants E)⟮x⟯ :=
    differentialOfDerivClosed (derivClosed_adjoin_simple x 1 hw)
  have hFR : IsFractionRing (constants E)[X] (constants E)⟮x⟯ :=
    isFractionRing_adjoin_simple x htrx
  have hDA : DifferentialAlgebra (constants E)[X] (constants E)⟮x⟯ :=
    differentialAlgebra_adjoin_simple x 1 hw
  have hDd : ∀ P : (constants E)[X], P′ = derivative P := fun P ↦
    implicitDeriv_one_of_trivial (fun _ ↦ rfl) P
  obtain ⟨ιc, hιc⟩ : ∃ ιc : R →+* constants E, ∀ r, ((ιc r : constants E) : E) = ι r :=
    ⟨ι.codRestrict (constants E) hι, fun _ ↦ rfl⟩
  have hcomp : (algebraMap (constants E) E).comp ιc = ι := RingHom.ext fun r ↦ hιc r
  have hφP : ∀ P : (constants E)[X], ((algebraMap (constants E)[X] (constants E)⟮x⟯ P :
      (constants E)⟮x⟯) : E) = eval₂ (algebraMap (constants E) E) x P := fun P ↦ by
    rw [algebraMap_adjoinSimple, aeval_def]
  have hφ : ∀ Q : CPoly R, ((algebraMap (constants E)[X] (constants E)⟮x⟯
      ((toPoly Q).map ιc) : (constants E)⟮x⟯) : E) = eval₂ ι x (toPoly Q) := fun Q ↦ by
    rw [hφP, eval₂_map, hcomp]
  -- the constants
  obtain ⟨cs, hcs, hcsv⟩ : ∃ cs : List (constants E), cs.length = ks.length ∧
      ∀ i, ((cs.getD i 0 : constants E) : E) = -ks.getD i 0 := by
    refine ⟨ks.attach.map fun k ↦ -⟨k.1, hks k.1 k.2⟩, by simp, fun i ↦ ?_⟩
    rcases Nat.lt_or_ge i ks.length with hi | hi
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
      simp
    · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ hi]
      simp
  have hsum : ∀ (cs' : List (constants E)) (ks' : List E) (As' : List (CPoly R)),
      cs'.length = ks'.length → (∀ i, ((cs'.getD i 0 : constants E) : E) = -ks'.getD i 0) →
      eval₂ (algebraMap (constants E) E) x (lcombS ιc cs' As') =
        -(sumKA ι x D ks' As' * eval₂ ι x (toPoly D)) := by
    intro cs'
    induction cs' with
    | nil =>
      intro ks' As' hl _
      cases ks' with
      | nil => simp [lcombS, sumKA]
      | cons _ _ => simp at hl
    | cons c cs' ih =>
      intro ks' As' hl hv
      cases ks' with
      | nil => simp at hl
      | cons k ks' =>
        cases As' with
        | nil => simp [lcombS, sumKA]
        | cons A As' =>
          rw [lcombS_cons, eval₂_add, eval₂_mul, eval₂_C, eval₂_map, hcomp,
            ih ks' As' (by simpa using hl) (fun i ↦ by simpa using hv (i + 1))]
          have hc : ((c : constants E) : E) = -k := by simpa using hv 0
          change (c : E) * _ + _ = _
          rw [hc, sumKA]
          by_cases hD : eval₂ ι x (toPoly D) = 0
          · exact absurd (Uni.eval₂_x_inj ι hι x hx _ hD) hD0
          field_simp
          ring
  have h1 : toPoly ([1] : CPoly R) = 1 := by simp [CPoly.toPoly]
  have hD1 : eval₂ ι x (toPoly D) ≠ 0 := fun h0 ↦ hD0 (Uni.eval₂_x_inj ι hι x hx _ h0)
  have hT := prdeRationalM_complete (K := (constants E)⟮x⟯) ιc hDd (Gn := Gn) (Gd := [1])
    (A₀ := A₀) (D := D) (G₁ := [1]) (As := As) hD0 hGn
    (by rw [h1]; exact one_ne_zero) (by rw [h1]; exact isCoprime_one_right)
    (by rw [h1]) (by rw [h1]; exact one_dvd _) (by rw [h1]; exact one_dvd _)
    (by rw [h1, natDegree_one]; exact Nat.succ_ne_zero _) cs (by rw [hcs, hlen]) ⟨y, hy⟩ (by
      apply Subtype.ext
      have hφ1 : ((algebraMap (constants E)[X] (constants E)⟮x⟯
          (Polynomial.map ιc 1) : (constants E)⟮x⟯) : E) = 1 := by
        rw [Polynomial.map_one, map_one]
        rfl
      simp only [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_div,
        hφ, h1, hφ1, div_one, map_sub, AddSubgroupClass.coe_sub, hφP]
      change y′ + eval₂ ι x (toPoly Gn) * y = _
      rw [heq, hsum cs ks As hcs hcsv]
      field_simp
      ring)
  rw [hT] at h
  exact Bool.noConfusion h

end Prde

section ClassRed

variable {L : Type} [Field L] [Differential L] [CharZero L]

set_option maxHeartbeats 1600000 in
-- the class of `s`, minus its elementary members
/-- **The class of `s` without its elementary members**: if the sum is elementary, so is the
merged term `(∑ a_u m_u/m_s) m_s` over the members `u` of the class of `s` with `q u`, when
every other member of the class is elementary. -/
theorem hei_class_red (S : Subfield L) (hS : ∀ c : L, c′ = 0 → c ∈ S) (gs : List (L × L))
    (hgs2 : ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1)
    (split : ∀ G : List (List ℤ × L), (G.map fun p ↦ lin gs p.1).Nodup → (∀ g ∈ G, g.2 ∈ S) →
      ∀ w ∈ G, lin gs w.1 ≠ 0 → HasElementaryIntegral ((G.map (termVal' gs)).sum) →
        HasElementaryIntegral (termVal' gs w))
    (T : List (List ℤ × L)) (hT : ∀ t ∈ T, t.2 ∈ S) (hnd : (T.map Prod.fst).Nodup)
    (s : List ℤ × L) (hs : s ∈ T) (hs0 : lin gs s.1 ≠ 0)
    (p : List ℤ × L → Bool) (hp : ∀ t, p t = true ↔ lin gs t.1 ≠ lin gs s.1)
    (q : List ℤ × L → Bool)
    (hq : ∀ u ∈ T, lin gs u.1 = lin gs s.1 → q u = false → HasElementaryIntegral (termVal' gs u))
    (h : HasElementaryIntegral ((T.map (termVal' gs)).sum)) :
    HasElementaryIntegral (termVal' gs (s.1,
      ((T.filter fun a ↦ !p a && q a).map fun u ↦ u.2 * (mono gs u.1 / mono gs s.1)).sum)) := by
  classical
  have hm0 : ∀ v : List ℤ, mono gs v ≠ 0 := fun v ↦ mono_ne_zero' gs v fun g hg ↦ (hgs2 g hg).1
  have hcl := hei_class_sum S hS gs hgs2 split T hT hnd s hs hs0 p hp h
  have hsplit : ∀ l : List (List ℤ × L), ((l.filter fun a ↦ !p a).map (termVal' gs)).sum =
      ((l.filter fun a ↦ !p a && q a).map (termVal' gs)).sum +
        ((l.filter fun a ↦ !p a && !q a).map (termVal' gs)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      cases hpa : p a <;> cases hqa : q a <;> simp [hpa, hqa, ih] <;> ring
  have hrest : HasElementaryIntegral
      (((T.filter fun a ↦ !p a && !q a).map (termVal' gs)).sum) := by
    refine Uni.hei_list_sum _ _ fun u hu ↦ ?_
    obtain ⟨huT, hpq⟩ := List.mem_filter.mp hu
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpq
    refine hq u huT ?_ hpq.2
    by_contra hne
    rw [(hp u).mpr hne] at hpq
    cases hpq.1
  have h2 := hcl.sub hrest
  rw [hsplit T, add_sub_cancel_right] at h2
  have hval : termVal' gs (s.1,
      ((T.filter fun a ↦ !p a && q a).map fun u ↦ u.2 * (mono gs u.1 / mono gs s.1)).sum) =
      ((T.filter fun a ↦ !p a && q a).map (termVal' gs)).sum := by
    simp only [termVal']
    rw [← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    have := hm0 s.1
    field_simp
    rfl
  rw [hval]
  exact h2

end ClassRed

end XB

end Differential
