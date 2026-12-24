import RischTragerBronstein.Mixed.NKFast210
import RischTragerBronstein.Mixed.MTRedFast

/-!
# (a230) The exact part in a basis `w = T θ` on rows reduced by the checked fast reduction

`exactTG` (`Mixed/NKExactTG.lean`) computes `θ′`, the rows `(θⁱ)′ mod P` and the matrix
`(T′ + T M) T⁻¹` with the operations `MOr = MO.normalizeBy redL`: every operation is followed by
the reduction `redL`, an executable Euclid over nested fractions, which takes 15 ms on entries of
degree 3 in `t` and seconds when a coefficient of the curve contains `x` (a210 and a218 name it as
the cost of `frontNKExp`: `dThetaC`, the rows, `mwFast`).

Here the same computation runs on `MOq = MO.normalizeBy redFZL`: the **checked** fast reduction
of `Mixed/MTRedFast.lean` (`redFast`: an untrusted candidate `A′/B′` for `A/B`, taken when
`A′ B = A B′` and `B, B′ ≠ 0` by the exact zero test; `ev_redFastL`: the value is kept), a zero
numerator read as the code of zero (`redFZ`, `ev_redFZ`).

* `MOq`, `MTower.MPq`: the operations and their model (the values are those of `MP`).
* `nkRowsQ`, `tgWQ`, `exactTGQ`, `traceCRQ`: the rows once, the data of the basis, the exact test
  in a basis on them, the trace check on them (the shapes of `nkRows`, `tgW`, `traceCR` of a210).
* **`exactTGQ_correct`**: the statement of `exactTG_correct` for `exactTGQ` (for every exact test
  in a basis meeting `WexSpec`, every `T`, `T⁻¹`).
* **`traceCRQ_sound`**: the statement of `traceC_sound` for `traceCRQ` on the rows `nkRowsQ`.
* `exactTEVQ`, **`exactTEVQ_correct`**: `exactTEV` on these rows, with `redQ = redFZ` in the
  place of `redC`.

The proofs are those of `Mixed/NKExact.lean`, `Mixed/NKExactT2.lean`, `Mixed/NKExactTG.lean` and
`Mixed/NKLogDecide.lean` (`traceC_sound`), which use of the operations only that they have a model
(`CField`); they are repeated for the model `MPq`.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX CPoly

/-- The checked fast reduction `redFast`, a fraction with a zero numerator (exact zero test)
read as the code of zero: the untrusted candidate of `redFast` for `0 / B` is not accepted by its
check when `B(0) = 0` (its denominator is then `0`), and the fraction would stay unreduced. -/
def redFZ (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (m : ℕ) (q : LC (m + 1)) : LC (m + 1) :=
  if GPoly.isZero (MO Fc ks m) (q : GFrac (LC m)).1 then (MO Fc ks (m + 1)).zero
  else redFast Fc ks m q

/-- The reduction `redFZ` at any level (`0`: the codes are reduced by the operations of
`ℚ(x)`). -/
def redFZL (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) : (m : ℕ) → LC m → LC m
  | 0, q => q
  | m + 1, q => redFZ Fc ks m q

/-- The operations of level `m` with the checked fast reduction after every operation. -/
abbrev MOq (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (m : ℕ) : COps (LC m) :=
  (MO Fc ks m).normalizeBy (redFZL Fc ks m)

section Defs

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- A product check `A B = I` on codes (operations `MOq`). -/
def prodIdCQ (m : ℕ) (N : ℕ) (A B : ℕ → ℕ → LC (m + 1)) : Bool :=
  let O1 := MOq Fc ks (m + 1)
  (List.range N).all fun i ↦ (List.range N).all fun j ↦
    O1.isZero (O1.add (lsumC O1 ((List.range N).map fun k ↦ O1.mul (A i k) (B k j)))
      (O1.neg (if i = j then O1.one else O1.zero)))

/-- `exactTG` on the operations `MOq` (the shape of the proof). -/
def exactTGS (m : ℕ) (wex : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → Option Bool)
    (P : GPoly (LC (m + 1)))
    (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1))) : Option Bool :=
  let O1 := MOq Fc ks (m + 1)
  let N := P.length - 1
  let tm : ℕ → ℕ → LC (m + 1) := fun i j ↦ (Tc.getD i []).getD j O1.zero
  let ti : ℕ → ℕ → LC (m + 1) := fun i j ↦ (Ti.getD i []).getD j O1.zero
  if !(O1.isZero (O1.add (P.getD N O1.zero) (O1.neg O1.one))) || N = 0 ||
    !(prodIdCQ Fc ks m N tm ti && prodIdCQ Fc ks m N ti tm) then none else
  match dThetaC O1 P with
  | none => none
  | some dθ =>
    let mθ : ℕ → ℕ → LC (m + 1) := fun i j ↦ (dPowC O1 P dθ i).getD j O1.zero
    let Mw := (List.range N).map fun i ↦ (List.range N).map fun j ↦
      lsumC O1 ((List.range N).map fun l ↦ O1.mul (O1.add (O1.deriv (tm i l))
        (lsumC O1 ((List.range N).map fun k ↦ O1.mul (tm i k) (mθ k l)))) (ti l j))
    let fw := (List.range N).map fun j ↦
      lsumC O1 ((List.range N).map fun k ↦ O1.mul (f.getD k O1.zero) (ti k j))
    wex N Mw fw

/-- The rows `(θⁱ)′ mod P`, `i < N`, on the operations `MOq` (`none` when `dThetaC` has no
answer). -/
def nkRowsQ (m : ℕ) (P : GPoly (LC (m + 1))) : Option (List (GPoly (LC (m + 1)))) :=
  (dThetaC (MOq Fc ks (m + 1)) P).map fun dθ ↦
    (List.range (P.length - 1)).map fun i ↦ dPowC (MOq Fc ks (m + 1)) P dθ i

/-- The data that `exactTGQ` hands to its exact test in a basis: the size, the matrix of the
basis `w = T θ` and the coordinates of the integrand, from the rows `tb` (operations `MOq`). -/
def tgWQ (m : ℕ) (P : GPoly (LC (m + 1))) (Tc Ti : List (List (LC (m + 1))))
    (f : List (LC (m + 1))) (tb : Option (List (GPoly (LC (m + 1))))) :
    Option (ℕ × List (List (LC (m + 1))) × List (LC (m + 1))) :=
  let O1 := MOq Fc ks (m + 1)
  let N := P.length - 1
  let tm : ℕ → ℕ → LC (m + 1) := fun i j ↦ (Tc.getD i []).getD j O1.zero
  let ti : ℕ → ℕ → LC (m + 1) := fun i j ↦ (Ti.getD i []).getD j O1.zero
  if !(O1.isZero (O1.add (P.getD N O1.zero) (O1.neg O1.one))) || N = 0 ||
    !(prodIdCQ Fc ks m N tm ti && prodIdCQ Fc ks m N ti tm) then none else
  match tb with
  | none => none
  | some tb =>
    some (N, mwFast O1 N tm ti tb, (List.range N).map fun j ↦
      lsumC O1 ((List.range N).map fun k ↦ O1.mul (f.getD k O1.zero) (ti k j)))

/-- **The exact-part test in the basis `w = T θ` on the rows `nkRowsQ`.** -/
def exactTGQ (m : ℕ) (wex : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → Option Bool)
    (P : GPoly (LC (m + 1)))
    (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1))) : Option Bool :=
  match tgWQ Fc ks m P Tc Ti f (nkRowsQ Fc ks m P) with
  | none => none
  | some d => wex d.1 d.2.1 d.2.2

/-- **`exactTGQ` is `exactTGS`.** -/
theorem exactTGQ_eq (m : ℕ)
    (wex : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → Option Bool)
    (P : GPoly (LC (m + 1))) (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1))) :
    exactTGQ Fc ks m wex P Tc Ti f = exactTGS Fc ks m wex P Tc Ti f := by
  unfold exactTGQ exactTGS tgWQ nkRowsQ
  dsimp only
  split_ifs
  · rfl
  rcases dThetaC (MOq Fc ks (m + 1)) P with _ | dθ
  · rfl
  simp only [Option.map_some]
  rw [mwFast_eq]
  rfl

/-- The trace check `s₀ = n`, `∑ⱼ Mᵢⱼ sⱼ = sᵢ′` on the rows `tb` (operations `MOq`). -/
def traceCRQ (m : ℕ) (P : GPoly (LC (m + 1))) (s : List (LC (m + 1)))
    (tb : Option (List (GPoly (LC (m + 1))))) : Bool :=
  let O1 := MOq Fc ks (m + 1)
  let N := P.length - 1
  match tb with
  | none => false
  | some tb =>
    O1.isZero (O1.add (s.getD 0 O1.zero) (O1.neg (O1.natCast N))) &&
    (List.range N).all fun i ↦ O1.isZero (O1.add (lsumC O1 ((List.range N).map fun j ↦
      O1.mul ((tb.getD i []).getD j O1.zero) (s.getD j O1.zero)))
      (O1.neg (O1.deriv (s.getD i O1.zero))))

/-- The trace check in the shape of `traceC` (operations `MOq`). -/
def traceCQ (m : ℕ) (P : GPoly (LC (m + 1))) (s : List (LC (m + 1))) : Bool :=
  let O1 := MOq Fc ks (m + 1)
  let N := P.length - 1
  match dThetaC O1 P with
  | none => false
  | some dθ =>
    O1.isZero (O1.add (s.getD 0 O1.zero) (O1.neg (O1.natCast N))) &&
    (List.range N).all fun i ↦ O1.isZero (O1.add (lsumC O1 ((List.range N).map fun j ↦
      O1.mul ((dPowC O1 P dθ i).getD j O1.zero) (s.getD j O1.zero)))
      (O1.neg (O1.deriv (s.getD i O1.zero))))

/-- **`traceCRQ` on the rows `nkRowsQ` is `traceCQ`.** -/
theorem traceCRQ_eq (m : ℕ) (P : GPoly (LC (m + 1))) (s : List (LC (m + 1))) :
    traceCRQ Fc ks m P s (nkRowsQ Fc ks m P) = traceCQ Fc ks m P s := by
  unfold traceCRQ traceCQ nkRowsQ
  dsimp only
  rcases dThetaC (MOq Fc ks (m + 1)) P with _ | dθ
  · rfl
  simp only [Option.map_some]
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  rw [getD_map_range _ _ _ i (List.mem_range.mp hi)]

/-- The reduction of the entries handed to the exact test in a basis: the checked fast
reduction `redFZ` (in the place of `redC` in `exactTEV`). -/
abbrev redQ (m : ℕ) (c : LC (m + 1)) : LC (m + 1) := redFZ Fc ks m c

/-- **`exactTEV` on the rows `nkRowsQ`**, the entries reduced by `redQ`. -/
def exactTEVQ (m : ℕ) (a : LC m) (rde : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (dg : List (ℚ × ℚ × LC m)) (r : ℕ → ℤ) (C Ci : List (List (LC m))) (dg0 : List (ℚ × ℚ × LC m))
    (P : GPoly (LC (m + 1))) (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1))) :
    Option Bool :=
  exactTGQ Fc ks m (fun N Mw fw ↦ exactWREV Fc ks m a rde dg N
    (Mw.map fun l ↦ l.map (redQ Fc ks m)) (fw.map (redQ Fc ks m)) r C Ci dg0) P Tc Ti f

end Defs

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {Cc L : Type u} [Field Cc] [Field L]
  [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc]
  [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- **`redFZ` keeps the value.** -/
theorem ev_redFZ (m : ℕ) (h : T.Tr (m + 1)) (q : LC (m + 1)) :
    T.ev (m + 1) (redFZ Fc ks m q) = T.ev (m + 1) q := by
  unfold redFZ
  split_ifs with hz
  · have h0 := congrArg Subtype.val (T.MP (m + 1) h).sem_zero
    rw [T.sem_MP] at h0
    rw [h0]
    have hz' := (GPoly.isZero_iff (T.MP m h.of_succ) _).mp hz
    have haev : ∀ p, aeval (T.ts m) (GPoly.toPoly (T.MP m h.of_succ) p) = T.evP m p :=
      T.aeval_toPoly (T.MP m h.of_succ) (T.sem_MP m h.of_succ)
    show (0 : L) = T.evP m (q : GFrac (LC m)).1 / T.evP m (q : GFrac (LC m)).2
    rw [← haev (q : GFrac (LC m)).1, hz', map_zero, zero_div]
  · exact T.ev_redFast m h q

theorem ev_redFZL (m : ℕ) (h : T.Tr m) (q : LC m) :
    T.ev m (redFZL Fc ks m q) = T.ev m q := by
  cases m with
  | zero => rfl
  | succ m => exact T.ev_redFZ m h q

/-- The model of level `m` for the operations `MOq`. -/
noncomputable def MPq (m : ℕ) (h : T.Tr m) :
    CField (LC m) (T.F m) ((MO Fc ks m).normalizeBy (redFZL Fc ks m)) :=
  (T.MP m h).normalizeBy (redFZL Fc ks m) (fun q ↦ Subtype.ext (by
    rw [T.sem_MP, T.sem_MP, T.ev_redFZL m h]))

lemma MPq_sem (m : ℕ) (h : T.Tr m) (q : LC m) : (T.MPq m h).sem q = (T.MPr m h).sem q := rfl

lemma toPoly_MPq (m : ℕ) (h : T.Tr m) (p : GPoly (LC m)) :
    GPoly.toPoly (T.MPq m h) p = GPoly.toPoly (T.MPr m h) p :=
  Polynomial.ext fun i ↦ by rw [coeff_toPoly_sem, coeff_toPoly_sem]; rfl

section Port1

variable (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L)

/-- A polynomial in `θ` with coefficients of level `m + 1` (model `MPq`). -/
noncomputable def evθQ (p : GPoly (LC (m + 1))) : L := aeval θ (GPoly.toPoly (T.MPq (m + 1) h1) p)

lemma evθQ_eq (p : GPoly (LC (m + 1))) : T.evθQ m h1 θ p = T.evθ m h1 θ p := by
  rw [evθQ, evθ, T.toPoly_MPq]


/-- `(p(θ))′ = p^δ(θ) + p_Y(θ) θ′`. -/
lemma deriv_evθQ (p : GPoly (LC (m + 1))) :
    (T.evθQ m h1 θ p)′ = T.evθQ m h1 θ (GPoly.mapD (MOq Fc ks (m + 1)) p) +
      T.evθQ m h1 θ (GPoly.derivX (MOq Fc ks (m + 1)) p) * θ′ := by
  rw [evθQ, deriv_aeval_coeff (T.hcommF m) θ, evθQ, evθQ, GPoly.toPoly_mapD, GPoly.toPoly_derivX]

variable (P : GPoly (LC (m + 1))) (hP : T.evθQ m h1 θ P = 0)

include hP in
lemma evθ_remPQ (p : GPoly (LC (m + 1))) :
    T.evθQ m h1 θ (remP (MOq Fc ks (m + 1)) P p) = T.evθQ m h1 θ p := by
  have hs := GPoly.divMod_spec (T.MPq (m + 1) h1) p P
  unfold evθQ at hP ⊢
  rw [remP, hs, map_add, map_mul, hP, mul_zero, zero_add]

include hP in
/-- **`θ′` from the Bezout identity.** -/
lemma deriv_θQ (dθ : GPoly (LC (m + 1)))
    (hd : dThetaC (MOq Fc ks (m + 1)) P = some dθ) :
    θ′ = T.evθQ m h1 θ dθ := by
  set O1 := MOq Fc ks (m + 1) with hO1
  set M1 := T.MPq (m + 1) h1
  unfold dThetaC at hd
  simp only at hd
  split_ifs at hd with hg
  obtain rfl := Option.some.inj hd
  set e := GPoly.egcd O1 (GPoly.derivX O1 P) P with he
  obtain ⟨a, ha⟩ : ∃ a, GPoly.trim O1 e.1 = [a] := by
    match hx : GPoly.trim O1 e.1, hg with
    | [a], _ => exact ⟨a, rfl⟩
  have hga : (GPoly.trim O1 e.1).getD 0 O1.zero = a := by rw [ha]; rfl
  rw [hga]
  have hne : GPoly.trim O1 e.1 ≠ [] := by rw [ha]; simp
  have hlc0 := (GPoly.natDegree_toPoly_of_trim_ne_nil M1 hne).2.2
  rw [ha] at hlc0
  change M1.sem a ≠ 0 at hlc0
  have hgC : GPoly.toPoly M1 e.1 = C (M1.sem a) := by
    rw [← GPoly.toPoly_trim, ha]; simp
  have hbez := GPoly.egcd_spec M1 (GPoly.derivX O1 P) P
  rw [← he, hgC] at hbez
  have hbezθ := congrArg (aeval θ) hbez
  simp only [map_add, map_mul, aeval_C] at hbezθ
  have hPθ : aeval θ (GPoly.toPoly M1 P) = 0 := hP
  rw [hPθ, mul_zero, add_zero] at hbezθ
  have hdP := T.deriv_evθQ m h1 θ P
  rw [hP, Derivation.map_zero] at hdP
  rw [T.evθ_remPQ m h1 θ P hP]
  unfold evθQ at hdP ⊢
  rw [GPoly.toPoly_smul, GPoly.toPoly_mul, map_mul, map_mul, aeval_C, M1.sem_neg, M1.sem_inv]
  have hg0L : algebraMap (T.F (m + 1)) L (M1.sem a) ≠ 0 :=
    (algebraMap (T.F (m + 1)) L).injective.ne (by simpa using hlc0)
  rw [map_neg, map_inv₀]
  field_simp
  linear_combination (-(aeval θ (GPoly.toPoly M1 e.2.1))) * hdP - θ′ * hbezθ

include hP in
/-- `(θⁱ)′ = (dPowC i)(θ)`. -/
lemma deriv_θ_powQ (dθ : GPoly (LC (m + 1)))
    (hd : dThetaC (MOq Fc ks (m + 1)) P = some dθ) (i : ℕ) :
    (θ ^ i)′ = T.evθQ m h1 θ (dPowC (MOq Fc ks (m + 1)) P dθ i) := by
  unfold dPowC
  split_ifs with hi
  · subst hi; simp [evθQ]
  · rw [T.evθ_remPQ m h1 θ P hP]
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [Derivation.leibniz_pow, T.deriv_θQ m h1 θ P hP dθ hd]
    simp only [evθQ, GPoly.toPoly_mul, GPoly.toPoly_monomial, map_mul, map_pow, aeval_C, aeval_X,
      (T.MPq (m + 1) h1).sem_natCast, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
    rw [map_natCast]
    ring

/-- The coefficients of `(θⁱ)′`. -/
noncomputable def MθQ (dθ : GPoly (LC (m + 1))) (i j : ℕ) : T.F (m + 1) :=
  (T.MPq (m + 1) h1).sem ((dPowC (MOq Fc ks (m + 1)) P dθ i).getD j (MOq Fc ks (m + 1)).zero)

lemma natDegree_dPowCQ (hPm : (GPoly.toPoly (T.MPq (m + 1) h1) P).Monic) (dθ : GPoly (LC (m + 1)))
    (i : ℕ) : (GPoly.toPoly (T.MPq (m + 1) h1) (dPowC (MOq Fc ks (m + 1)) P dθ i)).natDegree <
      (GPoly.toPoly (T.MPq (m + 1) h1) P).natDegree ∨
      GPoly.toPoly (T.MPq (m + 1) h1) (dPowC (MOq Fc ks (m + 1)) P dθ i) = 0 := by
  unfold dPowC
  split_ifs
  · right; simp
  · by_cases h0 : GPoly.toPoly (T.MPq (m + 1) h1) (remP (MOq Fc ks (m + 1)) P
        (GPoly.mul (MOq Fc ks (m + 1)) (GPoly.monomial (MOq Fc ks (m + 1)) (i - 1)
          ((MOq Fc ks (m + 1)).natCast i)) dθ)) = 0
    · right; exact h0
    · left
      have := GPoly.divMod_degree_lt (T.MPq (m + 1) h1) (GPoly.mul (MOq Fc ks (m + 1))
        (GPoly.monomial (MOq Fc ks (m + 1)) (i - 1) ((MOq Fc ks (m + 1)).natCast i)) dθ) P
        hPm.ne_zero
      exact natDegree_lt_natDegree h0 this

include hP in
/-- `(θⁱ)′ = ∑_{j < N} Mᵢⱼ θʲ`. -/
lemma deriv_θ_pow_sumQ (hPm : (GPoly.toPoly (T.MPq (m + 1) h1) P).Monic)
    (dθ : GPoly (LC (m + 1))) (hd : dThetaC (MOq Fc ks (m + 1)) P = some dθ) (i : ℕ) :
    (θ ^ i)′ = ∑ j ∈ Finset.range (GPoly.toPoly (T.MPq (m + 1) h1) P).natDegree,
      (T.MθQ m h1 P dθ i j : L) * θ ^ j := by
  rw [T.deriv_θ_powQ m h1 θ P hP dθ hd i, evθQ]
  rcases T.natDegree_dPowCQ m h1 P hPm dθ i with hlt | h0
  · rw [aeval_eq_sum_range' hlt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_toPoly_sem, MθQ, Algebra.smul_def]
    rfl
  · rw [h0, map_zero]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have : (GPoly.toPoly (T.MPq (m + 1) h1) (dPowC (MOq Fc ks (m + 1)) P dθ i)).coeff j = 0 := by
      rw [h0, coeff_zero]
    rw [coeff_toPoly_sem] at this
    rw [MθQ, this]; simp

end Port1

variable (m : ℕ)

lemma sem_lsum_rangeQ (h1 : T.Tr (m + 1)) (N : ℕ) (g : ℕ → LC (m + 1)) :
    (T.MPq (m + 1) h1).sem (lsumC (MOq Fc ks (m + 1)) ((List.range N).map g)) =
      ∑ k ∈ Finset.range N, (T.MPq (m + 1) h1).sem (g k) := by
  rw [sem_lsumC, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

lemma prodIdC_soundQ (h1 : T.Tr (m + 1)) (N : ℕ) (A B : ℕ → ℕ → LC (m + 1))
    (h : prodIdCQ Fc ks m N A B = true) :
    ∀ i < N, ∀ j < N, ∑ k ∈ Finset.range N, ((T.MPq (m + 1) h1).sem (A i k) : L) *
      (T.MPq (m + 1) h1).sem (B k j) = if i = j then 1 else 0 := by
  intro i hi j hj
  unfold prodIdCQ at h
  simp only [List.all_eq_true, List.mem_range] at h
  have := ((T.MPq (m + 1) h1).isZero_iff _).mp (h i hi j hj)
  rw [(T.MPq (m + 1) h1).sem_add, (T.MPq (m + 1) h1).sem_neg, add_neg_eq_zero,
    T.sem_lsum_rangeQ m h1] at this
  have hc := congrArg (fun z : T.F (m + 1) ↦ (z : L)) this
  simp only [(T.MPq (m + 1) h1).sem_mul, AddSubmonoidClass.coe_finsetSum,
    IntermediateField.coe_mul] at hc
  split_ifs at hc ⊢ with hij
  · rw [(T.MPq (m + 1) h1).sem_one] at hc; simpa using hc
  · rw [(T.MPq (m + 1) h1).sem_zero] at hc; simpa using hc

/-- The specification of an exact test in a basis, written with the model `MPq` (it is
`WexSpec`: the values are the same). -/
def WexSpecQ (h1 : T.Tr (m + 1))
    (wex : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → Option Bool) : Prop :=
  ∀ (N : ℕ) (Mc : List (List (LC (m + 1)))) (f : List (LC (m + 1))) (θw : ℕ → L),
    (∀ i < N, (θw i)′ = ∑ j ∈ Finset.range N,
      ((T.MPq (m + 1) h1).sem ((Mc.getD i []).getD j (MOq Fc ks (m + 1)).zero) : L) * θw j) →
    (∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range N, (a j : L) * θw j = 0 → ∀ j < N, a j = 0) →
    ∀ res, wex N Mc f = some res →
      (res = true ↔ ∃ Y : ℕ → T.F (m + 1),
        (∑ i ∈ Finset.range N, (Y i : L) * θw i)′ =
          ∑ j ∈ Finset.range N,
            ((T.MPq (m + 1) h1).sem (f.getD j (MOq Fc ks (m + 1)).zero) : L) * θw j)

lemma wexSpecQ_of (h1 : T.Tr (m + 1))
    (wex : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → Option Bool)
    (h : T.WexSpec m h1 wex) : T.WexSpecQ m h1 wex := h


set_option maxHeartbeats 3200000 in
/-- Correctness of `exactTGS` (the proof of `exactTG_correct`). -/
theorem exactTGS_correct (h1 : T.Tr (m + 1))
    (wex : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → Option Bool) (hwex : T.WexSpecQ m h1 wex)
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (θ : L) (hP : T.evθQ m h1 θ P = 0)
    (hind : ∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range (P.length - 1), (a j : L) * θ ^ j = 0 →
      ∀ j < P.length - 1, a j = 0)
    (Tc Ti : List (List (LC (m + 1)))) (res : Bool)
    (hres : exactTGS Fc ks m wex P Tc Ti f = some res) :
    res = true ↔ ∃ Y : ℕ → T.F (m + 1),
      (∑ i ∈ Finset.range (P.length - 1), (Y i : L) * θ ^ i)′ =
        ∑ j ∈ Finset.range (P.length - 1),
          ((T.MPq (m + 1) h1).sem (f.getD j (MOq Fc ks (m + 1)).zero) : L) * θ ^ j := by
  classical
  unfold exactTGS at hres
  simp only at hres
  split_ifs at hres with hPc0
  split at hres
  · exact absurd hres (by simp)
  rename_i dθ hd
  have hPc : ¬((!(MOq Fc ks (m + 1)).isZero ((MOq Fc ks (m + 1)).add
      (P.getD (P.length - 1) (MOq Fc ks (m + 1)).zero) ((MOq Fc ks (m + 1)).neg
        (MOq Fc ks (m + 1)).one)) || decide (P.length - 1 = 0)) = true) := by
    intro h; apply hPc0; simp only [Bool.or_eq_true] at h ⊢; exact Or.inl h
  have hok : ((prodIdCQ Fc ks m (P.length - 1) (fun i j ↦ (Tc.getD i []).getD j (MOq Fc ks (m + 1)).zero)
      (fun i j ↦ (Ti.getD i []).getD j (MOq Fc ks (m + 1)).zero) &&
      prodIdCQ Fc ks m (P.length - 1) (fun i j ↦ (Ti.getD i []).getD j (MOq Fc ks (m + 1)).zero)
      (fun i j ↦ (Tc.getD i []).getD j (MOq Fc ks (m + 1)).zero)) = true) := by
    by_contra h; apply hPc0; simp only [Bool.or_eq_true, Bool.not_eq_true'] at h ⊢
    right; simpa using h
  set O1 := MOq Fc ks (m + 1) with hO1
  set M1 := T.MPq (m + 1) h1 with hM1
  -- `P` is monic of degree `(P.length - 1)`
  have hPc' : O1.isZero (O1.add (P.getD (P.length - 1) O1.zero) (O1.neg O1.one)) = true ∧ (P.length - 1) ≠ 0 := by
    revert hPc
    cases O1.isZero (O1.add (P.getD (P.length - 1) O1.zero) (O1.neg O1.one)) <;> simp
  have hlead : M1.sem (P.getD (P.length - 1) O1.zero) = 1 := by
    have := (M1.isZero_iff _).mp hPc'.1
    rw [M1.sem_add, M1.sem_neg, M1.sem_one, add_neg_eq_zero] at this
    exact this
  have hPlen : P.length = (P.length - 1) + 1 := by
    have : P ≠ [] := fun h0' ↦ by rw [h0'] at hPc'; exact hPc'.2 rfl
    have := List.length_pos_of_ne_nil this
    omega
  have hPdeg : (GPoly.toPoly M1 P).natDegree = (P.length - 1) := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_toPoly_sem, List.getD_eq_default _ _ (by
        have : (P.length - 1) < k := by exact_mod_cast hk
        omega), M1.sem_zero]
    · exact le_natDegree_of_ne_zero (by rw [coeff_toPoly_sem, hlead]; exact one_ne_zero)
  have hPm : (GPoly.toPoly M1 P).Monic := by
    rw [Monic, leadingCoeff, hPdeg, coeff_toPoly_sem, hlead]
  set N := P.length - 1 with hN
  have hN0 : N ≠ 0 := hPc'.2
  have hok' : prodIdCQ Fc ks m N (fun i j ↦ (Tc.getD i []).getD j O1.zero)
      (fun i j ↦ (Ti.getD i []).getD j O1.zero) = true ∧
      prodIdCQ Fc ks m N (fun i j ↦ (Ti.getD i []).getD j O1.zero)
      (fun i j ↦ (Tc.getD i []).getD j O1.zero) = true := by
    revert hok
    cases prodIdCQ Fc ks m N (fun i j ↦ (Tc.getD i []).getD j O1.zero)
      (fun i j ↦ (Ti.getD i []).getD j O1.zero) <;>
    cases prodIdCQ Fc ks m N (fun i j ↦ (Ti.getD i []).getD j O1.zero)
      (fun i j ↦ (Tc.getD i []).getD j O1.zero) <;> simp
  -- the values
  set t : ℕ → ℕ → L := fun i j ↦ (M1.sem ((Tc.getD i []).getD j O1.zero) : L) with ht
  set s : ℕ → ℕ → L := fun i j ↦ (M1.sem ((Ti.getD i []).getD j O1.zero) : L) with hs
  have hts := T.prodIdC_soundQ m h1 N _ _ hok'.1
  have hst := T.prodIdC_soundQ m h1 N _ _ hok'.2
  set w : ℕ → L := fun i ↦ ∑ k ∈ Finset.range N, t i k * θ ^ k with hw
  have hθw : ∀ l < N, θ ^ l = ∑ j ∈ Finset.range N, s l j * w j := fun l hl ↦
    (sum_inv_basis N t s (fun k ↦ θ ^ k) hst l hl).symm
  have hθd := fun i ↦ T.deriv_θ_pow_sumQ m h1 θ P hP hPm dθ hd i
  rw [hPdeg] at hθd
  -- the derivation matrix of `w`
  have hwd : ∀ i < N, (w i)′ = ∑ j ∈ Finset.range N,
      ((M1.sem ((((List.range N).map fun i ↦ (List.range N).map fun j ↦
        lsumC O1 ((List.range N).map fun l ↦ O1.mul (O1.add (O1.deriv ((Tc.getD i []).getD l O1.zero))
          (lsumC O1 ((List.range N).map fun k ↦ O1.mul ((Tc.getD i []).getD k O1.zero)
            ((dPowC O1 P dθ k).getD l O1.zero)))) ((Ti.getD l []).getD j O1.zero))).getD i []).getD
              j O1.zero) : T.F (m + 1)) : L) * w j := by
    intro i hi
    have hA : (w i)′ = ∑ l ∈ Finset.range N, (((M1.sem ((Tc.getD i []).getD l O1.zero))′ : T.F (m + 1)) +
        ∑ k ∈ Finset.range N, t i k * (T.MθQ m h1 P dθ k l : L)) * θ ^ l := by
      rw [hw, map_sum]
      simp only [Derivation.leibniz, smul_eq_mul]
      rw [Finset.sum_add_distrib]
      simp only [add_mul, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]; rfl
      · rw [Finset.sum_congr rfl fun k hk ↦ by rw [hθd k, Finset.mul_sum], Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hA]
    refine (Finset.sum_congr rfl fun l hl ↦ by rw [hθw l (Finset.mem_range.mp hl)]).trans ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [NestTower.getD_range_map _ _ hi, NestTower.getD_range_map _ _ (Finset.mem_range.mp hj),
      T.sem_lsum_rangeQ m h1]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [hO1, (T.MPq (m + 1) h1).sem_mul, (T.MPq (m + 1) h1).sem_add,
      (T.MPq (m + 1) h1).sem_deriv, T.sem_lsum_rangeQ m h1,
      IntermediateField.coe_mul, IntermediateField.coe_add, AddSubmonoidClass.coe_finsetSum,
      MTower.coe_deriv, MθQ, ht, hs, Finset.sum_mul]
    ring
  -- independence of `w`
  have hindw : ∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range N, (a j : L) * w j = 0 →
      ∀ j < N, a j = 0 := by
    intro a ha j hj
    have h0 : ∑ k ∈ Finset.range N, ((∑ i ∈ Finset.range N, a i * M1.sem ((Tc.getD i []).getD k O1.zero) :
        T.F (m + 1)) : L) * θ ^ k = 0 := by
      rw [← ha, hw]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hz := hind _ h0
    have := coords_inv N t s (fun i ↦ (a i : L)) hts j hj
    apply Subtype.ext
    change (a j : L) = 0
    rw [← this]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have := congrArg (fun z : T.F (m + 1) ↦ (z : L)) (hz k (Finset.mem_range.mp hk))
    push_cast at this
    simp only [ht]
    rw [this, zero_mul]
  -- the coordinates of `f`
  have hfw : ∀ Y : ℕ → T.F (m + 1),
      ((∑ i ∈ Finset.range N, (Y i : L) * w i)′ = ∑ j ∈ Finset.range N,
        ((M1.sem ((((List.range N).map fun j ↦ lsumC O1 ((List.range N).map fun k ↦
          O1.mul (f.getD k O1.zero) ((Ti.getD k []).getD j O1.zero)))).getD j O1.zero) :
            T.F (m + 1)) : L) * w j) ↔
      ((∑ i ∈ Finset.range N, (Y i : L) * w i)′ = ∑ k ∈ Finset.range N,
        ((M1.sem (f.getD k O1.zero) : T.F (m + 1)) : L) * θ ^ k) := by
    intro Y
    have e : ∑ j ∈ Finset.range N,
        ((M1.sem ((((List.range N).map fun j ↦ lsumC O1 ((List.range N).map fun k ↦
          O1.mul (f.getD k O1.zero) ((Ti.getD k []).getD j O1.zero)))).getD j O1.zero) :
            T.F (m + 1)) : L) * w j = ∑ k ∈ Finset.range N,
        ((M1.sem (f.getD k O1.zero) : T.F (m + 1)) : L) * θ ^ k := by
      refine (Finset.sum_congr rfl fun j hj ↦ by
        rw [NestTower.getD_range_map _ _ (Finset.mem_range.mp hj), T.sem_lsum_rangeQ m h1]).trans ?_
      symm
      refine (Finset.sum_congr rfl fun k hk ↦ by rw [hθw k (Finset.mem_range.mp hk)]).trans ?_
      push_cast
      simp only [hO1, (T.MPq (m + 1) h1).sem_mul, IntermediateField.coe_mul, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e]
  have hW := hwex N _ _ w hwd hindw res hres
  rw [hW]
  constructor
  · rintro ⟨Y, hY⟩
    rw [hfw] at hY
    refine ⟨fun k ↦ ∑ i ∈ Finset.range N, Y i * M1.sem ((Tc.getD i []).getD k O1.zero), ?_⟩
    rw [← hY]
    congr 1
    rw [hw]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rintro ⟨Y', hY'⟩
    refine ⟨fun j ↦ ∑ k ∈ Finset.range N, Y' k * M1.sem ((Ti.getD k []).getD j O1.zero), ?_⟩
    rw [hfw, ← hY']
    congr 1
    symm
    refine (Finset.sum_congr rfl fun k hk ↦ by
      rw [hθw k (Finset.mem_range.mp hk), Finset.mul_sum]).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring


/-- **Correctness of the exact-part test in the basis `w = T θ` on the rows `nkRowsQ`**: the
statement of `exactTG_correct`, for every exact test in a basis meeting `WexSpec`. -/
theorem exactTGQ_correct (h1 : T.Tr (m + 1))
    (wex : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → Option Bool) (hwex : T.WexSpec m h1 wex)
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (θ : L) (hP : T.evθ m h1 θ P = 0)
    (hind : ∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range (P.length - 1), (a j : L) * θ ^ j = 0 →
      ∀ j < P.length - 1, a j = 0)
    (Tc Ti : List (List (LC (m + 1)))) (res : Bool)
    (hres : exactTGQ Fc ks m wex P Tc Ti f = some res) :
    res = true ↔ ∃ Y : ℕ → T.F (m + 1),
      (∑ i ∈ Finset.range (P.length - 1), (Y i : L) * θ ^ i)′ =
        ∑ j ∈ Finset.range (P.length - 1),
          ((T.MPr (m + 1) h1).sem (f.getD j (MOr Fc ks (m + 1)).zero) : L) * θ ^ j := by
  rw [exactTGQ_eq] at hres
  exact T.exactTGS_correct m h1 wex (T.wexSpecQ_of m h1 wex hwex) P f θ
    (by rw [T.evθQ_eq]; exact hP) hind Tc Ti res hres


/-- **The trace check is sound**: `s₀ = n` and `∑ⱼ Mᵢⱼ sⱼ = sᵢ′` for the coefficients of
`(θⁱ)′ = ∑ⱼ Mᵢⱼ θʲ`. -/
lemma traceCQ_sound0 (m : ℕ) (h1 : T.Tr (m + 1)) (Pp : List (GPoly (LC m))) (θ : L)
    (hP : T.evθQ m h1 θ (nkPC Fc ks m Pp) = 0) (s : List (LC (m + 1)))
    (hs : traceCQ Fc ks m (nkPC Fc ks m Pp) s = true) :
    (T.MPq (m + 1) h1).sem (s.getD 0 (MOq Fc ks (m + 1)).zero) = (Pp.length : T.F (m + 1)) ∧
    ∀ i < Pp.length, ∃ c : ℕ → T.F (m + 1),
      (θ ^ i)′ = ∑ j ∈ Finset.range Pp.length, (c j : L) * θ ^ j ∧
      ∑ j ∈ Finset.range Pp.length, c j * (T.MPq (m + 1) h1).sem (s.getD j (MOq Fc ks (m + 1)).zero) =
        ((T.MPq (m + 1) h1).sem (s.getD i (MOq Fc ks (m + 1)).zero))′ := by
  set M := T.MPq (m + 1) h1 with hM
  set O1 := MOq Fc ks (m + 1) with hO1
  have hlen := length_nkPC (Fc := Fc) (ks := ks) m Pp
  have hPm : (GPoly.toPoly M (nkPC Fc ks m Pp)).Monic := by
    rw [hM, T.toPoly_MPq, T.toPoly_nkPC m h1 Pp]; exact polyF_monic _ _
  have hPd : (GPoly.toPoly M (nkPC Fc ks m Pp)).natDegree = Pp.length := by
    rw [hM, T.toPoly_MPq, T.toPoly_nkPC m h1 Pp]; exact polyF_natDegree _ _
  unfold traceCQ at hs
  simp only at hs
  split at hs
  · exact absurd hs (by simp)
  rename_i dθ hd
  rw [Bool.and_eq_true, List.all_eq_true] at hs
  obtain ⟨h0, hall⟩ := hs
  rw [hlen] at h0 hall
  refine ⟨?_, fun i hi ↦ ⟨T.MθQ m h1 (nkPC Fc ks m Pp) dθ i, ?_, ?_⟩⟩
  · have := (M.isZero_iff _).mp h0
    rw [M.sem_add, M.sem_neg, M.sem_natCast, add_neg_eq_zero] at this
    exact this
  · rw [T.deriv_θ_pow_sumQ m h1 θ (nkPC Fc ks m Pp) hP hPm dθ hd i, hPd]
  · have := (M.isZero_iff _).mp (hall i (List.mem_range.mpr hi))
    rw [M.sem_add, M.sem_neg, M.sem_deriv, sem_lsumC, List.map_map, add_neg_eq_zero,
      ← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Function.comp_apply, M.sem_mul]; rfl

/-- **The trace check on the rows `nkRowsQ` is sound**: the statement of `traceC_sound`. -/
lemma traceCRQ_sound (h1 : T.Tr (m + 1)) (Pp : List (GPoly (LC m))) (θ : L)
    (hP : T.evθ m h1 θ (nkPC Fc ks m Pp) = 0) (s : List (LC (m + 1)))
    (hs : traceCRQ Fc ks m (nkPC Fc ks m Pp) s (nkRowsQ Fc ks m (nkPC Fc ks m Pp)) = true) :
    (T.MPr (m + 1) h1).sem (s.getD 0 (MOr Fc ks (m + 1)).zero) = (Pp.length : T.F (m + 1)) ∧
    ∀ i < Pp.length, ∃ c : ℕ → T.F (m + 1),
      (θ ^ i)′ = ∑ j ∈ Finset.range Pp.length, (c j : L) * θ ^ j ∧
      ∑ j ∈ Finset.range Pp.length, c j * (T.MPr (m + 1) h1).sem (s.getD j (MOr Fc ks (m + 1)).zero) =
        ((T.MPr (m + 1) h1).sem (s.getD i (MOr Fc ks (m + 1)).zero))′ := by
  rw [traceCRQ_eq] at hs
  exact T.traceCQ_sound0 m h1 Pp θ (by rw [T.evθQ_eq]; exact hP) s hs

variable {m} (h1 : T.Tr (m + 1))

/-- **`redQ` keeps the value.** -/
lemma sem_getD_map_redQ (l : List (LC (m + 1))) (j : ℕ) :
    (T.MPr (m + 1) h1).sem ((l.map (redQ Fc ks m)).getD j (MOr Fc ks (m + 1)).zero) =
      (T.MPr (m + 1) h1).sem (l.getD j (MOr Fc ks (m + 1)).zero) := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
    exact Subtype.ext (by rw [T.MPr_sem, T.MPr_sem, T.sem_MP, T.sem_MP]; exact T.ev_redFZ m h1 _)
  · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (by omega)]

lemma getD_map_map_redQ (Mw : List (List (LC (m + 1)))) (i : ℕ) :
    (Mw.map fun l ↦ l.map (redQ Fc ks m)).getD i [] = (Mw.getD i []).map (redQ Fc ks m) := by
  have := List.getD_map (fun l : List (LC (m + 1)) ↦ l.map (redQ Fc ks m)) (l := Mw) (n := i) (d := [])
  simpa using this


lemma wexSpec_exactWREVQ (hm : m < T.n) {a : LC m} (hk : ks m = .exp a)
    (htr : Transcendental (T.F m) (T.ts m))
    (rde : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (hrde : ∀ fr : FRep (LC m), FRepOK (T.MP m h1.of_succ) fr →
      RdeSpecK (algebraMap Cc (T.F m)) (T.MP m h1.of_succ)
        ((T.MP m h1.of_succ).sem (fCode (MO Fc ks m) fr)) (rde fr))
    (hom : ∀ z : T.F m, z ≠ 0 → ∀ j : ℤ, j ≠ 0 →
      z′ + (j : T.F m) * (T.MP m h1.of_succ).sem ((MO Fc ks m).deriv a) * z ≠ 0)
    (dg : List (ℚ × ℚ × LC m)) (r : ℕ → ℤ) (C Ci : List (List (LC m))) (dg0 : List (ℚ × ℚ × LC m)) :
    T.WexSpec m h1 (fun N Mw fw ↦ exactWREV Fc ks m a rde dg N (Mw.map fun l ↦ l.map (redQ Fc ks m))
      (fw.map (redQ Fc ks m)) r C Ci dg0) := by
  intro N Mc f θw hw hind res hres
  have hw' : ∀ i < N, (θw i)′ = ∑ j ∈ Finset.range N,
      ((T.MPr (m + 1) h1).sem (((Mc.map fun l ↦ l.map (redQ Fc ks m)).getD i []).getD j
        (MOr Fc ks (m + 1)).zero) : L) * θw j := by
    intro i hi
    rw [hw i hi]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [getD_map_map_redQ (Fc := Fc) (ks := ks), T.sem_getD_map_redQ h1]
  have := T.exactWREV_correct h1 hm hk htr rde hrde dg hom N _ _ r C Ci dg0 θw hw' hind res hres
  rw [this]
  simp only [T.sem_getD_map_redQ h1]


/-- **Correctness of `exactTEVQ`**: the statement of `exactTEV_correct`. -/
theorem exactTEVQ_correct (hm : m < T.n) {a : LC m} (hk : ks m = .exp a)
    (htr : Transcendental (T.F m) (T.ts m))
    (rde : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (hrde : ∀ fr : FRep (LC m), FRepOK (T.MP m h1.of_succ) fr →
      RdeSpecK (algebraMap Cc (T.F m)) (T.MP m h1.of_succ)
        ((T.MP m h1.of_succ).sem (fCode (MO Fc ks m) fr)) (rde fr))
    (hom : ∀ z : T.F m, z ≠ 0 → ∀ j : ℤ, j ≠ 0 →
      z′ + (j : T.F m) * (T.MP m h1.of_succ).sem ((MO Fc ks m).deriv a) * z ≠ 0)
    (dg : List (ℚ × ℚ × LC m)) (r : ℕ → ℤ) (C Ci : List (List (LC m))) (dg0 : List (ℚ × ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (θ : L) (hP : T.evθ m h1 θ P = 0)
    (hind : ∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range (P.length - 1), (a j : L) * θ ^ j = 0 →
      ∀ j < P.length - 1, a j = 0)
    (Tc Ti : List (List (LC (m + 1)))) (res : Bool)
    (hres : exactTEVQ Fc ks m a rde dg r C Ci dg0 P Tc Ti f = some res) :
    res = true ↔ ∃ Y : ℕ → T.F (m + 1),
      (∑ i ∈ Finset.range (P.length - 1), (Y i : L) * θ ^ i)′ =
        ∑ j ∈ Finset.range (P.length - 1),
          ((T.MPr (m + 1) h1).sem (f.getD j (MOr Fc ks (m + 1)).zero) : L) * θ ^ j :=
  T.exactTGQ_correct m h1 _ (T.wexSpec_exactWREVQ h1 hm hk htr rde hrde hom dg r C Ci dg0) P f θ hP
    hind Tc Ti res hres

end MTower

end Curves.MT
