import RischTragerBronstein.Mixed.PellMultiAdapter
import RischTragerBronstein.Mixed.PellCheck

/-!
# The Manin certificate with `diff` steps, checked on codes

Over any computable model `M : CField α K O`:

* `PellManin.pellDChk O A g ts c steps mu`: the Boolean check of `PellManin.CertD` for the
  polynomial coded by `A`, the abscissae `ts`, the abscissa read `c`. A step is a triple
  `(lam, w, row)`: the row `a = ∑ lamᵢ rowᵢ` over the rows already produced and the weights `w`
  of a `diff` step, checked by `φ_w(2A Xᵏ) = aₖ` (`k < g + r`) and
  `φ_w(T (2A (Xᵏ)′ − Xᵏ A′)) = 0` (`k ≤ g`); it produces the row `aₖ′ + φ_w(Xᵏ δA)`, which is
  compared with the row `row` stated by the step (so that the rows used later are the normalized
  codes of the search). At the end `∑ muᵢ rowᵢ = ν (1, c, c², …)` with `ν ≠ 0`.
  **`pellDChk_sound`**: a passed check gives `CertD (toPoly M A) g (ts.map sem) (sem c)`.
* `PellManin.pellDSearch O nrm sz cap A g ts c rounds maxw`: the untrusted search, by
  prolongation: at each round all pairs `(lam, w)` passing the step's conditions are found by
  linear algebra over the codes (the weights `w` in a basis computed once, `prepD`, so that a
  round is a system of `g + r` equations) and the rows they produce are added when they increase
  the rank;
  the search stops when the row `(1, c, c², …)` is in the span. It is bounded: `rounds` rounds,
  `maxw` weights, and every code of the eliminations of size at most `cap` (`sz` a size of the
  codes); it gives up (`none`) when a bound is exceeded.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace PellManin

/-- A step of the certificate: the combination `lam`, the weights `w`, the row produced. -/
abbrev StepD (α : Type*) := List α × List α × List α

variable {α : Type*} (O : COps α)

/-- `∏ (X − t)`. -/
def prodT : List α → GPoly α
  | [] => [O.one]
  | t :: ts => GPoly.mul O [O.neg t, O.one] (prodT ts)

/-- `T (2 A (Xᵏ)′ − Xᵏ A′)`. -/
def eqQT (A T : GPoly α) (k : ℕ) : GPoly α :=
  GPoly.mul O T
    (GPoly.sub O (GPoly.mul O (GPoly.smul O (O.natCast 2) A) (GPoly.derivX O (xpow O k)))
      (GPoly.mul O (xpow O k) (GPoly.derivX O A)))

/-- The coordinate `k` of `∑ lamᵢ rowᵢ`. -/
def comb : List α → List (List α) → ℕ → α
  | [], _, _ => O.zero
  | _ :: _, [], _ => O.zero
  | l :: lam, r :: rows, k => O.add (O.mul l (r.getD k O.zero)) (comb lam rows k)

/-- One `diff` step: the new row, when the conditions hold. -/
def stepD (A T : GPoly α) (g n : ℕ) (rows : List (List α)) (s : StepD α) :
    Option (List α) :=
  if (List.range n).all (fun k ↦
      O.isZero (O.add (phiC O s.2.1 (eq0 O A k)) (O.neg (comb O s.1 rows k)))) &&
    (List.range (g + 1)).all (fun k ↦ O.isZero (phiC O s.2.1 (eqQT O A T k))) &&
    (List.range n).all (fun k ↦ O.isZero (O.add
      (O.add (O.deriv (comb O s.1 rows k)) (phiC O s.2.1 (eqS O A k)))
      (O.neg (s.2.2.getD k O.zero)))) then
    some s.2.2
  else none

/-- The rows produced by a list of steps. -/
def runD (A T : GPoly α) (g n : ℕ) : List (StepD α) → List (List α) →
    Option (List (List α))
  | [], rows => some rows
  | s :: ss, rows =>
    match stepD O A T g n rows s with
    | none => none
    | some r => runD A T g n ss (rows ++ [r])

/-- **The check of the Manin certificate with `diff` steps on codes.** -/
def pellDChk (A : GPoly α) (g : ℕ) (ts : List α) (c : α) (steps : List (StepD α))
    (mu : List α) : Bool :=
  ts.all (fun t ↦ O.isZero (O.deriv t)) &&
  match runD O A (prodT O ts) g (g + ts.length) steps [] with
  | none => false
  | some rows =>
    !O.isZero (comb O mu rows 0) &&
    (List.range (g + ts.length)).all fun k ↦
      O.isZero (O.add (comb O mu rows k) (O.neg (O.mul (comb O mu rows 0) (powC O c k))))

section Search

variable (nrm : α → α) (sz : α → ℕ) (cap : ℕ)

/-- A row has a code larger than the cap. -/
def bigRow (r : List α) : Bool := r.any fun a ↦ decide (cap < sz a)

/-- The pivots of the elimination of `n` columns, or `none` as soon as a code exceeds the cap
(untrusted). Every column step works on codes within the cap, so the cost is bounded. -/
def elimAllB (n : ℕ) (rows : List (List α)) : Option (List (ℕ × List α)) :=
  ((List.range n).foldlM (fun st j ↦
    let st' := elimCol O nrm j st
    if st'.1.any (fun p ↦ bigRow sz cap p.2) || st'.2.any (bigRow sz cap) then none
    else some st') (([] : List (ℕ × List α)), rows)).map (·.1)

/-- `nullBasis` within the cap. -/
def nullBasisB (n : ℕ) (rows : List (List α)) : Option (List (List α)) :=
  (elimAllB O nrm sz cap n rows).map fun piv ↦
    (List.range n).filterMap fun f ↦
      if piv.any (·.1 == f) then none else
        some ((List.range n).map fun i ↦ if i = f then O.one else
          match piv.find? (·.1 == i) with
          | some p => O.neg (p.2.getD f O.zero)
          | none => O.zero)

/-- The rank of a list of rows of length `n`, within the cap (untrusted). -/
def rankD (n : ℕ) (rows : List (List α)) : Option ℕ :=
  (elimAllB O nrm sz cap n rows).map (·.length)

/-- The part of the search that does not depend on the round: a basis `nq` of the weights `w`
with `φ_w(T (2A (Xᵏ)′ − Xᵏ A′)) = 0` (`k ≤ g`), and for each the vector `(φ_w(2A Xᵏ))_{k<n}`. -/
def prepD (A T : GPoly α) (g n wl : ℕ) : Option (List (List α) × List (List α)) :=
  let pad := fun (p : List α) ↦ (List.range wl).map fun i ↦ nrm (p.getD i O.zero)
  (nullBasisB O nrm sz cap wl ((List.range (g + 1)).map fun k ↦ pad (eqQT O A T k))).map
    fun nq ↦ (nq, nq.map fun b ↦ (List.range n).map fun k ↦ nrm (phiC O b (eq0 O A k)))

/-- One round of prolongation: the steps found and the rows they produce; `none` when a code
exceeds the cap. The unknowns are the coordinates `nu` of `w` in the basis `nq` and the
combination `lam` of the rows, with the `n` equations `φ_w(2A Xᵏ) = ∑ lamᵢ rowᵢₖ`. -/
def roundD (A : GPoly α) (n wl : ℕ) (pq : List (List α) × List (List α))
    (st : List (StepD α) × List (List α)) : Option (List (StepD α) × List (List α)) :=
  let rows := st.2
  let d := pq.1.length
  let ρ := rows.length
  let eqs := (List.range n).map fun k ↦
    rows.map (fun r ↦ O.neg (r.getD k O.zero)) ++ pq.2.map (fun t ↦ t.getD k O.zero)
  (nullBasisB O nrm sz cap (ρ + d) eqs).bind fun nb ↦
    -- the rows are kept independent, so the rank of the rows found so far is their number
    nb.foldlM (fun acc v ↦
      -- with rows present, `lam = 0` gives a row of the first round again
      if !rows.isEmpty && (v.take ρ).all O.isZero then some acc else
      if n ≤ acc.2.length then some acc else
      let w := (List.range wl).map fun i ↦ nrm (comb O (v.drop ρ) pq.1 i)
      let r := (List.range n).map fun k ↦
        nrm (O.add (O.deriv (comb O (v.take ρ) rows k)) (phiC O w (eqS O A k)))
      if bigRow sz cap w || bigRow sz cap r then none else
      (rankD O nrm sz cap n (acc.2 ++ [r])).map fun k1 ↦
        if acc.2.length < k1 then (acc.1 ++ [(v.take ρ, w, r)], acc.2 ++ [r]) else acc) st

/-- The final combination, when the row `(1, c, c², …)` is in the span of the rows. -/
def finalD (n : ℕ) (c : α) (rows : List (List α)) : Option (List α) :=
  let ρ := rows.length
  let eqs := (List.range n).map fun k ↦
    rows.map (fun r ↦ r.getD k O.zero) ++ [O.neg (powC O c k)]
  (nullBasisB O nrm sz cap (ρ + 1) eqs).bind fun nb ↦
    (nb.find? fun v ↦ !O.isZero (v.getD ρ O.zero)).map fun v ↦ v.take ρ

/-- The rounds of the search. -/
def loopD (A : GPoly α) (n wl : ℕ) (pq : List (List α) × List (List α)) (c : α) :
    ℕ → List (StepD α) × List (List α) → Option (List (StepD α) × List α)
  | 0, _ => none
  | k + 1, st =>
    match roundD O nrm sz cap A n wl pq st with
    | none => none
    | some st' =>
      match finalD O nrm sz cap n c st'.2 with
      | some mu => some (st'.1, mu)
      | none => if st'.2.length = st.2.length then none else loopD A n wl pq c k st'

/-- **The search for the certificate** (untrusted; `pellDChk` checks it). Bounded: at most
`rounds` rounds, at most `maxw` weights (`3g + r + 1`, the number of columns of the linear
systems up to the number of rows found, itself at most `g + r`), and every code produced by the
eliminations of size at most `cap` for the measure `sz`; `none` when a bound is exceeded. -/
def pellDSearch (A : GPoly α) (g : ℕ) (ts : List α) (c : α) (rounds maxw : ℕ) :
    Option (List (StepD α) × List α) :=
  if maxw < 3 * g + ts.length + 1 then none else
  (prepD O nrm sz cap A (prodT O ts) g (g + ts.length) (3 * g + ts.length + 1)).bind fun pq ↦
    loopD O nrm sz cap A (g + ts.length) (3 * g + ts.length + 1) pq c rounds ([], [])

end Search

variable {O}
variable {K : Type*} [Field K] [Differential K] (M : CField α K O)

lemma toPoly_prodT (ts : List α) :
    GPoly.toPoly M (prodT O ts) = ((ts.map M.sem).map fun t ↦ X - C t).prod := by
  induction ts with
  | nil => simp [prodT, M.sem_one]
  | cons t ts ih =>
    simp only [prodT, GPoly.toPoly_mul, ih, GPoly.toPoly_cons, GPoly.toPoly_nil, M.sem_neg,
      M.sem_one, List.map_cons, List.prod_cons]
    simp only [C_neg, C_1]
    ring

variable [CharZero K]

lemma der_comb {P T : K[X]} {g n : ℕ} (lam : List α) (rows : List (List α))
    (h : ∀ r ∈ rows, Der P T g n fun k ↦ M.sem (r.getD k O.zero)) :
    Der P T g n fun k ↦ M.sem (comb O lam rows k) := by
  induction lam generalizing rows with
  | nil =>
    simp only [comb, M.sem_zero]
    exact Der.zero
  | cons l lam ih =>
    cases rows with
    | nil =>
      simp only [comb, M.sem_zero]
      exact Der.zero
    | cons r rows =>
      simp only [comb, M.sem_add, M.sem_mul]
      exact Der.add _ _ (Der.smul _ _ (h r List.mem_cons_self))
        (ih rows fun r' hr' ↦ h r' (List.mem_cons_of_mem _ hr'))

lemma der_stepD (A T : GPoly α) (g n : ℕ) (rows : List (List α))
    (s : StepD α) (r : List α)
    (h : ∀ r ∈ rows, Der (GPoly.toPoly M A) (GPoly.toPoly M T) g n
      fun k ↦ M.sem (r.getD k O.zero))
    (hs : stepD O A T g n rows s = some r) :
    Der (GPoly.toPoly M A) (GPoly.toPoly M T) g n fun k ↦ M.sem (r.getD k O.zero) := by
  unfold stepD at hs
  split_ifs at hs with hc
  simp only [Option.some.injEq] at hs
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨h0, hQ⟩, hr⟩ := hc
  have hC2 : (C ((2 : ℕ) : K) : K[X]) = 2 := by
    rw [Nat.cast_ofNat]; exact map_ofNat C 2
  have hd := Der.diff (fun k ↦ M.sem (comb O s.1 rows k)) (s.2.1.map M.sem)
    (der_comb M s.1 rows h)
    (fun k hk ↦ by
      have := (M.isZero_iff _).mp (h0 k hk)
      rw [M.sem_add, M.sem_neg, sem_phiC, eq0, GPoly.toPoly_mul, GPoly.toPoly_smul, toPoly_xpow,
        M.sem_natCast, hC2] at this
      linear_combination this)
    (fun k hk ↦ by
      have := (M.isZero_iff _).mp (hQ k hk)
      rw [sem_phiC, eqQT] at this
      simp only [GPoly.toPoly_mul, GPoly.toPoly_sub, GPoly.toPoly_smul, GPoly.toPoly_derivX,
        toPoly_xpow, M.sem_natCast, hC2] at this
      exact this)
  refine Der.congr _ _ hd fun k hk ↦ ?_
  have := (M.isZero_iff _).mp (hr k hk)
  rw [M.sem_add, M.sem_add, M.sem_neg, M.sem_deriv, sem_phiC, eqS, GPoly.toPoly_mul,
    toPoly_xpow, GPoly.toPoly_mapD, ← dC_eq_mapCoeffs, hs] at this
  linear_combination this

lemma der_runD (A T : GPoly α) (g n : ℕ) (steps : List (StepD α))
    (rows rows' : List (List α))
    (h : ∀ r ∈ rows, Der (GPoly.toPoly M A) (GPoly.toPoly M T) g n
      fun k ↦ M.sem (r.getD k O.zero))
    (hs : runD O A T g n steps rows = some rows') :
    ∀ r ∈ rows', Der (GPoly.toPoly M A) (GPoly.toPoly M T) g n
      fun k ↦ M.sem (r.getD k O.zero) := by
  induction steps generalizing rows with
  | nil =>
    simp only [runD, Option.some.injEq] at hs
    rw [← hs]
    exact h
  | cons s ss ih =>
    simp only [runD] at hs
    split at hs
    · cases hs
    · rename_i r hr
      refine ih (rows ++ [r]) (fun r' hr' ↦ ?_) hs
      rcases List.mem_append.mp hr' with h1 | h1
      · exact h r' h1
      · rw [List.mem_singleton.mp h1]
        exact der_stepD M A T g n rows s r h hr

/-- **A passed check is a certificate.** -/
theorem pellDChk_sound (A : GPoly α) (g : ℕ) (ts : List α) (c : α)
    (steps : List (StepD α)) (mu : List α)
    (h : pellDChk O A g ts c steps mu = true) :
    CertD (GPoly.toPoly M A) g (ts.map M.sem) (M.sem c) := by
  unfold pellDChk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hts, h⟩ := h
  split at h
  · cases h
  rename_i rows hrun
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at h hts
  obtain ⟨hν, hfin⟩ := h
  have hν' : M.sem (comb O mu rows 0) ≠ 0 := fun h0' ↦ by
    rw [(M.isZero_iff _).mpr h0'] at hν
    exact Bool.noConfusion hν
  have hrows := der_runD M A (prodT O ts) g (g + ts.length) steps [] rows
    (fun r hr ↦ absurd hr List.not_mem_nil) hrun
  refine ⟨fun t ht ↦ ?_, fun k ↦ M.sem (comb O mu rows k), M.sem (comb O mu rows 0), hν', ?_,
    fun k hk ↦ ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    rw [← M.sem_deriv]
    exact (M.isZero_iff _).mp (hts t' ht')
  · rw [List.length_map, ← toPoly_prodT]
    exact der_comb M mu rows hrows
  · rw [List.length_map] at hk
    have := (M.isZero_iff _).mp (hfin k hk)
    rw [M.sem_add, M.sem_neg, M.sem_mul, sem_powC] at this
    linear_combination this

end PellManin
