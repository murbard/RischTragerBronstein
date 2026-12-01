import RischTragerBronstein.Mixed.PellLin
import RischTragerBronstein.Mixed.PellDCheck
import RischTragerBronstein.Mixed.PellDConn

/-!
# The Manin certificate for a combination of points, checked on codes

Over any computable model `M : CField α K O`:

* `PellManin.pellLChk O A g ts cs νs steps mu`: the Boolean check of `PellManin.CertL` for the
  polynomial coded by `A`, the abscissae `ts`, and the row `a_k = ∑ᵢ νsᵢ csᵢᵏ`. The steps are
  those of `pellDChk` (`runD`); at the end `∑ muᵢ rowᵢ = (∑ᵢ νsᵢ csᵢᵏ)_k` (`sumZ`).
  **`pellLChk_sound`**: a passed check gives `CertL (toPoly M A) g (ts.map sem) a` with
  `a_k = sem (sumZ O cs νs k)`; `sem_sumZ_ofFn`: that value as a sum over `Fin r`.
* `PellManin.pellLSearchC` (untrusted): the closure of the rows under `∇` (the search by the
  connection of `PellDConn.lean`, run until every row has been differentiated), then a basis of
  the pairs `(mu, ν)` with `∑ muᵢ rowᵢ = ∑_q ν_q (1, c_q, c_q², …)`: the weights `ν` are solved
  together with the combination `mu`. Each pair is scaled to polynomial entries.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace PellManin

variable {α : Type*} (O : COps α)

/-- `∑ᵢ νsᵢ csᵢᵏ` (a missing weight is `0`). -/
def sumZ : List α → List α → ℕ → α
  | [], _, _ => O.zero
  | c :: cs, νs, k => O.add (O.mul (νs.headD O.zero) (powC O c k)) (sumZ cs νs.tail k)

/-- **The check of the Manin certificate for the row `(∑ᵢ νsᵢ csᵢᵏ)_k` on codes.** -/
def pellLChk (A : GPoly α) (g : ℕ) (ts cs νs : List α) (steps : List (StepD α))
    (mu : List α) : Bool :=
  ts.all (fun t ↦ O.isZero (O.deriv t)) &&
  match runD O A (prodT O ts) g (g + ts.length) steps [] with
  | none => false
  | some rows =>
    (List.range (g + ts.length)).all fun k ↦
      O.isZero (O.add (comb O mu rows k) (O.neg (sumZ O cs νs k)))

section Search

variable (nrm : α → α) (sz : α → ℕ) (cap : ℕ) (scl : List α → α)

/-- The closure under `∇`: every row is differentiated in turn. -/
def loopL (A : GPoly α) (n wl : ℕ) (cn : List (List α)) :
    ℕ → ℕ → List (StepD α) × List (List α) → Option (List (StepD α) × List (List α))
  | 0, _, st => some st
  | f + 1, i, st =>
    if st.2.length ≤ i then some st else
    (pushD O nrm sz cap n st (nablaD O nrm scl A n wl cn st.2 i)).bind fun st' ↦
      loopL A n wl cn f (i + 1) st'

/-- A basis of the pairs `(mu, ν)` with `∑ muᵢ rowᵢ = ∑_q ν_q (1, c_q, c_q², …)`, scaled. -/
def finalL (n : ℕ) (cs : List α) (rows : List (List α)) : Option (List (List α × List α)) :=
  let ρ := rows.length
  let eqs := (List.range n).map fun k ↦
    rows.map (fun r ↦ r.getD k O.zero) ++ cs.map fun c ↦ O.neg (powC O c k)
  (nullBasisB O nrm sz cap (ρ + cs.length) eqs).map fun nb ↦
    nb.map fun v ↦
      let f := scl v
      let v' := v.map fun x ↦ nrm (O.mul f x)
      (v'.take ρ, v'.drop ρ)

/-- **The search for the certificates of combinations** (untrusted; `pellLChk` checks each
result): the steps, and the pairs `(mu, ν)`. -/
def pellLSearchC (A : GPoly α) (g : ℕ) (ts cs : List α) :
    Option (List (StepD α) × List (List α × List α)) :=
  let n := g + ts.length
  let wl := 3 * g + ts.length + 1
  (connD O nrm sz cap A (prodT O ts) g n wl).bind fun wc ↦
    (wc.1.foldlM (fun st w0 ↦
      let w := w0.map fun x ↦ nrm (O.mul (scl w0) x)
      pushD O nrm sz cap n st
        ([], w, (List.range n).map fun k ↦ nrm (phiC O w (eqS O A k)))) ([], [])).bind fun st ↦
      (loopL O nrm sz cap scl A n wl wc.2 (n + 2) 0 st).bind fun st' ↦
        (finalL O nrm sz cap scl n cs st'.2).map fun sols ↦ (st'.1, sols)

end Search

variable {O}
variable {K : Type*} [Field K] [Differential K] (M : CField α K O)

lemma sem_sumZ_ofFn {r : ℕ} (c : Fin r → α) (νs : List α) (k : ℕ) :
    M.sem (sumZ O (List.ofFn c) νs k) =
      ∑ j : Fin r, M.sem (νs.getD j O.zero) * M.sem (c j) ^ k := by
  induction r generalizing νs with
  | zero => simp [sumZ, M.sem_zero]
  | succ r ih =>
    rw [List.ofFn_succ, sumZ, M.sem_add, M.sem_mul, sem_powC, ih, Fin.sum_univ_succ]
    cases νs with
    | nil => simp
    | cons ν νs => simp

variable [CharZero K]

/-- **A passed check is a certificate** for the row `a_k = sem (sumZ O cs νs k)`. -/
theorem pellLChk_sound (A : GPoly α) (g : ℕ) (ts cs νs : List α)
    (steps : List (StepD α)) (mu : List α)
    (h : pellLChk O A g ts cs νs steps mu = true) :
    ∃ a : ℕ → K, CertL (GPoly.toPoly M A) g (ts.map M.sem) a ∧
      ∀ k < g + ts.length, a k = M.sem (sumZ O cs νs k) := by
  unfold pellLChk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hts, h⟩ := h
  split at h
  · cases h
  rename_i rows hrun
  simp only [List.all_eq_true, List.mem_range] at h hts
  have hrows := der_runD M A (prodT O ts) g (g + ts.length) steps [] rows
    (fun r hr ↦ absurd hr List.not_mem_nil) hrun
  refine ⟨fun k ↦ M.sem (comb O mu rows k), ⟨fun t ht ↦ ?_, ?_⟩, fun k hk ↦ ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    rw [← M.sem_deriv]
    exact (M.isZero_iff _).mp (hts t' ht')
  · rw [List.length_map, ← toPoly_prodT]
    exact der_comb M mu rows hrows
  · have := (M.isZero_iff _).mp (h k hk)
    rw [M.sem_add, M.sem_neg] at this
    linear_combination this

end PellManin
