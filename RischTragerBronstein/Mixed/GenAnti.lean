import RischTragerBronstein.Mixed.KumRootSum
import RischTragerBronstein.Computable.CFracVia

/-!
# A generic certified antiderivative check

`ME`: field expressions over `ℚ` in atoms `g 0, g 1, …`. Given **any** computable model
`M : CField α L O` of a differential field `L` and codes `atom i` of the atoms
(`M.sem (atom i) = g i`), an antiderivative candidate

  `v + ∑ cᵢ log uᵢ + ∑ₖ mₖ ∑_{sₖ(a)=0} rₖ(a)/sₖ′(a) · log(Uₖ − a)`

(`cᵢ`, `mₖ` constants of the tower) for `e` is checked by computing in `α`: the derivative is taken by `O.deriv` (correct by
`M.sem_deriv`) and compared with `e` by `O.isZero` (correct by `M.isZero_iff`); the same test
gives `uᵢ ≠ 0` and `sₖ(Uₖ) ≠ 0`.

`gCheck_spec`, `gCheck_elementary`: if the check passes, the value of `e` is the derivative of
the candidate, hence `∫ e` is elementary. Nothing is assumed on the tower: a model is all that
is needed, so the same theorem serves `ℚ(x)(tan(x/2))`, `ℚ(x)(exp)`, primitives, and their
towers (the models are built from `CField.monomialVia`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace GenAnti

open CPoly Curves.MT.Front

/-- Field expressions over `ℚ` in atoms. -/
inductive ME where
  | atom (i : ℕ)
  | cst (q : ℚ)
  | add (a b : ME)
  | mul (a b : ME)
  | neg (a : ME)
  | inv (a : ME)
  deriving DecidableEq, Repr, Inhabited

universe u

variable {α : Type*} {L : Type u} [Field L] [Differential L] [CharZero L]

/-- The value of an expression. -/
noncomputable def ME.ev (g : ℕ → L) : ME → L
  | .atom i => g i
  | .cst q => (q : L)
  | .add a b => a.ev g + b.ev g
  | .mul a b => a.ev g * b.ev g
  | .neg a => -a.ev g
  | .inv a => (a.ev g)⁻¹

/-- The code of a rational number. -/
def ratCode (O : COps α) (q : ℚ) : α :=
  let a := O.mul (O.natCast q.num.natAbs) (O.inv (O.natCast q.den))
  if q.num < 0 then O.neg a else a

lemma sem_ratCode {O : COps α} (M : CField α L O) (q : ℚ) : M.sem (ratCode O q) = (q : L) := by
  unfold ratCode
  have hq : (q : L) = (q.num : L) / (q.den : L) := Rat.cast_def q
  simp only
  split_ifs with h
  · have h1 : ((q.num.natAbs : ℕ) : L) = -(q.num : L) := by
      have h2 : ((q.num.natAbs : ℕ) : ℤ) = -q.num := by omega
      have := congrArg (fun z : ℤ ↦ (z : L)) h2
      simpa using this
    rw [M.sem_neg, M.sem_mul, M.sem_inv, M.sem_natCast, M.sem_natCast, hq, h1, ← div_eq_mul_inv,
      neg_div, neg_neg]
  · have h1 : ((q.num.natAbs : ℕ) : L) = (q.num : L) := by
      have h2 : ((q.num.natAbs : ℕ) : ℤ) = q.num := by omega
      have := congrArg (fun z : ℤ ↦ (z : L)) h2
      simpa using this
    rw [M.sem_mul, M.sem_inv, M.sem_natCast, M.sem_natCast, hq, h1, ← div_eq_mul_inv]

/-- The code of an expression. -/
def ME.comp (O : COps α) (atom : ℕ → α) : ME → α
  | .atom i => atom i
  | .cst q => ratCode O q
  | .add a b => O.add (a.comp O atom) (b.comp O atom)
  | .mul a b => O.mul (a.comp O atom) (b.comp O atom)
  | .neg a => O.neg (a.comp O atom)
  | .inv a => O.inv (a.comp O atom)

lemma sem_comp {O : COps α} (M : CField α L O) (atom : ℕ → α) (g : ℕ → L)
    (hatom : ∀ i, M.sem (atom i) = g i) : ∀ e : ME, M.sem (e.comp O atom) = e.ev g
  | .atom i => hatom i
  | .cst q => sem_ratCode M q
  | .add a b => by
    simp only [ME.comp, ME.ev, M.sem_add, sem_comp M atom g hatom a, sem_comp M atom g hatom b]
  | .mul a b => by
    simp only [ME.comp, ME.ev, M.sem_mul, sem_comp M atom g hatom a, sem_comp M atom g hatom b]
  | .neg a => by simp only [ME.comp, ME.ev, M.sem_neg, sem_comp M atom g hatom a]
  | .inv a => by simp only [ME.comp, ME.ev, M.sem_inv, sem_comp M atom g hatom a]

/-- A polynomial over `ℚ` at an expression (Horner). -/
def ME.polyAt (U : ME) : CPoly ℚ → ME
  | [] => .cst 0
  | c :: cs => .add (.cst c) (.mul U (ME.polyAt U cs))

lemma ev_polyAt (g : ℕ → L) (U : ME) : ∀ q : CPoly ℚ,
    (ME.polyAt U q).ev g = aeval (U.ev g) (toPoly q)
  | [] => by simp [ME.polyAt, ME.ev]
  | c :: cs => by
    simp only [ME.polyAt, ME.ev, ev_polyAt g U cs, toPoly_cons, map_add, map_mul, aeval_C,
      aeval_X, eq_ratCast]

/-- A candidate `v + ∑ cᵢ log uᵢ + ∑ₖ mₖ ∑_{sₖ(a)=0} rₖ(a)/sₖ′(a) · log(Uₖ − a)`: the `cᵢ`, `mₖ`
are expressions whose derivative is checked to be zero (rational numbers, or constants of the
tower such as `1/log 2`). -/
structure GAnti where
  v : ME
  logs : List (ME × ME)
  rs : List (ME × CPoly ℚ × CPoly ℚ × ME)
  deriving Inhabited

/-- The code of the derivative of the candidate. -/
def GAnti.dcode (O : COps α) (atom : ℕ → α) (A : GAnti) : α :=
  A.rs.foldr (fun t acc ↦
    O.add (O.mul (t.1.comp O atom) (O.mul (O.deriv (t.2.2.2.comp O atom))
      (O.mul ((ME.polyAt t.2.2.2 t.2.1).comp O atom)
        (O.inv ((ME.polyAt t.2.2.2 t.2.2.1).comp O atom))))) acc)
    (A.logs.foldr (fun cu acc ↦
      O.add (O.mul (cu.1.comp O atom)
        (O.mul (O.deriv (cu.2.comp O atom)) (O.inv (cu.2.comp O atom)))) acc)
      (O.deriv (A.v.comp O atom)))

/-- **The check.** -/
def gCheck (O : COps α) (atom : ℕ → α) (A : GAnti) (e : ME) : Bool :=
  (A.logs.all fun cu ↦ O.isZero (O.deriv (cu.1.comp O atom)) && !O.isZero (cu.2.comp O atom)) &&
    (A.rs.all fun t ↦ O.isZero (O.deriv (t.1.comp O atom)) && squarefreeCheck t.2.2.1 &&
      decide ((trim t.2.1).length < (trim t.2.2.1).length) &&
      !O.isZero ((ME.polyAt t.2.2.2 t.2.2.1).comp O atom)) &&
    O.isZero (O.add (A.dcode O atom) (O.neg (e.comp O atom)))

/-- The value of the derivative code. -/
lemma sem_dcode {O : COps α} (M : CField α L O) (atom : ℕ → α) (g : ℕ → L)
    (hatom : ∀ i, M.sem (atom i) = g i) (A : GAnti) :
    M.sem (A.dcode O atom) = (A.v.ev g)′ +
      (A.logs.map fun cu ↦ cu.1.ev g * logDeriv (cu.2.ev g)).sum +
      (A.rs.map fun t ↦ t.1.ev g * ((t.2.2.2.ev g)′ *
        (aeval (t.2.2.2.ev g) (toPoly t.2.1) / aeval (t.2.2.2.ev g) (toPoly t.2.2.1)))).sum := by
  have hc := sem_comp M atom g hatom
  unfold GAnti.dcode
  have hlogs : ∀ l : List (ME × ME), M.sem (l.foldr (fun cu acc ↦
      O.add (O.mul (cu.1.comp O atom)
        (O.mul (O.deriv (cu.2.comp O atom)) (O.inv (cu.2.comp O atom)))) acc)
      (O.deriv (A.v.comp O atom))) = (A.v.ev g)′ +
      (l.map fun cu ↦ cu.1.ev g * logDeriv (cu.2.ev g)).sum := by
    intro l
    induction l with
    | nil => simp [M.sem_deriv, hc]
    | cons cu l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, M.sem_add, M.sem_mul, M.sem_inv,
        M.sem_deriv, hc, ih, logDeriv, div_eq_mul_inv]
      ring
  generalize A.rs = rs
  induction rs with
  | nil => simp [hlogs]
  | cons t rs ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, M.sem_add, M.sem_mul, M.sem_inv,
      M.sem_deriv, hc, ev_polyAt, ih, div_eq_mul_inv]
    ring

/-- **A candidate that passes the check is an antiderivative.** -/
theorem gCheck_spec {O : COps α} (M : CField α L O) (atom : ℕ → α) (g : ℕ → L)
    (hatom : ∀ i, M.sem (atom i) = g i) (A : GAnti) (e : ME)
    (h : gCheck O atom A e = true) :
    e.ev g = (A.v.ev g)′ +
        (A.logs.map fun cu ↦ cu.1.ev g * logDeriv (cu.2.ev g)).sum +
        (A.rs.map fun t ↦ t.1.ev g * ((t.2.2.2.ev g)′ *
          (aeval (t.2.2.2.ev g) (toPoly t.2.1) /
            aeval (t.2.2.2.ev g) (toPoly t.2.2.1)))).sum ∧
      (∀ cu ∈ A.logs, (cu.1.ev g)′ = 0 ∧ cu.2.ev g ≠ 0) ∧
      ∀ t ∈ A.rs, (t.1.ev g)′ = 0 ∧ Squarefree (toPoly t.2.2.1) ∧
        (toPoly t.2.1).degree < (toPoly t.2.2.1).degree ∧
        aeval (t.2.2.2.ev g) (toPoly t.2.2.1) ≠ 0 := by
  have hc := sem_comp M atom g hatom
  simp only [gCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    at h
  obtain ⟨⟨hlogs, hrs⟩, hz⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have := (M.isZero_iff _).mp hz
    rw [M.sem_add, M.sem_neg, hc, ← sub_eq_add_neg, sub_eq_zero] at this
    rw [← this, sem_dcode M atom g hatom A]
  · intro cu hcu
    obtain ⟨hcz, hnz⟩ := hlogs cu hcu
    refine ⟨?_, fun h0 ↦ ?_⟩
    · have := (M.isZero_iff _).mp hcz
      rwa [M.sem_deriv, hc] at this
    · rw [(M.isZero_iff _).mpr (by rw [hc]; exact h0)] at hnz
      cases hnz
  · intro t ht
    obtain ⟨⟨⟨hmz, hsq⟩, hdeg⟩, hnz⟩ := hrs t ht
    refine ⟨?_, squarefreeCheck_sound hsq, degree_lt_of_trim hdeg, fun h0 ↦ ?_⟩
    · have := (M.isZero_iff _).mp hmz
      rwa [M.sem_deriv, hc] at this
    · rw [(M.isZero_iff _).mpr (by rw [hc, ev_polyAt]; exact h0)] at hnz
      cases hnz

/-- **A checked candidate proves that the integral is elementary.** -/
theorem gCheck_elementary {O : COps α} (M : CField α L O) (atom : ℕ → α) (g : ℕ → L)
    (hatom : ∀ i, M.sem (atom i) = g i) (A : GAnti) (e : ME)
    (h : gCheck O atom A e = true) : HasElementaryIntegral (e.ev g) := by
  obtain ⟨hval, hne, hrs⟩ := gCheck_spec M atom g hatom A e h
  rw [hval]
  refine HasElementaryIntegral.add ?_ ?_
  · have := hasElementaryIntegral_of_liouville_form (A.v.ev g)
      (A.logs.map fun cu ↦ (cu.1.ev g, cu.2.ev g)) (by
        intro q hq
        obtain ⟨cu, hcu, rfl⟩ := List.mem_map.mp hq
        exact hne cu hcu)
    rw [List.map_map] at this
    exact this
  · generalize A.rs = rs at hrs
    induction rs with
    | nil => simpa using hasElementaryIntegral_of_deriv (0 : L)
    | cons t rs ih =>
      rw [List.map_cons, List.sum_cons]
      obtain ⟨hm, hsq, hdeg, hnz⟩ := hrs t List.mem_cons_self
      exact HasElementaryIntegral.add
        ((hasElementaryIntegral_rootSum (toPoly t.2.1) (toPoly t.2.2.1) hsq hdeg _ hnz).const_mul
          _ hm)
        (ih fun t' ht' ↦ hrs t' (List.mem_cons_of_mem _ ht'))

end GenAnti
