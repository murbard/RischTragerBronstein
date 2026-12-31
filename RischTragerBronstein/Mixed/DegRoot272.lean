import RischTragerBronstein.Mixed.Degenerate260

/-!
# Expressions without a model: zero by the relations of the radicals (a272)

`Uni.Deg.zero` (a260) takes every node as an indeterminate: `√2 · √2 − 2` and `I · I + 1`
(`I = root(−1, 2)`) are not zero polynomials in their atoms, and `1/(I² + 1)` passed the proved
test. A realization of the nodes (`Uni.Realizes`, its first clause) satisfies
`ρ(root(b, n))ⁿ = val b`; this file reduces the normal form by these relations:

* `red r n q p`: in every monomial of `p`, each `n` copies of the atom `r` are replaced by the
  polynomial `q` (`ev_red`: the value is unchanged when `(val r)ⁿ = ev q`);
* `zeroIn e a`: the normal form of `a`, reduced (twice) by the relations of all the root nodes
  `root(b, n)`, `n ≥ 2`, of `e` whose radicand has a normal form, is the zero polynomial.
  `zeroIn_val : (∀ n b, 2 ≤ n → root n b ∈ e.nodes → ρ (root n b) ^ n = val x ρ b) →
  zeroIn e a = true → val x ρ a = 0`;
* `logZeroR_no_model`, `atanBadR_no_model : … → ¬ Realizes x ρ e`, and
  `invZeroR_spec : Realizes x ρ e → invZeroR e = true → ∃ a, inv a ∈ subs e ∧ val x ρ a = 0 ∧
  val x ρ (inv a) = 0` (the value of `e` in every realization uses `0⁻¹ = 0`).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad

namespace Deg

/-- `qʲ`. -/
def powP (q : Pol) : ℕ → Pol
  | 0 => [(1, [])]
  | j + 1 => mul (powP q j) q

/-- The monomial `c · m` with each `n` copies of the atom `r` replaced by `q` (`n ≥ 2`). -/
def redM (r : UE) (n : ℕ) (q : Pol) (c : ℚ) (m : Mon) : Pol :=
  if n < 2 ∨ m.count r < n then [(c, m)]
  else mulM c (List.replicate (m.count r % n) r ++ m.filter (fun s ↦ decide (s ≠ r)))
    (powP q (m.count r / n))

/-- `redM` on every monomial. -/
def red (r : UE) (n : ℕ) (q : Pol) (p : Pol) : Pol :=
  p.foldr (fun t acc ↦ add (redM r n q t.1 t.2) acc) []

/-- The relations of the root nodes of `e`: `(root(b, n), n, pol b)`. -/
def rootRed (e : UE) : List (UE × ℕ × Pol) :=
  e.nodes.filterMap fun s ↦
    match s with
    | .root n b => if 2 ≤ n then (pol b).map fun q ↦ (UE.root n b, n, q) else none
    | _ => none

/-- All the reductions, in turn. -/
def redAll (rs : List (UE × ℕ × Pol)) (p : Pol) : Pol :=
  rs.foldl (fun p t ↦ red t.1 t.2.1 t.2.2 p) p

/-- **The zero test with the relations of the radicals of `e`.** -/
def zeroIn (e a : UE) : Bool :=
  match pol a with
  | none => false
  | some p => isZ (redAll (rootRed e) (redAll (rootRed e) p))

/-- Some node `log a` of `e` has an argument that is zero by `zeroIn`. -/
def logZeroR (e : UE) : Bool :=
  e.nodes.any fun s ↦ match s with
    | .log a => zeroIn e a
    | _ => false

/-- Some node `atan a` of `e` has `1 + a·a` zero by `zeroIn`. -/
def atanBadR (e : UE) : Bool :=
  e.nodes.any fun s ↦ match s with
    | .atan a => zeroIn e (.add (.cst 1) (.mul a a))
    | _ => false

/-- Some subterm `inv a` of `e` has `a` zero by `zeroIn`. -/
def invZeroR (e : UE) : Bool :=
  (subs e).any fun s ↦ match s with
    | .inv a => zeroIn e a
    | _ => false

section Sem

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

lemma evM_cons (a : UE) (m : Mon) : evM x ρ (a :: m) = UE.val x ρ a * evM x ρ m := by
  simp [evM]

lemma evM_replicate (r : UE) (i : ℕ) : evM x ρ (List.replicate i r) = UE.val x ρ r ^ i := by
  simp [evM]

lemma evM_count (r : UE) (m : Mon) :
    evM x ρ m = UE.val x ρ r ^ m.count r * evM x ρ (m.filter fun s ↦ decide (s ≠ r)) := by
  induction m with
  | nil => simp [evM]
  | cons a m ih =>
    by_cases h : a = r
    · subst h
      have h1 : (a :: m).count a = m.count a + 1 := by simp
      have h2 : (a :: m).filter (fun s ↦ decide (s ≠ a)) = m.filter (fun s ↦ decide (s ≠ a)) := by
        simp
      rw [h1, h2, evM_cons, ih, pow_succ]
      ring
    · have h1 : (a :: m).count r = m.count r := by
        simp [h]
      have h2 : (a :: m).filter (fun s ↦ decide (s ≠ r)) =
          a :: m.filter (fun s ↦ decide (s ≠ r)) := by
        simp [h]
      rw [h1, h2, evM_cons, evM_cons, ih]
      ring

variable [CharZero E]

lemma ev_powP (q : Pol) (j : ℕ) : ev x ρ (powP q j) = ev x ρ q ^ j := by
  induction j with
  | zero => simp [powP, ev, evM]
  | succ j ih => rw [powP, ev_mul, ih, pow_succ]

lemma ev_redM (r : UE) (n : ℕ) (q : Pol) (c : ℚ) (m : Mon)
    (hq : UE.val x ρ r ^ n = ev x ρ q) : ev x ρ (redM r n q c m) = (c : E) * evM x ρ m := by
  unfold redM
  split
  · simp [ev]
  · rw [ev_mulM, evM_append, evM_replicate, ev_powP, ← hq]
    conv_rhs => rw [evM_count x ρ r m]
    have h : UE.val x ρ r ^ m.count r =
        (UE.val x ρ r ^ n) ^ (m.count r / n) * UE.val x ρ r ^ (m.count r % n) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [h]
    ring

lemma ev_red (r : UE) (n : ℕ) (q : Pol) (p : Pol) (hq : UE.val x ρ r ^ n = ev x ρ q) :
    ev x ρ (red r n q p) = ev x ρ p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have h1 : red r n q (t :: p) = add (redM r n q t.1 t.2) (red r n q p) := rfl
    rw [h1, ev_add, ev_redM x ρ r n q t.1 t.2 hq, ih, ev_cons]

lemma ev_redAll (rs : List (UE × ℕ × Pol))
    (h : ∀ t ∈ rs, UE.val x ρ t.1 ^ t.2.1 = ev x ρ t.2.2) (p : Pol) :
    ev x ρ (redAll rs p) = ev x ρ p := by
  induction rs generalizing p with
  | nil => rfl
  | cons t rs ih =>
    have h1 : redAll (t :: rs) p = redAll rs (red t.1 t.2.1 t.2.2 p) := rfl
    rw [h1, ih (fun s hs ↦ h s (List.mem_cons_of_mem _ hs)),
      ev_red x ρ t.1 t.2.1 t.2.2 p (h t List.mem_cons_self)]

lemma rootRed_ok (e : UE)
    (hroot : ∀ n b, 2 ≤ n → UE.root n b ∈ e.nodes → ρ (.root n b) ^ n = UE.val x ρ b) :
    ∀ t ∈ rootRed e, UE.val x ρ t.1 ^ t.2.1 = ev x ρ t.2.2 := by
  intro t ht
  obtain ⟨s, hs, hst⟩ := List.mem_filterMap.mp ht
  cases s with
  | root n b =>
    by_cases hn : 2 ≤ n
    · simp only [hn, ite_true] at hst
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hst
      change ρ (.root n b) ^ n = ev x ρ q
      rw [← pol_val x ρ b q hq]
      exact hroot n b hn hs
    · simp [hn] at hst
  | _ => cases hst

/-- **The zero test with the relations of the radicals is sound**: for an assignment `ρ` whose
values at the root nodes of index `n ≥ 2` of `e` are roots (`ρ(root(b, n))ⁿ = val b`, the
first clause of `Realizes`), an expression accepted by `zeroIn e` has the value `0`. -/
theorem zeroIn_val (e a : UE)
    (hroot : ∀ n b, 2 ≤ n → UE.root n b ∈ e.nodes → ρ (.root n b) ^ n = UE.val x ρ b)
    (h : zeroIn e a = true) : UE.val x ρ a = 0 := by
  unfold zeroIn at h
  cases hp : pol a with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    rw [pol_val x ρ a p hp, ← ev_redAll x ρ _ (rootRed_ok x ρ e hroot) p,
      ← ev_redAll x ρ _ (rootRed_ok x ρ e hroot) _]
    exact ev_isZ x ρ _ h

end Sem

section Diff

variable {E : Type*} [Field E] [CharZero E] [Differential E]

/-- **A logarithm of an expression that is zero by the relations of the radicals has no
model** (`log(√2 · √2 − 2)`, `log(I² + 1)`). -/
theorem logZeroR_no_model (x : E) (ρ : UE → E) (e : UE) (h : logZeroR e = true) :
    ¬ UE.Realizes x ρ e := by
  intro hR
  obtain ⟨s, hs, hz⟩ := List.any_eq_true.mp h
  cases s with
  | log a => exact (hR.2.2.1 a hs).2 (zeroIn_val x ρ e a (fun n b _ ↦ hR.1 n b) hz)
  | _ => cases hz

/-- **An arctangent `atan a` with `1 + a²` zero by the relations of the radicals has no model**
(`atan(I)`). -/
theorem atanBadR_no_model (x : E) (ρ : UE → E) (e : UE) (h : atanBadR e = true) :
    ¬ UE.Realizes x ρ e := by
  intro hR
  obtain ⟨s, hs, hz⟩ := List.any_eq_true.mp h
  cases s with
  | atan a =>
    have h0 := zeroIn_val x ρ e _ (fun n b _ ↦ hR.1 n b) hz
    refine (hR.2.2.2.1 a hs).2 ?_
    rw [← h0]
    simp [UE.val, pow_two]
  | _ => cases hz

/-- **A division by an expression that is zero by the relations of the radicals**: in every
realization of `e` the value of that denominator is `0`, and the value of `e` is computed with
the convention `0⁻¹ = 0` of the field (`1/(I² + 1)`, `1/(√2 · √2 − 2)`). -/
theorem invZeroR_spec (x : E) (ρ : UE → E) (e : UE) (hR : UE.Realizes x ρ e)
    (h : invZeroR e = true) :
    ∃ a, UE.inv a ∈ subs e ∧ UE.val x ρ a = 0 ∧ UE.val x ρ (.inv a) = 0 := by
  obtain ⟨s, hs, hz⟩ := List.any_eq_true.mp h
  cases s with
  | inv a =>
    have h0 := zeroIn_val x ρ e a (fun n b _ ↦ hR.1 n b) hz
    exact ⟨a, hs, h0, by rw [UE.val, h0, inv_zero]⟩
  | _ => cases hz

end Diff

end Deg

end Uni
