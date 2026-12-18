import RischTragerBronstein.Algebraic.SuperPrincipal

/-!
# Faster columns for the principality test (`supPrincipalC`)

a164's profile of the `--ref` timeouts: one call of `supPrincipalC` over a number field of degree
6–8 spends its time building the columns `colsN`, mostly in the branch jets `branchCN` (Newton's
iteration recomputes `Vⁿ` at every step: `O(n ℓ³)` field multiplications for a jet of order `ℓ`)
and in the products `(X + α)ᵃ Vⁱ` (`O(ℓ²)` per monomial `xᵃ yⁱ`).

* `powSer`: the coefficients of `g^{a/n}` by Miller's recurrence (`O(ℓ · deg g)`), **untrusted**;
  `odeOK` checks a candidate `U` by the linear equation `n g U′ = a g′ U` below `X^{ℓ−1}`
  (`O(ℓ · deg g)`), and `ode_uniq`/`pow_jet` show that a checked candidate with the right constant
  term satisfies `Uⁿ ≡ gᵃ` modulo `X^ℓ`.
* `branchCNF`: the branch jet `g^{1/n}` by `powSer`, checked, else `branchCN`; by the uniqueness of
  branch jets (`branchN_unique`) and the length of `branchCN` the two agree (`branchCNF_eq`).
* `powsFast`: the truncated powers `Vⁱ`, `i < n`, as `g^{i/n}` by `powSer`, each checked, else
  `truncPows` (`agreeL_powsFast`, again by `branchN_unique`).
* `rowsAux`: the truncated products `(X + α)ᵃ Vⁱ` row by row, each row from the previous one by
  one multiplication by `X + α` (`O(ℓ)` per entry).
* `colsNH_eq : colsNH = colsN`, and `@[csimp] supPrincipalC_eq_H` makes `supPrincipalCH` the
  compiled code of `supPrincipalC`. No statement changes.
-/

open Polynomial CPoly

set_option linter.unusedSectionVars false

namespace Sup

section Fast

variable {F : Type*} [Field F] [DecidableEq F]

lemma length_addC : ∀ (p q : CPoly F), (add p q).length = max p.length q.length
  | [], q => by simp [add]
  | a :: p, [] => by simp [add]
  | a :: p, b :: q => by
    simp only [add, List.length_cons, length_addC p q]
    omega

lemma length_branchCN (f : CPoly F) (n : ℕ) (α β : F) :
    ∀ k, (branchCN f n α β k).length = k + 1
  | 0 => rfl
  | k + 1 => by
    rw [branchCN, branchStepN, sub, neg, smul, length_addC, List.length_map,
      length_branchCN f n α β k, CPoly.monomial, List.length_append, List.length_replicate,
      List.length_singleton]
    omega

/-- **Miller's recurrence** for the coefficients `0, …, k` of `g^{a/n}` with constant term `c`:
`n k g₀ uₖ = ∑_{j ≥ 1} ((a + n) j − n k) gⱼ uₖ₋ⱼ` (untrusted: the callers check the result). -/
def powSer (g : CPoly F) (n a : ℕ) (c : F) (k : ℕ) : CPoly F := Id.run do
  let ga := g.toArray
  let g0i := (ga.getD 0 0)⁻¹
  let mut u : Array F := #[c]
  for kk in [1:k + 1] do
    let mut s : F := 0
    for j in [1:min kk (ga.size - 1) + 1] do
      let w : ℤ := ((a + n) * j : ℕ) - ((n * kk : ℕ) : ℤ)
      s := s + (w : F) * (ga.getD j 0 * u.getD (kk - j) 0)
    u := u.push ((((1 : ℚ) / ((n * kk : ℕ) : ℚ) : ℚ) : F) * (s * g0i))
  return u.toList

/-- The check of a candidate `U ≈ g^{a/n}`: `n g U′ − a g′ U ≡ 0` below `X^{ℓ−1}` (`g` is short, so
this costs `O(ℓ deg g)`), and `1, …, ℓ − 1` nonzero in `F`. -/
def odeOK (g : CPoly F) (n a : ℕ) (U : CPoly F) (ℓ : ℕ) : Bool :=
  let r := sub (smul (n : F) (mul g (deriv U))) (smul (a : F) (mul (deriv g) U))
  (List.range (ℓ - 1)).all (fun t ↦ decide (r.getD t 0 = 0)) &&
    (List.range ℓ).all (fun k ↦ decide (k = 0 ∨ (k : F) ≠ 0))

/-- The branch jet: Miller's candidate if it passes the check, else Newton's iteration. -/
def branchCNF (f : CPoly F) (n : ℕ) (α β : F) (k : ℕ) : CPoly F :=
  let g := Jac.truncC (k + 1) (Jac.taylorC α f)
  let V := powSer g n 1 β k
  if 0 < n ∧ (n : F) * β ^ (n - 1) ≠ 0 ∧ β ^ n = g.getD 0 0 ∧ g.getD 0 0 ≠ 0 ∧
      V.length = k + 1 ∧ V.getD 0 0 = β ∧ odeOK g n 1 V (k + 1) = true then V
  else branchCN f n α β k

/-- **A first-order linear equation determines a jet**: if `g(0) ≠ 0`, `D(0) = 0`,
`X^m ∣ g D′ − c g′ D` and `1, …, m` are nonzero in `F`, then `X^{m+1} ∣ D`. -/
theorem ode_uniq (g D : F[X]) (c : F) (hg0 : g.coeff 0 ≠ 0) (hD0 : D.coeff 0 = 0) :
    ∀ m : ℕ, (∀ k : ℕ, 1 ≤ k → k ≤ m → (k : F) ≠ 0) →
      X ^ m ∣ g * derivative D - C c * derivative g * D → X ^ (m + 1) ∣ D
  | 0, _, _ => by rw [zero_add, pow_one, X_dvd_iff]; exact hD0
  | m + 1, hk, h => by
    have ih := ode_uniq g D c hg0 hD0 m (fun k h1 h2 ↦ hk k h1 (by omega))
      ((pow_dvd_pow X (by omega)).trans h)
    obtain ⟨E, hE⟩ := ih
    have hd : g * derivative D - C c * derivative g * D =
        X ^ m * (C ((m + 1 : ℕ) : F) * g * E + X * (g * derivative E - C c * derivative g * E)) := by
      rw [hE, derivative_mul, derivative_X_pow]
      simp only [map_natCast]
      push_cast
      ring
    rw [hd, pow_succ] at h
    have h2 : X ∣ C ((m + 1 : ℕ) : F) * g * E + X * (g * derivative E - C c * derivative g * E) :=
      (mul_dvd_mul_iff_left (pow_ne_zero m X_ne_zero)).mp h
    rw [X_dvd_iff, coeff_add, coeff_X_mul_zero, add_zero, mul_assoc, coeff_C_mul,
      mul_coeff_zero] at h2
    have hm : ((m + 1 : ℕ) : F) ≠ 0 := hk (m + 1) (by omega) le_rfl
    have hE0 : E.coeff 0 = 0 := by
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 hm
      · exact (mul_eq_zero.mp h3).resolve_left hg0
    obtain ⟨E', hE'⟩ := X_dvd_iff.mpr hE0
    exact ⟨E', by rw [hE, hE']; ring⟩

lemma odeOK_spec {g : CPoly F} {n a : ℕ} {U : CPoly F} {ℓ : ℕ} (h : odeOK g n a U ℓ = true) :
    (∀ k : ℕ, 1 ≤ k → k < ℓ → (k : F) ≠ 0) ∧
      X ^ (ℓ - 1) ∣ C (n : F) * (toPoly g * derivative (toPoly U)) -
        C (a : F) * (derivative (toPoly g) * toPoly U) := by
  simp only [odeOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun k hk1 hk2 ↦ (h2 k hk2).resolve_left (by omega), ?_⟩
  rw [X_pow_dvd_iff]
  intro t ht
  have := h1 t ht
  rw [← coeff_toPoly] at this
  simpa [toPoly_sub, toPoly_smul, toPoly_mul, toPoly_deriv] using this

/-- **The checked candidate is a jet of `g^{a/n}`**: `X^ℓ ∣ Uⁿ − gᵃ`. -/
theorem pow_jet {g : CPoly F} {n a : ℕ} {U : CPoly F} {ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ)
    (hg0 : g.getD 0 0 ≠ 0) (hc : U.getD 0 0 ^ n = g.getD 0 0 ^ a) (h : odeOK g n a U ℓ = true) :
    X ^ ℓ ∣ toPoly U ^ n - toPoly g ^ a := by
  obtain ⟨hk, hd⟩ := odeOK_spec h
  set G := toPoly g
  set W := toPoly U
  have hG0 : G.coeff 0 ≠ 0 := by rw [coeff_toPoly]; exact hg0
  have hD0 : (W ^ n - G ^ a).coeff 0 = 0 := by
    rw [coeff_sub, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_pow, eval_pow,
      ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_toPoly, coeff_toPoly, hc,
      sub_self]
  have key : G * derivative (W ^ n - G ^ a) - C (a : F) * derivative G * (W ^ n - G ^ a) =
      W ^ (n - 1) * (C (n : F) * (G * derivative W) - C (a : F) * (derivative G * W)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      simp only [derivative_sub, derivative_pow, Nat.cast_zero, map_zero, zero_mul, pow_zero,
        derivative_one, sub_zero, Nat.add_sub_cancel]
      ring
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      simp only [derivative_sub, derivative_pow, Nat.add_sub_cancel]
      ring
  have := ode_uniq G (W ^ n - G ^ a) (a : F) hG0 hD0 (ℓ - 1)
    (fun k h1 h2 ↦ hk k h1 (by omega)) (by rw [key]; exact dvd_mul_of_dvd_right hd _)
  rwa [Nat.sub_add_cancel hℓ] at this

lemma list_eq_of_coeff {p q : CPoly F} (hl : p.length = q.length)
    (h : ∀ t < p.length, (toPoly p).coeff t = (toPoly q).coeff t) : p = q := by
  apply List.ext_getElem hl
  intro t h1 h2
  have := h t h1
  rw [coeff_toPoly, coeff_toPoly, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  exact this

/-- Truncating `g` below `X^ℓ` changes it by a multiple of `X^ℓ`. -/
lemma dvd_truncC_sub (ℓ : ℕ) (p : CPoly F) : X ^ ℓ ∣ toPoly (Jac.truncC ℓ p) - toPoly p := by
  rw [X_pow_dvd_iff]
  intro t ht
  rw [coeff_sub, Jac.coeff_truncC]; simp [ht]

lemma getD_truncC_zero (ℓ : ℕ) (hℓ : 0 < ℓ) (p : CPoly F) :
    (Jac.truncC ℓ p).getD 0 0 = p.getD 0 0 := by
  rw [← coeff_toPoly, ← coeff_toPoly, Jac.coeff_truncC]; simp [hℓ]

theorem branchCNF_eq (f : CPoly F) (n : ℕ) (α β : F) (k : ℕ) :
    branchCNF f n α β k = branchCN f n α β k := by
  unfold branchCNF
  simp only []
  split_ifs with h
  · obtain ⟨hn, hu, hβ, hg0, hlen, h0, hchk⟩ := h
    set g := Jac.truncC (k + 1) (Jac.taylorC α f) with hg
    set V := powSer g n 1 β k with hVdef
    have hgP : toPoly (Jac.taylorC α f) = (toPoly f).comp (X + C α) := Jac.toPoly_taylorC α f
    have hf : β ^ n = (toPoly f).eval α := by
      rw [hβ, hg, getD_truncC_zero _ (Nat.succ_pos k), ← coeff_toPoly, hgP,
        coeff_zero_eq_eval_zero, eval_comp]
      simp
    have hB := branchCN_spec f n hn α β hu hf k
    have hV : IsBranchN (toPoly f) n α β (k + 1) (toPoly V) := by
      refine ⟨by rw [coeff_toPoly]; exact h0, ?_⟩
      have hj := pow_jet (a := 1) hn (Nat.succ_pos k) hg0 (by rw [h0, pow_one, hβ]) hchk
      rw [pow_one] at hj
      have := dvd_add hj (dvd_truncC_sub (k + 1) (Jac.taylorC α f))
      rwa [sub_add_sub_cancel, hgP] at this
    have hd := branchN_unique hn (isUnit_iff_ne_zero.mpr hu) hV hB
    rw [X_pow_dvd_iff] at hd
    symm
    refine list_eq_of_coeff (by rw [hlen, length_branchCN]) fun t ht ↦ ?_
    rw [length_branchCN] at ht
    have := hd t ht
    rw [coeff_sub, sub_eq_zero] at this
    exact this.symm
  · rfl

/-- `(X + α) w`. -/
def mulXa (α : F) (w : CPoly F) : CPoly F := add (smul α w) (0 :: w)

lemma toPoly_mulXa (α : F) (w : CPoly F) : toPoly (mulXa α w) = (X + C α) * toPoly w := by
  simp [mulXa, toPoly_cons]; ring

/-- Rows `a = 0, 1, …`: each from the previous one by `w ↦ (X + α) w` truncated. -/
def rowsAux (ℓ : ℕ) (α : F) : ℕ → List (CPoly F) → List (List (CPoly F))
  | 0, r => [r]
  | m + 1, r => r :: rowsAux ℓ α m (r.map fun w ↦ Jac.truncC ℓ (mulXa α w))

/-- `rowsAux` with an accumulator (no deep recursion for many rows). -/
def rowsAuxTR (ℓ : ℕ) (α : F) : ℕ → List (CPoly F) → List (List (CPoly F)) →
    List (List (CPoly F))
  | 0, r, acc => (r :: acc).reverse
  | m + 1, r, acc => rowsAuxTR ℓ α m (r.map fun w ↦ Jac.truncC ℓ (mulXa α w)) (r :: acc)

lemma rowsAuxTR_eq (ℓ : ℕ) (α : F) :
    ∀ (m : ℕ) (r : List (CPoly F)) (acc : List (List (CPoly F))),
      rowsAuxTR ℓ α m r acc = acc.reverse ++ rowsAux ℓ α m r
  | 0, r, acc => by simp [rowsAuxTR, rowsAux]
  | m + 1, r, acc => by
    rw [rowsAuxTR, rowsAuxTR_eq ℓ α m, rowsAux]
    simp

/-- `rowsAux` by `rowsAuxTR`. -/
def rowsAuxTR' (ℓ : ℕ) (α : F) (m : ℕ) (r : List (CPoly F)) : List (List (CPoly F)) :=
  rowsAuxTR ℓ α m r []

@[csimp] theorem rowsAux_eq_TR : @rowsAux = @rowsAuxTR' := by
  funext F _ ℓ α m r
  classical
  rw [rowsAuxTR', rowsAuxTR_eq]
  simp

lemma agreeL_truncC (ℓ : ℕ) (p : CPoly F) : AgreeL ℓ (toPoly (Jac.truncC ℓ p)) (toPoly p) := by
  intro t ht
  rw [Jac.coeff_truncC]; simp [ht]

lemma rowsAux_spec (ℓ : ℕ) (α : F) (n : ℕ) (S : ℕ → F[X]) :
    ∀ (m : ℕ) (r : List (CPoly F)) (a : ℕ), a ≤ m → r.length = n →
      (∀ i < n, AgreeL ℓ (toPoly (r.getD i [])) (S i)) →
      ((rowsAux ℓ α m r).getD a []).length = n ∧
      ∀ i < n, AgreeL ℓ (toPoly (((rowsAux ℓ α m r).getD a []).getD i [])) ((X + C α) ^ a * S i)
  | 0, r, a, ha, hl, hr => by
    obtain rfl : a = 0 := by omega
    refine ⟨by simpa [rowsAux] using hl, fun i hi ↦ ?_⟩
    simpa [rowsAux] using hr i hi
  | m + 1, r, 0, _, hl, hr => by
    refine ⟨by simpa [rowsAux] using hl, fun i hi ↦ ?_⟩
    simpa [rowsAux] using hr i hi
  | m + 1, r, a + 1, ha, hl, hr => by
    have hl' : (r.map fun w ↦ Jac.truncC ℓ (mulXa α w)).length = n := by simpa using hl
    have hr' : ∀ i < n, AgreeL ℓ
        (toPoly ((r.map fun w ↦ Jac.truncC ℓ (mulXa α w)).getD i [])) ((X + C α) * S i) := by
      intro i hi
      have hir : i < r.length := by omega
      rw [List.getD_eq_getElem _ _ (by simpa using hir), List.getElem_map]
      refine (agreeL_truncC ℓ _).trans ?_
      rw [toPoly_mulXa, ← List.getD_eq_getElem _ [] hir]
      exact (AgreeL.refl ℓ (X + C α)).mul (hr i hi)
    have := rowsAux_spec ℓ α n (fun i ↦ (X + C α) * S i) m _ a (by omega) hl' hr'
    refine ⟨by simpa [rowsAux] using this.1, fun i hi ↦ ?_⟩
    have h2 := this.2 i hi
    simp only [rowsAux, List.getD_cons_succ]
    rw [pow_succ, mul_assoc]
    exact h2

/-- The truncated powers `Vⁱ mod X^ℓ`, `i < n`, of the branch `V`: Miller's recurrence for
`g^{i/n}` (`g` the Taylor expansion of `f` at `α`), each checked by `odeOK`, else `truncPows`. -/
def powsFast (f : CPoly F) (n : ℕ) (α β : F) (V : CPoly F) (ℓ : ℕ) : List (CPoly F) :=
  let g := Jac.truncC ℓ (Jac.taylorC α f)
  (List.range n).map fun i ↦
    let P := powSer g n i (β ^ i) (ℓ - 1)
    if 0 < ℓ ∧ 0 < n ∧ (n : F) * β ^ (n - 1) ≠ 0 ∧ β ^ n = g.getD 0 0 ∧ g.getD 0 0 ≠ 0 ∧
        P.getD 0 0 = β ^ i ∧ odeOK g n i P ℓ = true then Jac.truncC ℓ P
    else Jac.truncC ℓ ((truncPows ℓ V n).getD i [])

lemma length_truncPowsAux (ℓ : ℕ) (g : CPoly F) : ∀ m cur, (truncPowsAux ℓ g m cur).length = m
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, cur => by
    simp only [truncPowsAux, List.length_cons, length_truncPowsAux ℓ g (m + 1)]

lemma agreeL_powsFast (f : CPoly F) (n : ℕ) (α β : F) (ℓ i : ℕ) (hi : i < n) :
    AgreeL ℓ (toPoly ((powsFast f n α β (branchCNF f n α β ℓ) ℓ).getD i []))
      (toPoly (branchCNF f n α β ℓ) ^ i) := by
  unfold powsFast
  simp only []
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  split_ifs with h
  · obtain ⟨hℓ, hn, hu, hβ, hg0, h0, hchk⟩ := h
    refine (agreeL_truncC ℓ _).trans ?_
    set g := Jac.truncC ℓ (Jac.taylorC α f) with hg
    set P := powSer g n i (β ^ i) (ℓ - 1)
    set V := branchCNF f n α β ℓ
    have hgP : toPoly (Jac.taylorC α f) = (toPoly f).comp (X + C α) := Jac.toPoly_taylorC α f
    have hf : β ^ n = (toPoly f).eval α := by
      rw [hβ, hg, getD_truncC_zero _ hℓ, ← coeff_toPoly, hgP, coeff_zero_eq_eval_zero, eval_comp]
      simp
    have hB := branchCN_spec f n hn α β hu hf ℓ
    rw [← branchCNF_eq] at hB
    -- `Pⁿ ≡ gⁱ` and `(Vⁱ)ⁿ ≡ gⁱ` below `X^ℓ`
    have hP := pow_jet hn hℓ hg0 (by rw [h0, ← pow_mul, mul_comm, pow_mul, hβ]) hchk
    have hgg : X ^ ℓ ∣ toPoly g ^ i - toPoly (Jac.taylorC α f) ^ i :=
      (dvd_truncC_sub ℓ (Jac.taylorC α f)).trans (sub_dvd_pow_sub_pow _ _ i)
    have hVn : X ^ ℓ ∣ (toPoly V ^ i) ^ n - toPoly g ^ i := by
      have h1 : X ^ ℓ ∣ (toPoly V ^ i) ^ n - toPoly (Jac.taylorC α f) ^ i := by
        rw [← pow_mul, mul_comm, pow_mul, hgP]
        exact (pow_dvd_pow X (Nat.le_succ ℓ)).trans (hB.2.trans (sub_dvd_pow_sub_pow _ _ i))
      have := dvd_sub h1 hgg
      rwa [sub_sub_sub_cancel_right] at this
    have hPV : X ^ ℓ ∣ toPoly P ^ n - (toPoly V ^ i) ^ n := by
      have := dvd_sub hP hVn
      rwa [sub_sub_sub_cancel_right] at this
    -- uniqueness of `n`-th roots with the same constant term
    have hβ0 : (n : F) * (β ^ i) ^ (n - 1) ≠ 0 := by
      have hn0 : (n : F) ≠ 0 := left_ne_zero_of_mul hu
      refine mul_ne_zero hn0 ?_
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · rw [show n - 1 = 0 by omega, pow_zero]; exact one_ne_zero
      · have hb : β ≠ 0 := by
          intro hb0
          rw [hb0, zero_pow (by omega), mul_zero] at hu
          exact hu rfl
        exact pow_ne_zero _ (pow_ne_zero _ hb)
    have hU1 : IsBranchN ((toPoly V ^ i) ^ n) n 0 (β ^ i) ℓ (toPoly P) := by
      refine ⟨by rw [coeff_toPoly]; exact h0, ?_⟩
      simpa using hPV
    have hU2 : IsBranchN ((toPoly V ^ i) ^ n) n 0 (β ^ i) ℓ (toPoly V ^ i) := by
      refine ⟨by rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hB.1], ?_⟩
      simp
    have hd := branchN_unique hn (isUnit_iff_ne_zero.mpr hβ0) hU1 hU2
    intro t ht
    rw [X_pow_dvd_iff] at hd
    have := hd t ht
    rwa [coeff_sub, sub_eq_zero] at this
  · refine (agreeL_truncC ℓ _).trans ?_
    exact agreeL_truncPows ℓ _ n i hi

/-- The table of one point: rows `a ≤ A`, entries `i < n`. -/
def tabPt (f : CPoly F) (n : ℕ) (α β : F) (ℓ A : ℕ) : List (List (CPoly F)) :=
  rowsAux ℓ α A (powsFast f n α β (branchCNF f n α β ℓ) ℓ)

/-- The column of `xᵃ yⁱ` from the tables. -/
def colNH (Γ : List (F × F × ℕ)) (T : List (List (List (CPoly F)))) (ai : ℕ × ℕ) : CPoly F :=
  (List.zipWith (fun q Tq ↦ Jac.truncC q.2.2 ((Tq.getD ai.1 []).getD ai.2 [])) Γ T).flatten

/-- The columns, fast. -/
def colsNH (f : CPoly F) (n d : ℕ) (Γ : List (F × F × ℕ)) (M : ℕ) : List (CPoly F) :=
  let T := Γ.map fun q ↦ tabPt f n q.1 q.2.1 q.2.2 (M / n)
  (basisN n d M).map (colNH Γ T)

lemma tabPt_spec (f : CPoly F) (n : ℕ) (α β : F) (ℓ A a i : ℕ) (ha : a ≤ A) (hi : i < n) :
    AgreeL ℓ (toPoly (((tabPt f n α β ℓ A).getD a []).getD i []))
      ((X + C α) ^ a * toPoly (branchCNF f n α β ℓ) ^ i) := by
  have hl : (powsFast f n α β (branchCNF f n α β ℓ) ℓ).length = n := by
    simp [powsFast]
  exact (rowsAux_spec ℓ α n (fun i ↦ toPoly (branchCNF f n α β ℓ) ^ i) A _ a ha hl
    (fun i hi ↦ agreeL_powsFast f n α β ℓ i hi)).2 i hi

theorem colsNH_eq (f : CPoly F) (n d : ℕ) (Γ : List (F × F × ℕ)) (M : ℕ) :
    colsNH f n d Γ M = colsN f n d Γ M := by
  unfold colsNH colsN
  simp only []
  refine List.map_congr_left fun ai hai ↦ ?_
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [basisN] at hai
    · exact h
  obtain ⟨hi, hle⟩ := (mem_basisN n d M ai.1 ai.2 hn).mp hai
  have ha : ai.1 ≤ M / n := by
    rw [Nat.le_div_iff_mul_le hn]
    have : ai.1 * n = n * ai.1 := Nat.mul_comm _ _
    omega
  unfold colNH colN branchesN
  rw [List.zipWith_map_right, List.zipWith_map_right, List.zipWith_self, List.zipWith_self]
  congr 1
  refine List.map_congr_left fun q _ ↦ ?_
  apply truncC_eq_of_agreeL
  rw [toPoly_mul, Jac.toPoly_taylorC, toPoly_monomial, map_one, one_mul, X_pow_comp,
    toPoly_powC, ← branchCNF_eq]
  exact tabPt_spec f n q.1 q.2.1 q.2.2 (M / n) ai.1 ai.2 ha hi

/-- `supPrincipalC` with the fast columns. -/
def supPrincipalCH (f : CPoly F) (n d : ℕ) (Γ : List (F × F × ℕ)) (M : ℕ) :
    Option (ℕ × List F) :=
  nullSearch (colsNH f n d Γ M)

@[csimp] theorem supPrincipalC_eq_H : @supPrincipalC = @supPrincipalCH := by
  funext F _ _ f n d Γ M
  unfold supPrincipalC supPrincipalCH
  rw [colsNH_eq]

end Fast

end Sup
