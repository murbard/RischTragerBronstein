import RischTragerBronstein.Mixed.PellAdapter
import RischTragerBronstein.Computable.CField

/-!
# The algebraic Manin certificate, checked on codes

Over any computable model `M : CField α K O`:

* `PellManin.pellChk O A g c₁ ν₁ w`: the Boolean check of `PellManin.Cert` for the polynomial
  coded by `A`, the abscissa coded by `c₁`, the weights `w` and the value `ν₁`: `c₁′ = 0`
  (`isZero (deriv c₁)`), `ν₁ ≠ 0`, and the three families of equalities through `GPoly`
  arithmetic and `isZero`. **`pellChk_sound`**: a passed check gives
  `Cert (toPoly M A) g (M.sem c₁)`.
* `PellManin.pellSearch O nrm A g c₁`: the untrusted search for `(ν₁, w)`: a vector orthogonal to
  the `3g + 4` equation polynomials (Gaussian elimination with the operations of `O`, `nrm` a
  normalization of the codes), with `ν₁ = φ(δA) ≠ 0`.
-/

open Polynomial Differential

namespace PellManin

section Lin

variable {K : Type*} [Field K]

lemma phiW_nil (P : K[X]) : phiW ([] : List K) P = 0 := by simp [phiW_apply]

lemma phiW_cons (a : K) (w : List K) (b : K) (P : K[X]) :
    phiW (a :: w) (C b + X * P) = a * b + phiW w P := by
  rw [phiW_apply, phiW_apply, List.length_cons, Finset.sum_range_succ']
  simp [coeff_X_mul, add_comm]

end Lin

variable {α : Type*} (O : COps α)

/-- `∑ wᵢ pᵢ` on codes. -/
def phiC : List α → GPoly α → α
  | [], _ => O.zero
  | _ :: _, [] => O.zero
  | a :: w, b :: p => O.add (O.mul a b) (phiC w p)

/-- `Xᵏ`. -/
def xpow : ℕ → GPoly α
  | 0 => [O.one]
  | k + 1 => O.zero :: xpow k

/-- `cᵏ`. -/
def powC (c : α) : ℕ → α
  | 0 => O.one
  | k + 1 => O.mul c (powC c k)

/-- `2 A Xᵏ`. -/
def eq0 (A : GPoly α) (k : ℕ) : GPoly α :=
  GPoly.mul O (GPoly.smul O (O.natCast 2) A) (xpow O k)

/-- `X (X − c₁) (2 A (Xᵏ)′ − Xᵏ A′)`. -/
def eqQ (A : GPoly α) (c₁ : α) (k : ℕ) : GPoly α :=
  GPoly.mul O [O.zero, O.neg c₁, O.one]
    (GPoly.sub O (GPoly.mul O (GPoly.smul O (O.natCast 2) A) (GPoly.derivX O (xpow O k)))
      (GPoly.mul O (xpow O k) (GPoly.derivX O A)))

/-- `Xᵏ δA`. -/
def eqS (A : GPoly α) (k : ℕ) : GPoly α := GPoly.mul O (xpow O k) (GPoly.mapD O A)

/-- **The check of the algebraic Manin certificate on codes.** -/
def pellChk (A : GPoly α) (g : ℕ) (c₁ ν₁ : α) (w : List α) : Bool :=
  O.isZero (O.deriv c₁) && !O.isZero ν₁ &&
  (List.range (g + 2)).all (fun k ↦ O.isZero (phiC O w (eq0 O A k))) &&
  (List.range (g + 1)).all (fun k ↦ O.isZero (phiC O w (eqQ O A c₁ k))) &&
  (List.range (g + 2)).all (fun k ↦
    O.isZero (O.add (phiC O w (eqS O A k)) (O.neg (O.mul ν₁ (powC O c₁ k)))))

section Search

variable (nrm : α → α)

/-- One column of the elimination: pivots (column, normalized row) and the remaining rows. -/
def elimCol (j : ℕ) (st : List (ℕ × List α) × List (List α)) :
    List (ℕ × List α) × List (List α) :=
  match st.2.find? (fun r ↦ !O.isZero (r.getD j O.zero)) with
  | none => st
  | some r =>
    let r' := r.map fun a ↦ nrm (O.mul (O.inv (r.getD j O.zero)) a)
    let red := fun (x : List α) ↦
      (List.zip x r').map fun p ↦ nrm (O.add p.1 (O.mul (O.neg (x.getD j O.zero)) p.2))
    ((j, r') :: st.1.map (fun p ↦ (p.1, red p.2)), st.2.map red)

/-- A basis of the vectors of length `n` orthogonal to the rows (untrusted). -/
def nullBasis (n : ℕ) (rows : List (List α)) : List (List α) :=
  let piv := ((List.range n).foldl (fun st j ↦ elimCol O nrm j st) ([], rows)).1
  (List.range n).filterMap fun f ↦
    if piv.any (·.1 == f) then none else
      some ((List.range n).map fun i ↦ if i = f then O.one else
        match piv.find? (·.1 == i) with
        | some p => O.neg (p.2.getD f O.zero)
        | none => O.zero)

/-- **The search for the certificate** `(ν₁, w)` (untrusted; `pellChk` checks it). -/
def pellSearch (A : GPoly α) (g : ℕ) (c₁ : α) : Option (α × List α) :=
  let n := A.length + g + 3
  let dA := GPoly.mapD O A
  let rows := (List.range (g + 2)).map (eq0 O A) ++ (List.range (g + 1)).map (eqQ O A c₁) ++
    (List.range (g + 1)).map fun k ↦
      GPoly.sub O (eqS O A (k + 1)) (GPoly.smul O (powC O c₁ (k + 1)) dA)
  let pad := fun (p : List α) ↦ (List.range n).map fun i ↦ nrm (p.getD i O.zero)
  ((nullBasis O nrm n (rows.map pad)).map fun w ↦ (nrm (phiC O w dA), w)).find? fun p ↦
    !O.isZero p.1

end Search

variable {O}
variable {K : Type*} [Field K] [Differential K] (M : CField α K O)

lemma sem_phiC (w : List α) (p : GPoly α) :
    M.sem (phiC O w p) = phiW (w.map M.sem) (GPoly.toPoly M p) := by
  induction w generalizing p with
  | nil => simp [phiC, M.sem_zero, phiW_nil]
  | cons a w ih =>
    cases p with
    | nil => simp [phiC, M.sem_zero]
    | cons b p =>
      simp only [phiC, List.map_cons, GPoly.toPoly_cons, M.sem_add, M.sem_mul, ih, phiW_cons]

lemma toPoly_xpow (k : ℕ) : GPoly.toPoly M (xpow O k) = X ^ k := by
  induction k with
  | zero => simp [xpow, M.sem_one]
  | succ k ih => simp [xpow, M.sem_zero, ih, pow_succ']

lemma sem_powC (c : α) (k : ℕ) : M.sem (powC O c k) = M.sem c ^ k := by
  induction k with
  | zero => simp [powC, M.sem_one]
  | succ k ih => simp [powC, M.sem_mul, ih, pow_succ']

lemma dC_eq_mapCoeffs [CharZero K] (P : K[X]) : dC P = Differential.mapCoeffs P := by
  ext k
  rw [coeff_dC, Differential.coeff_mapCoeffs]

/-- **A passed check is a certificate.** -/
theorem pellChk_sound [CharZero K] (A : GPoly α) (g : ℕ) (c₁ ν₁ : α) (w : List α)
    (h : pellChk O A g c₁ ν₁ w = true) : Cert (GPoly.toPoly M A) g (M.sem c₁) := by
  simp only [pellChk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hc, hν⟩, h0⟩, hQ⟩, hS⟩ := h
  have hν' : M.sem ν₁ ≠ 0 := fun h0' ↦ by
    rw [(M.isZero_iff _).mpr h0'] at hν
    exact Bool.noConfusion hν
  have hC2 : (C ((2 : ℕ) : K) : K[X]) = 2 := by
    rw [Nat.cast_ofNat]; exact map_ofNat C 2
  refine ⟨by rw [← M.sem_deriv]; exact (M.isZero_iff _).mp hc, M.sem ν₁, w.map M.sem,
    hν', fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have := (M.isZero_iff _).mp (h0 k hk)
    rw [sem_phiC, eq0, GPoly.toPoly_mul, GPoly.toPoly_smul, toPoly_xpow, M.sem_natCast, hC2]
      at this
    exact this
  · have := (M.isZero_iff _).mp (hQ k hk)
    rw [sem_phiC, eqQ] at this
    simp only [GPoly.toPoly_mul, GPoly.toPoly_sub, GPoly.toPoly_smul, GPoly.toPoly_derivX,
      toPoly_xpow, GPoly.toPoly_cons, GPoly.toPoly_nil, M.sem_natCast, M.sem_zero, M.sem_neg,
      M.sem_one] at this
    have e : (C 0 + X * (C (-M.sem c₁) + X * (C 1 + X * 0))) *
        (C ((2 : ℕ) : K) * GPoly.toPoly M A * derivative (X ^ k) -
          X ^ k * derivative (GPoly.toPoly M A)) =
        (X - C (M.sem c₁)) * (X - C 0) * (2 * GPoly.toPoly M A * derivative (X ^ k) -
          X ^ k * derivative (GPoly.toPoly M A)) := by
      rw [hC2]
      simp only [C_0, C_neg, C_1]
      ring
    rw [e] at this
    exact this
  · have := (M.isZero_iff _).mp (hS k hk)
    rw [M.sem_add, M.sem_neg, M.sem_mul, sem_powC, sem_phiC, eqS, GPoly.toPoly_mul, toPoly_xpow,
      GPoly.toPoly_mapD, ← dC_eq_mapCoeffs] at this
    linear_combination this

end PellManin
