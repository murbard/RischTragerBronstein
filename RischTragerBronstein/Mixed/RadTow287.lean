import RischTragerBronstein.Mixed.RadRoot287

/-!
# The radicals of a tower have full degree: a recursive check (a287)

`HasFormalR` (a285) keeps, along the construction of the formal tower, one fact: a squarefree
polynomial over `ℚ` in a *fresh* atom has no `p`-th root. Here the fact kept is the soundness of
a recursive checker `nrC sh q a` over the shape `sh` of the tower (`Inv`):

  if `nrC sh q a = some nz` and the expressions of `nz` have non-zero values, then the value of
  `a` has no `q`-th root in the formal field.

The checker follows the tower downwards (`Mixed/RadRoot287.lean` has the field theory):

* over a transcendental generator `T` (`nrT`): an expression free of `T` is passed down; else it
  is written `N/D` with `N`, `D` polynomials in `T` whose coefficients are free of `T`
  (`meSplit`), and `P = N·D^(q−1)` has no `q`-th root when `q` does not divide its degree, or
  when its leading coefficient or one of the values `P(r)`, `r ∈ {0, ±1, ±2, ±3, 1/2}`, has
  none below (recursion);
* over a radical `Yᵖ = E` (`nrR`): an expression free of `Y` is passed down when `q` is prime
  to `p`, and as the pair `a`, `a·E` when `p = q = 2`; an expression `u + vY` (`p = 2`,
  `split2`) is replaced by its norm `u² − v²E`;
* at the bottom (`nrQ`): a rational number without `q`-th root (`ratNoRoot`).

`HasFormalN c g N`: a formal model whose field satisfies `N`; `HasFormalN.base`, `.mono`
(`.const`, `.exp`, `.log`, `.atan`, `.tan`), `.rad`; `inv_base`, `inv_mono`, `inv_rad`: the
invariant `Inv` along these steps.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false
set_option linter.flexible false

namespace GenAnti

namespace N287

open CPoly Curves.LT

/-! ### Expressions: atoms, constant folding -/

/-- Every atom of the expression passes the test. -/
def atomsAll (p : ℕ → Bool) : ME → Bool
  | .atom i => p i
  | .cst _ => true
  | .add a b => atomsAll p a && atomsAll p b
  | .mul a b => atomsAll p a && atomsAll p b
  | .neg a => atomsAll p a
  | .inv a => atomsAll p a

/-- No atom `k`. -/
def free (k : ℕ) (a : ME) : Bool := atomsAll (fun i ↦ decide (i ≠ k)) a

/-- **The value of an expression along a field homomorphism** that maps the values of its
atoms. -/
lemma ev_map {K K' : Type} [Field K] [Differential K] [CharZero K] [Field K'] [Differential K']
    [CharZero K'] (φ : K →+* K') (p : ℕ → Bool) (g : ℕ → K) (g' : ℕ → K')
    (hg : ∀ i, p i = true → g' i = φ (g i)) :
    ∀ a : ME, atomsAll p a = true → a.ev g' = φ (a.ev g)
  | .atom i, h => hg i h
  | .cst q, _ => by simp [ME.ev]
  | .add a b, h => by
    simp only [atomsAll, Bool.and_eq_true] at h
    simp only [ME.ev, map_add, ev_map φ p g g' hg a h.1, ev_map φ p g g' hg b h.2]
  | .mul a b, h => by
    simp only [atomsAll, Bool.and_eq_true] at h
    simp only [ME.ev, map_mul, ev_map φ p g g' hg a h.1, ev_map φ p g g' hg b h.2]
  | .neg a, h => by
    simp only [atomsAll] at h
    simp only [ME.ev, map_neg, ev_map φ p g g' hg a h]
  | .inv a, h => by
    simp only [atomsAll] at h
    simp only [ME.ev, map_inv₀, ev_map φ p g g' hg a h]

section Expr

variable {K : Type} [Field K] [Differential K] [CharZero K] (g : ℕ → K)

/-- A sum, constants folded. -/
def sAdd (a b : ME) : ME :=
  match a, b with
  | .cst x, .cst y => .cst (x + y)
  | _, _ => if a = .cst 0 then b else if b = .cst 0 then a else .add a b

lemma sAdd_ev (a b : ME) : (sAdd a b).ev g = a.ev g + b.ev g := by
  unfold sAdd
  split
  · simp [ME.ev]
  · split_ifs with h1 h2
    · rw [h1]
      simp [ME.ev]
    · rw [h2]
      simp [ME.ev]
    · rfl

/-- A product, constants folded. -/
def sMul (a b : ME) : ME :=
  match a, b with
  | .cst x, .cst y => .cst (x * y)
  | _, _ =>
    if a = .cst 0 then .cst 0 else if b = .cst 0 then .cst 0
    else if a = .cst 1 then b else if b = .cst 1 then a else .mul a b

lemma sMul_ev (a b : ME) : (sMul a b).ev g = a.ev g * b.ev g := by
  unfold sMul
  split
  · simp [ME.ev]
  · split_ifs with h1 h2 h3 h4
    · rw [h1]
      simp [ME.ev]
    · rw [h2]
      simp [ME.ev]
    · rw [h3]
      simp [ME.ev]
    · rw [h4]
      simp [ME.ev]
    · rfl

/-- The rational value of an expression without atoms. -/
def qval : ME → Option ℚ
  | .atom _ => none
  | .cst q => some q
  | .add a b => (qval a).bind fun x ↦ (qval b).map fun y ↦ x + y
  | .mul a b => (qval a).bind fun x ↦ (qval b).map fun y ↦ x * y
  | .neg a => (qval a).map fun x ↦ -x
  | .inv a => (qval a).map fun x ↦ x⁻¹

lemma qval_spec : ∀ (a : ME) (c : ℚ), qval a = some c → a.ev g = (c : K)
  | .atom _, _, h => by simp [qval] at h
  | .cst q, c, h => by
    simp only [qval, Option.some.injEq] at h
    subst h
    rfl
  | .add a b, c, h => by
    simp only [qval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp [ME.ev, qval_spec a x hx, qval_spec b y hy]
  | .mul a b, c, h => by
    simp only [qval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp [ME.ev, qval_spec a x hx, qval_spec b y hy]
  | .neg a, c, h => by
    simp only [qval, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp [ME.ev, qval_spec a x hx]
  | .inv a, c, h => by
    simp only [qval, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp [ME.ev, qval_spec a x hx]

/-! ### Polynomials with expressions as coefficients -/

/-- The polynomial of a list of coefficients (lowest first). -/
noncomputable def mpoly : List ME → K[X]
  | [] => 0
  | c :: P => C (c.ev g) + X * mpoly P

/-- Sum. -/
def padd : List ME → List ME → List ME
  | [], B => B
  | a :: A, [] => a :: A
  | a :: A, b :: B => sAdd a b :: padd A B

lemma mpoly_padd : ∀ A B : List ME, mpoly g (padd A B) = mpoly g A + mpoly g B
  | [], B => by simp [padd, mpoly]
  | a :: A, [] => by simp [padd, mpoly]
  | a :: A, b :: B => by
    simp only [padd, mpoly, sAdd_ev, mpoly_padd A B, C_add]
    ring

/-- Product by a coefficient. -/
def pscale (c : ME) : List ME → List ME
  | [] => []
  | b :: B => sMul c b :: pscale c B

lemma mpoly_pscale (c : ME) : ∀ B : List ME, mpoly g (pscale c B) = C (c.ev g) * mpoly g B
  | [] => by simp [pscale, mpoly]
  | b :: B => by
    simp only [pscale, mpoly, sMul_ev, mpoly_pscale c B, C_mul]
    ring

/-- Product. -/
def pmul : List ME → List ME → List ME
  | [], _ => []
  | a :: A, B => padd (pscale a B) (.cst 0 :: pmul A B)

lemma mpoly_pmul : ∀ A B : List ME, mpoly g (pmul A B) = mpoly g A * mpoly g B
  | [], B => by simp [pmul, mpoly]
  | a :: A, B => by
    simp only [pmul, mpoly_padd, mpoly_pscale, mpoly, mpoly_pmul A B, ME.ev, Rat.cast_zero,
      C_0, zero_add]
    ring

/-- Power. -/
def ppow (B : List ME) : ℕ → List ME
  | 0 => [.cst 1]
  | n + 1 => pmul B (ppow B n)

lemma mpoly_ppow (B : List ME) : ∀ n : ℕ, mpoly g (ppow B n) = mpoly g B ^ n
  | 0 => by simp [ppow, mpoly, ME.ev]
  | n + 1 => by rw [ppow, mpoly_pmul, mpoly_ppow B n, pow_succ']

/-- The trailing coefficients `0` removed. -/
def ptrim : List ME → List ME
  | [] => []
  | c :: P => if ptrim P = [] ∧ c = .cst 0 then [] else c :: ptrim P

lemma mpoly_ptrim : ∀ P : List ME, mpoly g (ptrim P) = mpoly g P
  | [] => rfl
  | c :: P => by
    unfold ptrim
    split_ifs with h
    · have := mpoly_ptrim P
      rw [h.1] at this
      rw [mpoly, mpoly, ← this, h.2]
      simp [mpoly, ME.ev]
    · rw [mpoly, mpoly, mpoly_ptrim P]

lemma ptrim_all (p : ME → Bool) : ∀ P : List ME, P.all p = true → (ptrim P).all p = true
  | [], _ => rfl
  | c :: P, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    unfold ptrim
    split_ifs
    · rfl
    · rw [List.all_cons, Bool.and_eq_true]
      exact ⟨h.1, ptrim_all p P h.2⟩

/-- The last coefficient. -/
def plast : List ME → ME
  | [] => .cst 0
  | [c] => c
  | _ :: c :: P => plast (c :: P)

lemma coeff_ge : ∀ (P : List ME) (i : ℕ), P.length ≤ i → (mpoly g P).coeff i = 0
  | [], _, _ => by simp [mpoly]
  | c :: P, 0, h => by simp at h
  | c :: P, i + 1, h => by
    rw [mpoly, coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
    exact coeff_ge P i (by simpa using h)

lemma coeff_last : ∀ P : List ME, (mpoly g P).coeff (P.length - 1) = (plast P).ev g
  | [] => by simp [mpoly, plast, ME.ev]
  | [c] => by simp [mpoly, plast]
  | c :: c' :: P => by
    have := coeff_last (c' :: P)
    rw [mpoly, plast]
    simp only [List.length_cons, Nat.add_sub_cancel] at this ⊢
    rw [coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
    exact this

lemma mpoly_last {P : List ME} (h : (plast P).ev g ≠ 0) :
    mpoly g P ≠ 0 ∧ (mpoly g P).natDegree = P.length - 1 ∧
      (mpoly g P).leadingCoeff = (plast P).ev g := by
  have h1 : (mpoly g P).coeff (P.length - 1) ≠ 0 := by rwa [coeff_last]
  have h2 : (mpoly g P).natDegree = P.length - 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ coeff_ge g P N (by omega)) h1
  refine ⟨fun h0 ↦ h1 (by rw [h0, coeff_zero]), h2, ?_⟩
  rw [leadingCoeff, h2, coeff_last]

/-- The value at a rational number. -/
def pevalAt (r : ℚ) : List ME → ME
  | [] => .cst 0
  | c :: P => sAdd c (sMul (.cst r) (pevalAt r P))

lemma pevalAt_ev (r : ℚ) : ∀ P : List ME, (pevalAt r P).ev g = (mpoly g P).eval (r : K)
  | [] => by simp [pevalAt, mpoly, ME.ev]
  | c :: P => by simp [pevalAt, mpoly, sAdd_ev, sMul_ev, ME.ev, pevalAt_ev r P]

lemma free_plast (k : ℕ) : ∀ P : List ME, P.all (free k) = true → free k (plast P) = true
  | [], _ => rfl
  | [c], h => by
    rw [plast]
    simpa using h
  | _ :: c :: P, h => by
    rw [plast]
    refine free_plast k (c :: P) ?_
    rw [List.all_cons, Bool.and_eq_true] at h
    exact h.2

/-! ### An expression as a quotient of polynomials in one atom -/

/-- `a = N/D` with `N`, `D` polynomials in the atom `k`; third component: the polynomials whose
inverse was taken on the way (they must be non-zero, as `D`). A subexpression free of `k` is a
coefficient. -/
def meSplit (k : ℕ) : ME → List ME × List ME × List (List ME)
  | .atom i => if i = k then ([.cst 0, .cst 1], [.cst 1], []) else ([.atom i], [.cst 1], [])
  | .cst q => ([.cst q], [.cst 1], [])
  | .add a b =>
    if free k (.add a b) then ([.add a b], [.cst 1], [])
    else
      let ra := meSplit k a
      let rb := meSplit k b
      (padd (pmul ra.1 rb.2.1) (pmul rb.1 ra.2.1), pmul ra.2.1 rb.2.1, ra.2.2 ++ rb.2.2)
  | .mul a b =>
    if free k (.mul a b) then ([.mul a b], [.cst 1], [])
    else
      let ra := meSplit k a
      let rb := meSplit k b
      (pmul ra.1 rb.1, pmul ra.2.1 rb.2.1, ra.2.2 ++ rb.2.2)
  | .neg a =>
    let ra := meSplit k a
    (pscale (.cst (-1)) ra.1, ra.2.1, ra.2.2)
  | .inv a =>
    if free k (.inv a) then ([.inv a], [.cst 1], [])
    else
      let ra := meSplit k a
      (ra.2.1, ra.1, ra.2.1 :: ra.2.2)

/-- **`a · D = N`** at the value of the atom, when `D` and the inverted polynomials are non-zero
there. -/
lemma meSplit_spec (k : ℕ) : ∀ a : ME,
    (∀ s ∈ (meSplit k a).2.2, (mpoly g s).eval (g k) ≠ 0) →
    (mpoly g (meSplit k a).2.1).eval (g k) ≠ 0 →
      a.ev g * (mpoly g (meSplit k a).2.1).eval (g k) = (mpoly g (meSplit k a).1).eval (g k)
  | .atom i, _, _ => by
    unfold meSplit
    split_ifs with h
    · subst h
      simp [mpoly, ME.ev]
    · simp [mpoly, ME.ev]
  | .cst q, _, _ => by simp [meSplit, mpoly, ME.ev]
  | .add a b, hs, hD => by
    unfold meSplit at hs hD ⊢
    split_ifs at hs hD ⊢ with h
    · simp [mpoly, ME.ev]
    · simp only [mpoly_pmul, mpoly_padd, eval_mul, eval_add, List.mem_append] at hs hD ⊢
      have ha := meSplit_spec k a (fun s h' ↦ hs s (Or.inl h')) (left_ne_zero_of_mul hD)
      have hb := meSplit_spec k b (fun s h' ↦ hs s (Or.inr h')) (right_ne_zero_of_mul hD)
      rw [← ha, ← hb, ME.ev]
      ring
  | .mul a b, hs, hD => by
    unfold meSplit at hs hD ⊢
    split_ifs at hs hD ⊢ with h
    · simp [mpoly, ME.ev]
    · simp only [mpoly_pmul, eval_mul, List.mem_append] at hs hD ⊢
      have ha := meSplit_spec k a (fun s h' ↦ hs s (Or.inl h')) (left_ne_zero_of_mul hD)
      have hb := meSplit_spec k b (fun s h' ↦ hs s (Or.inr h')) (right_ne_zero_of_mul hD)
      rw [← ha, ← hb, ME.ev]
      ring
  | .neg a, hs, hD => by
    unfold meSplit at hs hD ⊢
    simp only [mpoly_pscale, eval_mul, eval_C] at hs hD ⊢
    have ha := meSplit_spec k a hs hD
    rw [← ha]
    simp [ME.ev]
  | .inv a, hs, hD => by
    unfold meSplit at hs hD ⊢
    split_ifs at hs hD ⊢ with h
    · simp [mpoly, ME.ev]
    · simp only [List.mem_cons, forall_eq_or_imp] at hs hD ⊢
      have ha := meSplit_spec k a hs.2 hs.1
      rw [ME.ev]
      have h1 : a.ev g = (mpoly g (meSplit k a).1).eval (g k) /
          (mpoly g (meSplit k a).2.1).eval (g k) := by
        rw [← ha]
        field_simp [hs.1]
      rw [h1]
      field_simp [hs.1, hD]

/-- `a = u + vY` over a radical `Y² = E` (atom `k`). -/
def split2 (k : ℕ) (E : ME) : ME → ME × ME
  | .atom i => if i = k then (.cst 0, .cst 1) else (.atom i, .cst 0)
  | .cst q => (.cst q, .cst 0)
  | .add a b =>
    let ra := split2 k E a
    let rb := split2 k E b
    (sAdd ra.1 rb.1, sAdd ra.2 rb.2)
  | .mul a b =>
    let ra := split2 k E a
    let rb := split2 k E b
    (sAdd (sMul ra.1 rb.1) (sMul (sMul ra.2 rb.2) E), sAdd (sMul ra.1 rb.2) (sMul ra.2 rb.1))
  | .neg a =>
    let ra := split2 k E a
    (sMul (.cst (-1)) ra.1, sMul (.cst (-1)) ra.2)
  | .inv a =>
    let ra := split2 k E a
    if ra.2 = .cst 0 then (.inv ra.1, .cst 0)
    else
      (sMul ra.1 (.inv (sAdd (sMul ra.1 ra.1) (sMul (.cst (-1)) (sMul (sMul ra.2 ra.2) E)))),
        sMul (.cst (-1))
          (sMul ra.2 (.inv (sAdd (sMul ra.1 ra.1) (sMul (.cst (-1)) (sMul (sMul ra.2 ra.2) E))))))

end Expr

/-! ### The checker -/

/-- At the bottom: a rational number without `q`-th root. -/
def nrQ (q : ℕ) (a : ME) : Option (List ME) :=
  match qval a with
  | some c => if ratNoRoot q c then some [] else none
  | none => none

/-- The candidates below for a polynomial: its leading coefficient, some of its values. -/
def cands (P : List ME) : List ME :=
  [plast P, pevalAt 0 P, pevalAt 1 P, pevalAt (-1) P, pevalAt 2 P, pevalAt (-2) P, pevalAt 3 P,
    pevalAt (-3) P, pevalAt (1 / 2) P]

/-- Keep an answer whose conditions are free of the atom `k`. -/
def keepFree (k : ℕ) (r : Option (List ME)) : Option (List ME) :=
  r.bind fun nz ↦ if nz.all (free k) then some nz else none

lemma keepFree_some {k : ℕ} {r : Option (List ME)} {nz : List ME} (h : keepFree k r = some nz) :
    r = some nz ∧ nz.all (free k) = true := by
  unfold keepFree at h
  rcases r with _ | nz'
  · cases h
  · simp only [Option.bind_some] at h
    split_ifs at h with h1
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, h1⟩

/-- **Over a transcendental generator** (atom `k`), `low` the checker below. -/
def nrT (low : ℕ → ME → Option (List ME)) (k q : ℕ) (a : ME) : Option (List ME) :=
  if free k a then keepFree k (low q a)
  else
    let r := meSplit k a
    let P := ptrim (pmul r.1 (ppow r.2.1 (q - 1)))
    if (P.all (free k) && (r.2.1 :: r.2.2).all fun s ↦ s.all (free k)) = false then none
    else if ¬ q ∣ (P.length - 1) then some (plast P :: (r.2.1 :: r.2.2).map fun s ↦ plast (ptrim s))
    else (keepFree k ((cands P).findSome? (low q))).map fun nz ↦
      nz ++ (r.2.1 :: r.2.2).map fun s ↦ plast (ptrim s)

/-- `a = u + vY` for an expression of degree one in the atom `k`: a product or an inverse only
with the other factor free of `k`. -/
def lin1 (k : ℕ) : ME → Option (ME × ME)
  | .atom i => if i = k then some (.cst 0, .cst 1) else some (.atom i, .cst 0)
  | .cst q => some (.cst q, .cst 0)
  | .add a b =>
    (lin1 k a).bind fun ra ↦ (lin1 k b).map fun rb ↦ (sAdd ra.1 rb.1, sAdd ra.2 rb.2)
  | .mul a b =>
    if free k a then (lin1 k b).map fun rb ↦ (sMul a rb.1, sMul a rb.2)
    else if free k b then (lin1 k a).map fun ra ↦ (sMul ra.1 b, sMul ra.2 b)
    else none
  | .neg a => (lin1 k a).map fun ra ↦ (sMul (.cst (-1)) ra.1, sMul (.cst (-1)) ra.2)
  | .inv a => if free k a then some (.inv a, .cst 0) else none

/-- A power. -/
def mpw (a : ME) : ℕ → ME
  | 0 => .cst 1
  | n + 1 => sMul (mpw a n) a

/-- The norm `uᵖ − (−v)ᵖE` of `u + vY`, `Yᵖ = E`. -/
def normLin (p : ℕ) (u v E : ME) : ME :=
  sAdd (mpw u p) (sMul (.cst (-1)) (sMul (mpw (sMul (.cst (-1)) v) p) E))

/-- Over a radical `Yᵖ = E`, for an element `u` of the field below: `q` prime to `p`, or
`p = q = 2` and neither `u` nor `u·E` a square below. -/
def nrRcore (low : ℕ → ME → Option (List ME)) (p : ℕ) (E : ME) (q : ℕ) (u : ME) :
    Option (List ME) :=
  if Nat.Coprime p q then low q u
  else if p = 2 ∧ q = 2 then (low 2 u).bind fun n1 ↦ (low 2 (sMul u E)).map fun n2 ↦ n1 ++ n2
  else none

/-- **Over a radical** `Yᵖ = E` (atom `k`): an element of the field below by `nrRcore`; for
`p = 2` any element `u + vY` by its norm `u² − v²E`; for another `p` an expression of degree one
in `Y` (`lin1`) by its norm `uᵖ − (−v)ᵖE`, with `v ≠ 0` a side condition. -/
def nrR (low : ℕ → ME → Option (List ME)) (k p : ℕ) (E : ME) (q : ℕ) (a : ME) :
    Option (List ME) :=
  keepFree k
    (if free k a then nrRcore low p E q a
    else if p = 2 then
      (if (split2 k E a).2 = .cst 0 then nrRcore low p E q (split2 k E a).1
      else low q (sAdd (sMul (split2 k E a).1 (split2 k E a).1)
        (sMul (.cst (-1)) (sMul (sMul (split2 k E a).2 (split2 k E a).2) E))))
    else if 0 < p then
      (lin1 k a).bind fun r ↦ (low q (normLin p r.1 r.2 E)).map fun nz ↦ r.2 :: nz
    else none)

/-- The shape of a tower (head = the last generator): the atom, and for a radical its degree
and its radicand. -/
abbrev Sh := List (ℕ × Option (ℕ × ME))

/-- **The checker**: `some nz` when the value of `a` has no `q`-th root in the formal field of
a tower of shape `sh`, provided the expressions of `nz` have non-zero values. At the bottom
(`ℚ(x)`, every atom is `x`) the expression may contain the atom `0` only. -/
def nrC : Sh → ℕ → ME → Option (List ME)
  | [], q, a =>
    if atomsAll (fun i ↦ decide (i = 0)) a then
      (nrT nrQ 0 q a).bind fun nz ↦
        if nz.all (atomsAll fun i ↦ decide (i = 0)) then some nz else none
    else none
  | (k, none) :: sh, q, a => nrT (nrC sh) k q a
  | (k, some pE) :: sh, q, a => nrR (nrC sh) k pE.1 pE.2 q a

/-- **The invariant**: the checker is sound in the field `K` with the values `gK`. -/
def Inv (low : ℕ → ME → Option (List ME)) (K : Type) [Field K] [Differential K] [CharZero K]
    (gK : ℕ → K) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ (a : ME) (nz : List ME), low q a = some nz → (∀ c ∈ nz, c.ev gK ≠ 0) →
    NoRoot K q (a.ev gK)

section Steps

variable {K : Type} [Field K] [Differential K] [CharZero K]

lemma inv_Q [Differential ℚ] (g : ℕ → ℚ) : Inv nrQ ℚ g := by
  intro q _ a nz h _
  unfold nrQ at h
  split at h
  · next c hc =>
    split_ifs at h with h1
    rw [qval_spec g a c hc]
    exact ratNoRoot_spec h1
  · cases h

/-- A polynomial with coefficients free of `T`, at `T`. -/
lemma eval_free [Differential (RatFunc K)] (k : ℕ) (gK : ℕ → K) (g' : ℕ → RatFunc K)
    (hgk : g' k = RatFunc.X)
    (hev : ∀ c : ME, free k c = true → c.ev g' = algebraMap K (RatFunc K) (c.ev gK)) :
    ∀ P : List ME, P.all (free k) = true →
      (mpoly g' P).eval (g' k) = algebraMap K[X] (RatFunc K) (mpoly gK P)
  | [], _ => by simp [mpoly]
  | c :: P, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [mpoly, mpoly, eval_add, eval_mul, eval_C, eval_X, eval_free k gK g' hgk hev P h.2,
      map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, hev c h.1, hgk]
    rfl

/-- The quotient `N/D` in `K(T)`: it is enough that `N·D^(q−1)` has no `q`-th root. -/
lemma inv_mono_aux [Differential (RatFunc K)] (k : ℕ) (gK : ℕ → K) (g' : ℕ → RatFunc K)
    (hgk : g' k = RatFunc.X)
    (hev : ∀ c : ME, free k c = true → c.ev g' = algebraMap K (RatFunc K) (c.ev gK))
    {q : ℕ} (hq : 0 < q) {a : ME}
    (hfr : (ptrim (pmul (meSplit k a).1 (ppow (meSplit k a).2.1 (q - 1)))).all (free k) = true ∧
      (((meSplit k a).2.1 :: (meSplit k a).2.2).all fun s ↦ s.all (free k)) = true)
    (hdn : ∀ s ∈ (meSplit k a).2.1 :: (meSplit k a).2.2, (plast (ptrim s)).ev g' ≠ 0)
    (hP : NoRoot (RatFunc K) q (algebraMap K[X] (RatFunc K)
      (mpoly gK (ptrim (pmul (meSplit k a).1 (ppow (meSplit k a).2.1 (q - 1))))))) :
    NoRoot (RatFunc K) q (a.ev g') := by
  have hs : ∀ s ∈ (meSplit k a).2.1 :: (meSplit k a).2.2, (mpoly g' s).eval (g' k) ≠ 0 := by
    intro s hs
    have hsf : s.all (free k) = true := List.all_eq_true.mp hfr.2 s hs
    rw [eval_free k gK g' hgk hev s hsf]
    have h1 := hdn s hs
    rw [hev _ (free_plast k _ (ptrim_all _ s hsf))] at h1
    have h2 : (plast (ptrim s)).ev gK ≠ 0 := fun h0 ↦ h1 (by rw [h0, map_zero])
    intro h0
    refine (mpoly_last gK h2).1 ?_
    rw [mpoly_ptrim]
    exact RatFunc.algebraMap_injective K (by rw [h0, map_zero])
  have hD := hs _ List.mem_cons_self
  have key := meSplit_spec g' k a (fun s h' ↦ hs s (List.mem_cons_of_mem _ h')) hD
  have e1 : a.ev g' = (mpoly g' (meSplit k a).1).eval (g' k) /
      (mpoly g' (meSplit k a).2.1).eval (g' k) := by
    rw [← key]
    field_simp [hD]
  rw [e1]
  refine NoRoot.of_mul_pow hq hD ?_
  rw [← eval_free k gK g' hgk hev _ hfr.1, mpoly_ptrim, mpoly_pmul, mpoly_ppow, eval_mul,
    eval_pow] at hP
  exact hP

/-- **The invariant passes a transcendental generator.** -/
theorem inv_mono [Differential (RatFunc K)] {low : ℕ → ME → Option (List ME)} {gK : ℕ → K}
    (H : Inv low K gK) (k : ℕ) :
    Inv (nrT low k) (RatFunc K)
      (fun i ↦ if i = k then (RatFunc.X : RatFunc K) else algebraMap K (RatFunc K) (gK i)) := by
  intro q hq a nz h hnz
  have hev : ∀ c : ME, free k c = true →
      c.ev (fun i ↦ if i = k then (RatFunc.X : RatFunc K)
        else algebraMap K (RatFunc K) (gK i)) = algebraMap K (RatFunc K) (c.ev gK) :=
    fun c hc ↦ ev_map (algebraMap K (RatFunc K)) _ gK _ (fun i hi ↦ by
      rw [ite_eq_right (by simpa using hi)]) c hc
  have hlow : ∀ (c : ME) (nz0 : List ME), low q c = some nz0 → nz0.all (free k) = true →
      (∀ c' ∈ nz0, c' ∈ nz) → NoRoot K q (c.ev gK) := by
    intro c nz0 h1 h2 h3
    refine H q hq c nz0 h1 fun c' hc' h0 ↦ hnz c' (h3 c' hc') ?_
    rw [hev c' (List.all_eq_true.mp h2 c' hc'), h0, map_zero]
  unfold nrT at h
  split_ifs at h with hf
  · obtain ⟨h1, h2⟩ := keepFree_some h
    rw [hev a hf]
    exact (hlow a nz h1 h2 fun _ hc ↦ hc).ratFunc hq
  · dsimp only at h
    split_ifs at h with hfr hdeg
    · rw [Bool.not_eq_false, Bool.and_eq_true] at hfr
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨nz0, h0, rfl⟩ := h
      obtain ⟨h1, h2⟩ := keepFree_some h0
      obtain ⟨c, hc, hc'⟩ := List.exists_of_findSome?_eq_some h1
      have hnr := hlow c nz0 hc' h2 fun _ h' ↦ List.mem_append_left _ h'
      refine inv_mono_aux k gK _ (ite_eq_left rfl) hev hq hfr (fun s hs ↦ hnz _
        (List.mem_append_right _ (List.mem_map_of_mem (f := fun s ↦ plast (ptrim s)) hs))) ?_
      simp only [cands, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine noRoot_ratFunc_lead hq _ ?_
        rw [(mpoly_last gK (hnr.ne_zero hq)).2.2]
        exact hnr
      all_goals
        rw [pevalAt_ev] at hnr
        exact noRoot_ratFunc_eval hq _ _ hnr
    · -- the degree
      rw [Bool.not_eq_false, Bool.and_eq_true] at hfr
      simp only [Option.some.injEq] at h
      subst h
      exact inv_mono_aux k gK _ (ite_eq_left rfl) hev hq hfr (fun s hs ↦ hnz _
        (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun s ↦ plast (ptrim s)) hs))) (by
          have hl := hnz (plast _) List.mem_cons_self
          rw [hev _ (free_plast k _ hfr.1)] at hl
          have hl' : (plast (ptrim (pmul (meSplit k a).1
              (ppow (meSplit k a).2.1 (q - 1))))).ev gK ≠ 0 := fun h0 ↦ hl (by rw [h0, map_zero])
          refine noRoot_ratFunc_deg hq _ ?_
          rw [(mpoly_last gK hl').2.1]
          exact hdeg)

/-- **The bottom**: `ℚ(x)`, every atom is `x`. -/
theorem inv_base [Differential (RatFunc ℚ)] :
    Inv (nrC []) (RatFunc ℚ) (fun _ ↦ (RatFunc.X : RatFunc ℚ)) := by
  intro q hq a nz h hnz
  let _ : Differential ℚ := ⟨0⟩
  have hx : ∀ g2 : ℕ → RatFunc ℚ, g2 0 = RatFunc.X → ∀ c : ME,
      atomsAll (fun i ↦ decide (i = 0)) c = true →
        c.ev (fun _ ↦ (RatFunc.X : RatFunc ℚ)) = c.ev g2 :=
    fun g2 hg2 c hc ↦ ev_map (RingHom.id (RatFunc ℚ)) _ g2 _ (fun i hi ↦ by
      have h0 : i = 0 := by simpa using hi
      subst h0
      simp [hg2]) c hc
  have key : Inv (nrT nrQ 0) (RatFunc ℚ) _ := inv_mono (inv_Q fun _ ↦ (0 : ℚ)) 0
  rw [nrC] at h
  split_ifs at h with h0
  rcases h1 : nrT nrQ 0 q a with _ | nz'
  · rw [h1] at h
    cases h
  · rw [h1, Option.bind_some] at h
    split_ifs at h with h2
    simp only [Option.some.injEq] at h
    subst h
    have r := key q hq a nz' h1 fun c hc ↦ by
      rw [← hx _ (ite_eq_left rfl) c (List.all_eq_true.mp h2 c hc)]
      exact hnz c hc
    rw [← hx _ (ite_eq_left rfl) a h0] at r
    exact r

end Steps

/-! ### Over a radical of degree two: `u + vY` -/

section Two

variable {K : Type} [Field K] [Differential K] [CharZero K]

/-- The inverse of `u + vY` in `K[Y]/(Y² − E)`. -/
lemma adjoin_two_inv {G : K[X]} [Fact (Irreducible G)] {E : K} (hG : G = X ^ 2 - C E)
    (u v : K) :
    (algebraMap K (AdjoinRoot G) u + algebraMap K (AdjoinRoot G) v * AdjoinRoot.root G)⁻¹ =
      algebraMap K (AdjoinRoot G) (u * (u * u + ((-1 : ℚ) : K) * (v * v * E))⁻¹) +
        algebraMap K (AdjoinRoot G) (((-1 : ℚ) : K) * (v * (u * u + ((-1 : ℚ) : K) *
          (v * v * E))⁻¹)) * AdjoinRoot.root G := by
  have hm1 : ((-1 : ℚ) : K) = -1 := by norm_num
  rw [hm1]
  have hY := adjoin_two_sq hG
  by_cases hn : u * u + -1 * (v * v * E) = 0
  · have hprod : (algebraMap K (AdjoinRoot G) u + algebraMap K (AdjoinRoot G) v *
        AdjoinRoot.root G) * (algebraMap K (AdjoinRoot G) u + algebraMap K (AdjoinRoot G) (-v) *
          AdjoinRoot.root G) = 0 := by
      have := congrArg (algebraMap K (AdjoinRoot G)) hn
      simp only [map_add, map_mul, map_neg, map_one, map_zero] at this ⊢
      linear_combination this - (algebraMap K (AdjoinRoot G) v) ^ 2 * hY
    have hz : algebraMap K (AdjoinRoot G) u + algebraMap K (AdjoinRoot G) v *
        AdjoinRoot.root G = 0 := by
      rcases mul_eq_zero.mp hprod with h | h
      · exact h
      · obtain ⟨h1, h2⟩ := adjoin_two_zero hG h
        have h3 : v = 0 := by simpa using h2
        rw [h1, h3]
        simp
    rw [hz, hn]
    simp
  · refine inv_eq_of_mul_eq_one_right ?_
    have hn' : algebraMap K (AdjoinRoot G) (u * u + -1 * (v * v * E)) ≠ 0 :=
      (_root_.map_ne_zero _).mpr hn
    have e : algebraMap K (AdjoinRoot G) (u * u + -1 * (v * v * E)) *
        (algebraMap K (AdjoinRoot G) (u * u + -1 * (v * v * E)))⁻¹ = 1 := mul_inv_cancel₀ hn'
    simp only [map_add, map_mul, map_neg, map_one, map_inv₀] at e hn' ⊢
    linear_combination e - (algebraMap K (AdjoinRoot G) v) ^ 2 *
      (algebraMap K (AdjoinRoot G) u * algebraMap K (AdjoinRoot G) u +
        -1 * (algebraMap K (AdjoinRoot G) v * algebraMap K (AdjoinRoot G) v *
          algebraMap K (AdjoinRoot G) E))⁻¹ * hY

variable {G : K[X]} [Fact (Irreducible G)] [Differential (AdjoinRoot G)]
  [CharZero (AdjoinRoot G)]

/-- **`a = u + vY`** in `K[Y]/(Y² − E)`. -/
lemma split2_spec (k : ℕ) (E : ME) (gK : ℕ → K) (hG : G = X ^ 2 - C (E.ev gK))
    (g' : ℕ → AdjoinRoot G) (hgk : g' k = AdjoinRoot.root G)
    (hgo : ∀ i, i ≠ k → g' i = algebraMap K (AdjoinRoot G) (gK i)) :
    ∀ a : ME, a.ev g' = algebraMap K (AdjoinRoot G) ((split2 k E a).1.ev gK) +
      algebraMap K (AdjoinRoot G) ((split2 k E a).2.ev gK) * AdjoinRoot.root G
  | .atom i => by
    unfold split2
    split_ifs with h
    · subst h
      simp [ME.ev, hgk]
    · simp [ME.ev, hgo i h]
  | .cst q => by simp [split2, ME.ev]
  | .add a b => by
    have ha := split2_spec k E gK hG g' hgk hgo a
    have hb := split2_spec k E gK hG g' hgk hgo b
    unfold split2
    simp only [sAdd_ev, map_add, ME.ev]
    rw [ha, hb]
    ring
  | .mul a b => by
    have ha := split2_spec k E gK hG g' hgk hgo a
    have hb := split2_spec k E gK hG g' hgk hgo b
    have hY := adjoin_two_sq hG
    unfold split2
    simp only [sAdd_ev, sMul_ev, map_add, map_mul, ME.ev]
    rw [ha, hb]
    linear_combination (algebraMap K (AdjoinRoot G) ((split2 k E a).2.ev gK) *
      algebraMap K (AdjoinRoot G) ((split2 k E b).2.ev gK)) * hY
  | .neg a => by
    have ha := split2_spec k E gK hG g' hgk hgo a
    unfold split2
    simp only [sMul_ev, map_mul, ME.ev]
    rw [ha]
    simp
    ring
  | .inv a => by
    have ha := split2_spec k E gK hG g' hgk hgo a
    unfold split2
    simp only
    split_ifs with hv
    · rw [hv] at ha
      simp only [ME.ev, Rat.cast_zero, map_zero, zero_mul, add_zero] at ha ⊢
      rw [ha, map_inv₀]
    · simp only [sAdd_ev, sMul_ev, ME.ev]
      rw [ha]
      exact adjoin_two_inv hG _ _

lemma mpw_ev {R : Type} [Field R] [Differential R] [CharZero R] (g : ℕ → R) (a : ME) :
    ∀ n : ℕ, (mpw a n).ev g = a.ev g ^ n
  | 0 => by simp [mpw, ME.ev]
  | n + 1 => by rw [mpw, sMul_ev, mpw_ev g a n, pow_succ]

/-- **`a = u + vY`** in `K[Y]/G` for an expression of degree one in `Y`. -/
lemma lin1_spec (k : ℕ) (gK : ℕ → K) (g' : ℕ → AdjoinRoot G) (hgk : g' k = AdjoinRoot.root G)
    (hgo : ∀ i, i ≠ k → g' i = algebraMap K (AdjoinRoot G) (gK i)) :
    ∀ (a : ME) (r : ME × ME), lin1 k a = some r →
      a.ev g' = algebraMap K (AdjoinRoot G) (r.1.ev gK) +
        algebraMap K (AdjoinRoot G) (r.2.ev gK) * AdjoinRoot.root G
  | .atom i, r, h => by
    unfold lin1 at h
    split_ifs at h with hi
    · simp only [Option.some.injEq] at h
      subst h
      subst hi
      simp [ME.ev, hgk]
    · simp only [Option.some.injEq] at h
      subst h
      simp [ME.ev, hgo i hi]
  | .cst q, r, h => by
    simp only [lin1, Option.some.injEq] at h
    subst h
    simp [ME.ev]
  | .add a b, r, h => by
    simp only [lin1, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ra, ha, rb, hb, rfl⟩ := h
    simp only [sAdd_ev, map_add, ME.ev]
    rw [lin1_spec k gK g' hgk hgo a ra ha, lin1_spec k gK g' hgk hgo b rb hb]
    ring
  | .mul a b, r, h => by
    have hev : ∀ c : ME, free k c = true → c.ev g' = algebraMap K (AdjoinRoot G) (c.ev gK) :=
      fun c hc ↦ ev_map (algebraMap K (AdjoinRoot G)) _ gK _
        (fun i hi ↦ hgo i (by simpa using hi)) c hc
    unfold lin1 at h
    split_ifs at h with hfa hfb
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨rb, hb, rfl⟩ := h
      simp only [sMul_ev, map_mul, ME.ev]
      rw [hev a hfa, lin1_spec k gK g' hgk hgo b rb hb]
      ring
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ra, ha, rfl⟩ := h
      simp only [sMul_ev, map_mul, ME.ev]
      rw [hev b hfb, lin1_spec k gK g' hgk hgo a ra ha]
      ring
  | .neg a, r, h => by
    simp only [lin1, Option.map_eq_some_iff] at h
    obtain ⟨ra, ha, rfl⟩ := h
    simp only [sMul_ev, map_mul, ME.ev]
    rw [lin1_spec k gK g' hgk hgo a ra ha]
    simp
    ring
  | .inv a, r, h => by
    have hev : ∀ c : ME, free k c = true → c.ev g' = algebraMap K (AdjoinRoot G) (c.ev gK) :=
      fun c hc ↦ ev_map (algebraMap K (AdjoinRoot G)) _ gK _
        (fun i hi ↦ hgo i (by simpa using hi)) c hc
    unfold lin1 at h
    split_ifs at h with hfa
    simp only [Option.some.injEq] at h
    subst h
    simp only [ME.ev, Rat.cast_zero, map_zero, zero_mul, add_zero]
    rw [hev a hfa, map_inv₀]

/-- An element of the field below, over a radical. -/
lemma inv_rad_core {low : ℕ → ME → Option (List ME)} {gK : ℕ → K} (H : Inv low K gK) {p : ℕ}
    {E : ME} (hG : G = X ^ p - C (E.ev gK)) {q : ℕ} (hq : 0 < q) {u : ME} {nz : List ME}
    (h : nrRcore low p E q u = some nz) (hnz : ∀ c ∈ nz, c.ev gK ≠ 0) :
    NoRoot (AdjoinRoot G) q (algebraMap K (AdjoinRoot G) (u.ev gK)) := by
  unfold nrRcore at h
  split_ifs at h with hc h22
  · refine noRoot_adjoin_coprime hq.ne' ?_ (H q hq u nz h hnz)
    rw [hG, natDegree_X_pow_sub_C]
    exact hc
  · obtain ⟨rfl, rfl⟩ := h22
    rcases h3 : low 2 u with _ | n1
    · rw [h3] at h
      cases h
    rcases h4 : low 2 (sMul u E) with _ | n2
    · rw [h3, h4] at h
      cases h
    rw [h3, h4] at h
    simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
    subst h
    refine noRoot_adjoin_two hG
      (H 2 hq u n1 h3 fun c hc ↦ hnz c (List.mem_append_left _ hc)) ?_
    have := H 2 hq _ n2 h4 fun c hc ↦ hnz c (List.mem_append_right _ hc)
    rwa [sMul_ev] at this

/-- **The invariant passes a radical.** -/
theorem inv_rad {low : ℕ → ME → Option (List ME)} {gK : ℕ → K} (H : Inv low K gK) (k p : ℕ)
    (E : ME) (hG : G = X ^ p - C (E.ev gK)) :
    Inv (nrR low k p E) (AdjoinRoot G)
      (fun i ↦ if i = k then AdjoinRoot.root G else algebraMap K (AdjoinRoot G) (gK i)) := by
  intro q hq a nz h hnz
  obtain ⟨h1, h2⟩ := keepFree_some h
  have hev : ∀ c : ME, free k c = true →
      c.ev (fun i ↦ if i = k then AdjoinRoot.root G
        else algebraMap K (AdjoinRoot G) (gK i)) = algebraMap K (AdjoinRoot G) (c.ev gK) :=
    fun c hc ↦ ev_map (algebraMap K (AdjoinRoot G)) _ gK _ (fun i hi ↦ by
      rw [ite_eq_right (by simpa using hi)]) c hc
  have hnzK : ∀ c ∈ nz, c.ev gK ≠ 0 := fun c hc h0 ↦ hnz c hc (by
    rw [hev c (List.all_eq_true.mp h2 c hc), h0, map_zero])
  split_ifs at h1 with hf hp2 hv hp0
  · rw [hev a hf]
    exact inv_rad_core H hG hq h1 hnzK
  · subst hp2
    rw [split2_spec k E gK hG _ (ite_eq_left rfl) (fun i hi ↦ ite_eq_right hi) a, hv]
    have e0 : (ME.cst 0).ev gK = 0 := by simp [ME.ev]
    rw [e0, map_zero, zero_mul, add_zero]
    exact inv_rad_core H hG hq h1 hnzK
  · subst hp2
    rw [split2_spec k E gK hG _ (ite_eq_left rfl) (fun i hi ↦ ite_eq_right hi) a]
    refine noRoot_adjoin_norm hG ?_
    have := H q hq _ nz h1 hnzK
    simp only [sAdd_ev, sMul_ev, ME.ev] at this
    have e : (split2 k E a).1.ev gK ^ 2 - (split2 k E a).2.ev gK ^ 2 * E.ev gK =
        (split2 k E a).1.ev gK * (split2 k E a).1.ev gK + ((-1 : ℚ) : K) *
          ((split2 k E a).2.ev gK * (split2 k E a).2.ev gK * E.ev gK) := by
      have hm1 : ((-1 : ℚ) : K) = -1 := by norm_num
      rw [hm1]
      ring
    rw [e]
    exact this
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
    obtain ⟨r, hl, nz', hlow, rfl⟩ := h1
    rw [lin1_spec k gK _ (ite_eq_left rfl) (fun i hi ↦ ite_eq_right hi) a r hl]
    refine noRoot_adjoin_lin hp0 hG (hnzK r.2 List.mem_cons_self) ?_
    have := H q hq _ nz' hlow fun c hc ↦ hnzK c (List.mem_cons_of_mem _ hc)
    simp only [normLin, sAdd_ev, sMul_ev, mpw_ev, ME.ev] at this
    have e : r.1.ev gK ^ p - (-r.2.ev gK) ^ p * E.ev gK =
        r.1.ev gK ^ p + ((-1 : ℚ) : K) * ((((-1 : ℚ) : K) * r.2.ev gK) ^ p * E.ev gK) := by
      have hm1 : ((-1 : ℚ) : K) = -1 := by norm_num
      rw [hm1, neg_one_mul]
      ring
    rw [e]
    exact this

/-- **The check of a radical** `a^(1/n)` over a tower of shape `sh`: `n` prime and `a` without
`n`-th root (`nrC`), or `n = 4` and neither `a` nor `−a` a square. -/
def radC (sh : Sh) (n : ℕ) (a : ME) : Option (List ME) :=
  if n = 4 then
    (nrC sh 2 a).bind fun n1 ↦ (nrC sh 2 (sMul (.cst (-1)) a)).map fun n2 ↦ n1 ++ n2
  else if n.Prime then nrC sh n a
  else none

/-- **A radical that passes `radC` has full degree**: `Yⁿ − a` is irreducible over a field in
which the checker is sound. -/
theorem radC_irr {sh : Sh} {gK : ℕ → K} (H : Inv (nrC sh) K gK) {n : ℕ} {a : ME}
    {nz : List ME} (h : radC sh n a = some nz) (hnz : ∀ c ∈ nz, c.ev gK ≠ 0) :
    0 < n ∧ Irreducible (X ^ n - C (a.ev gK) : K[X]) := by
  unfold radC at h
  split_ifs at h with h4 hp
  · subst h4
    rcases h3 : nrC sh 2 a with _ | n1
    · rw [h3] at h
      cases h
    rcases h5 : nrC sh 2 (sMul (.cst (-1)) a) with _ | n2
    · rw [h3, h5] at h
      cases h
    rw [h3, h5] at h
    simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨by norm_num, X_pow_four_sub_C_irreducible
      (H 2 (by norm_num) a n1 h3 fun c hc ↦ hnz c (List.mem_append_left _ hc)) ?_⟩
    have := H 2 (by norm_num) _ n2 h5 fun c hc ↦ hnz c (List.mem_append_right _ hc)
    rw [sMul_ev] at this
    have e : (ME.cst (-1)).ev gK * a.ev gK = -a.ev gK := by simp [ME.ev]
    rwa [e] at this
  · exact ⟨hp.pos, X_pow_sub_C_irreducible_of_prime hp (H n hp.pos a nz h hnz)⟩

end Two

/-! ### Formal models whose field satisfies a property -/

universe u

variable {L : Type u} [Field L] [Differential L] [CharZero L]

section RadStep

variable {K : Type} [Field K] [Differential K] [CharZero K]

/-- `rad_step` (a285) with the field named: `K' = K[Y]/(G)`, `G = Yᵖ − E` irreducible. -/
theorem rad_stepX (S : Spec K L) (p : ℕ) (hp : 0 < p) (E : K) (e y : L) (hE : S.r E e)
    (he : e ≠ 0) (hy : y ^ p = e) (G : K[X]) [Fact (Irreducible G)] (hG : G = X ^ p - C E) :
    ∃ (_ : Differential (AdjoinRoot G)) (_ : CharZero (AdjoinRoot G))
      (_ : ∀ a : K, algebraMap K (AdjoinRoot G) a′ = (algebraMap K (AdjoinRoot G) a)′)
      (S' : Spec (AdjoinRoot G) L),
      AdjoinRoot.root G ^ p = algebraMap K (AdjoinRoot G) E ∧
      (∀ P : K[X], P.natDegree < p →
        (P.map (algebraMap K (AdjoinRoot G))).eval (AdjoinRoot.root G) = 0 → P = 0) ∧
      (∀ a u, S.r a u → S'.r (algebraMap K (AdjoinRoot G) a) u) ∧
      S'.r (AdjoinRoot.root G) y := by
  have hE0 : E ≠ 0 := fun h ↦ he (S.fn hE (h ▸ S.zero))
  have hirr : Irreducible G := Fact.out
  have hGdeg : G.natDegree = p := by
    rw [hG]
    exact natDegree_X_pow_sub_C
  have : FiniteDimensional K (AdjoinRoot G) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  let iD : Differential (AdjoinRoot G) := differentialFiniteDimensional K (AdjoinRoot G)
  have hDA : DifferentialAlgebra K (AdjoinRoot G) := differentialAlgebraFiniteDimensional
  have hCZ : CharZero (AdjoinRoot G) :=
    charZero_of_injective_algebraMap (algebraMap K (AdjoinRoot G)).injective
  have hmkY : ∀ P : K[X], (P.map (algebraMap K (AdjoinRoot G))).eval (AdjoinRoot.root G) =
      AdjoinRoot.mk G P := fun P ↦ by
    rw [eval_map_algebraMap, AdjoinRoot.aeval_eq]
  have hYp : (AdjoinRoot.root G) ^ p = algebraMap K (AdjoinRoot G) E := by
    have h : AdjoinRoot.mk G (X ^ p - C E) = 0 := by
      rw [← hG]
      exact AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
    rw [AdjoinRoot.algebraMap_eq]
    exact h
  have hjE : algebraMap K (AdjoinRoot G) E ≠ 0 := (_root_.map_ne_zero _).mpr hE0
  have hY0 : AdjoinRoot.root G ≠ 0 := fun h ↦ by
    rw [h, zero_pow hp.ne'] at hYp
    exact hjE hYp.symm
  have hY' : (AdjoinRoot.root G)′ =
      algebraMap K (AdjoinRoot G) (E′ / ((p : K) * E)) * AdjoinRoot.root G := by
    have h1 : ((AdjoinRoot.root G) ^ p)′ = (algebraMap K (AdjoinRoot G) E)′ := by rw [hYp]
    rw [Derivation.leibniz_pow, hDA.deriv_algebraMap] at h1
    simp only [nsmul_eq_mul, smul_eq_mul] at h1
    have hpK : ((p : ℕ) : AdjoinRoot G) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hs : (AdjoinRoot.root G) ^ p = (AdjoinRoot.root G) ^ (p - 1) * AdjoinRoot.root G :=
      (pow_sub_one_mul hp.ne' _).symm
    have hp1 := pow_ne_zero (p - 1) hY0
    rw [map_div₀, map_mul, map_natCast, ← h1, ← hYp, hs]
    field_simp
  have hmk' : ∀ P : K[X], (AdjoinRoot.mk G P)′ =
      AdjoinRoot.mk G (implicitDeriv (C (E′ / ((p : K) * E)) * X) P) := fun P ↦ by
    rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq]
    exact deriv_aeval_eq_implicitDeriv _ _ (by rw [hY', map_mul, aeval_C, aeval_X]) P
  have hy0 : y ≠ 0 := fun h ↦ by
    rw [h, zero_pow hp.ne'] at hy
    exact he hy.symm
  have hy' : y′ = e′ / ((p : L) * e) * y := by
    have h1 : (y ^ p)′ = e′ := by rw [hy]
    rw [Derivation.leibniz_pow] at h1
    simp only [nsmul_eq_mul, smul_eq_mul] at h1
    have hpL : ((p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hs : y ^ p = y ^ (p - 1) * y := (pow_sub_one_mul hp.ne' _).symm
    have hp1 := pow_ne_zero (p - 1) hy0
    rw [← h1, ← hy, hs]
    field_simp
  have hderL : ∀ P : L[X], (P.eval y)′ =
      (implicitDeriv (C (e′ / ((p : L) * e)) * X) P).eval y := fun P ↦ by
    have h := deriv_aeval_eq_implicitDeriv y (C (e′ / ((p : L) * e)) * X) (by
      rw [hy']
      simp) P
    simpa only [coe_aeval_eq_eval] using h
  have hW : RP S (C (E′ / ((p : K) * E)) * X) (C (e′ / ((p : L) * e)) * X) :=
    (RP.C (S.div (S.deriv hE) (S.mul (S.natCast p) hE)
      (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') he))).mul RP.X
  have hvan : ∀ (P : K[X]) (PL : L[X]), RP S P PL → AdjoinRoot.mk G P = 0 → PL.eval y = 0 := by
    intro P PL h h0
    refine eval_eq_zero_of_dvd_rad S hp hE hy _ P PL le_rfl h ?_
    rw [← hG]
    exact AdjoinRoot.mk_eq_zero.mp h0
  have hq0 : ∀ {Q : K[X]} {QL : L[X]}, RP S Q QL → QL.eval y ≠ 0 → AdjoinRoot.mk G Q ≠ 0 :=
    fun h hQ h0 ↦ hQ (hvan _ _ h h0)
  refine ⟨iD, hCZ, fun a ↦ (hDA.deriv_algebraMap a).symm, {
    r := fun f v ↦ ∃ (P Q : K[X]) (PL QL : L[X]), RP S P PL ∧ RP S Q QL ∧ QL.eval y ≠ 0 ∧
      f = AdjoinRoot.mk G P / AdjoinRoot.mk G Q ∧ v = PL.eval y / QL.eval y
    fn := ?_, rat := ?_, add := ?_, mul := ?_, neg := ?_, inv := ?_, deriv := ?_ },
    hYp, ?_, ?_, ?_⟩
  · rintro f u v ⟨P, Q, PL, QL, hP, hQ, hQy, rfl, rfl⟩
      ⟨P', Q', PL', QL', hP', hQ', hQy', hf, rfl⟩
    rw [div_eq_div_iff (hq0 hQ hQy) (hq0 hQ' hQy')] at hf
    have h2 : AdjoinRoot.mk G (P * Q' - P' * Q) = 0 := by
      rw [map_sub, map_mul, map_mul, hf, sub_self]
    have h4 := hvan _ _ ((hP.mul hQ').sub (hP'.mul hQ)) h2
    rw [eval_sub, eval_mul, eval_mul, sub_eq_zero] at h4
    rw [div_eq_div_iff hQy hQy']
    exact h4
  · intro c
    refine ⟨C (c : K), 1, C (c : L), 1, RP.C (S.rat c), RP.one, by simp, ?_, by simp⟩
    rw [map_one, div_one, AdjoinRoot.mk_C, map_ratCast]
  · rintro a b u v ⟨P, Q, PL, QL, hP, hQ, hQy, rfl, rfl⟩
      ⟨P', Q', PL', QL', hP', hQ', hQy', rfl, rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', PL * QL' + QL * PL', QL * QL',
      (hP.mul hQ').add (hQ.mul hP'), hQ.mul hQ', ?_, ?_, ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero hQy hQy'
    · rw [div_add_div _ _ (hq0 hQ hQy) (hq0 hQ' hQy'), map_add, map_mul, map_mul, map_mul]
    · rw [div_add_div _ _ hQy hQy', eval_add, eval_mul, eval_mul, eval_mul]
  · rintro a b u v ⟨P, Q, PL, QL, hP, hQ, hQy, rfl, rfl⟩
      ⟨P', Q', PL', QL', hP', hQ', hQy', rfl, rfl⟩
    refine ⟨P * P', Q * Q', PL * PL', QL * QL', hP.mul hP', hQ.mul hQ', ?_, ?_, ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero hQy hQy'
    · rw [div_mul_div_comm, map_mul, map_mul]
    · rw [div_mul_div_comm, eval_mul, eval_mul]
  · rintro a u ⟨P, Q, PL, QL, hP, hQ, hQy, rfl, rfl⟩
    exact ⟨-P, Q, -PL, QL, hP.neg, hQ, hQy, by rw [map_neg, neg_div], by rw [eval_neg, neg_div]⟩
  · rintro a u ⟨P, Q, PL, QL, hP, hQ, hQy, rfl, rfl⟩ hu
    have hPy : PL.eval y ≠ 0 := fun h ↦ hu (by rw [h, zero_div])
    exact ⟨Q, P, QL, PL, hQ, hP, hPy, by rw [inv_div], by rw [inv_div]⟩
  · rintro a u ⟨P, Q, PL, QL, hP, hQ, hQy, rfl, rfl⟩
    refine ⟨implicitDeriv (C (E′ / ((p : K) * E)) * X) P * Q -
        P * implicitDeriv (C (E′ / ((p : K) * E)) * X) Q, Q * Q,
      implicitDeriv (C (e′ / ((p : L) * e)) * X) PL * QL -
        PL * implicitDeriv (C (e′ / ((p : L) * e)) * X) QL, QL * QL,
      ((hW.implicit hP).mul hQ).sub (hP.mul (hW.implicit hQ)), hQ.mul hQ, ?_, ?_, ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero hQy hQy
    · rw [Derivation.leibniz_div, hmk', hmk', map_sub, map_mul, map_mul, map_mul]
      simp only [smul_eq_mul]
      have hQ0 := hq0 hQ hQy
      field_simp
      try ring
    · rw [Derivation.leibniz_div, hderL, hderL, eval_sub, eval_mul, eval_mul, eval_mul]
      simp only [smul_eq_mul]
      field_simp
  · intro P hdeg h0
    rw [hmkY, AdjoinRoot.mk_eq_zero] at h0
    exact Polynomial.eq_zero_of_dvd_of_natDegree_lt h0 (by rw [hGdeg]; exact hdeg)
  · intro a u h
    refine ⟨C a, 1, C u, 1, RP.C h, RP.one, by simp, ?_, by simp⟩
    rw [map_one, div_one, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  · refine ⟨X, 1, X, 1, RP.X, RP.one, by simp, ?_, by simp⟩
    rw [map_one, div_one, AdjoinRoot.mk_X]

end RadStep

/-- **A formal model whose field satisfies `N`.** -/
def HasFormalN (c : CLev) (g : ℕ → L)
    (N : ∀ (K : Type) [Field K] [Differential K] [CharZero K], (ℕ → K) → Prop) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : CharZero K) (l : Lev K c)
    (S : Spec K L), (∀ i, S.r (l.g i) (g i)) ∧ N K l.g

namespace HasFormalN

variable {c : CLev} {g : ℕ → L}
  {N N' : ∀ (K : Type) [Field K] [Differential K] [CharZero K], (ℕ → K) → Prop}

theorem hasFormal (hf : HasFormalN c g N) : HasFormal c g := by
  obtain ⟨K, iF, iD, iC, l, S, hg, -⟩ := hf
  exact ⟨K, iF, iD, iC, l, S, hg⟩

/-- **The base `ℚ(x)`**: every atom is `x`. -/
theorem base (x : L) (hx : x′ = 1)
    (hN : ∀ [Differential (RatFunc ℚ)], N (RatFunc ℚ) (fun _ ↦ (RatFunc.X : RatFunc ℚ))) :
    HasFormalN cBase (fun _ ↦ x) N := by
  let _ : Differential ℚ := ⟨0⟩
  have hd0 : ∀ a : ℚ, a′ = 0 := fun _ ↦ rfl
  let S0 : Spec ℚ L :=
    { r := fun a v ↦ v = (a : L)
      fn := by rintro a u v rfl rfl; rfl
      rat := fun q ↦ by simp
      add := by rintro a b u v rfl rfl; push_cast; rfl
      mul := by rintro a b u v rfl rfl; push_cast; rfl
      neg := by rintro a u rfl; push_cast; rfl
      inv := by rintro a u rfl _; push_cast; rfl
      deriv := by
        rintro a u rfl
        rw [hd0 a, deriv_ratCast']
        simp }
  have e1 : GPoly.toPoly (CField.ofDecidableField ℚ hd0) [1] = Polynomial.C 1 := by
    simp [GPoly.toPoly_cons, CField.ofDecidableField]
  let _ := ratFuncOfDeriv (GPoly.toPoly (CField.ofDecidableField ℚ hd0) [1])
  obtain ⟨hj, S, hT, -, -, hTx⟩ :=
    step_formalX (CField.ofDecidableField ℚ hd0) S0 [1] (Polynomial.C 1)
      (by rw [e1]; exact RP.C (S := S0) (a := 1) (u := 1) (by change (1 : L) = ((1 : ℚ) : L); simp))
      x (by rw [hx]; simp)
  have hT' : (RatFunc.X : RatFunc ℚ)′ = 1 := by
    rw [hT, GPoly.toPoly_cons]
    simp only [GPoly.toPoly_nil, mul_zero, add_zero, eval_C]
    exact CField.sem_one _
  refine ⟨RatFunc ℚ, inferInstance, inferInstance, inferInstance, baseLev RatFunc.X hT', S,
    fun i ↦ ?_, hN⟩
  have := S.xMod hT' hx hTx xc
  rwa [sem_xc, sem_xc] at this

/-- **One more generator `t′ = w(t)`.** -/
theorem mono (hf : HasFormalN c g N) (k : ℕ) (w : GPoly c.α) (t : L)
    (hw : ∀ (K : Type) [Field K] [Differential K] [CharZero K] (l : Lev K c) (S : Spec K L),
      (∀ i, S.r (l.g i) (g i)) → ∃ WL : L[X], RP S (GPoly.toPoly l.M w) WL ∧ t′ = WL.eval t)
    (hN : ∀ (K : Type) [Field K] [Differential K] [CharZero K] [Differential (RatFunc K)]
      (gK : ℕ → K), N K gK → N' (RatFunc K)
        (fun i ↦ if i = k then (RatFunc.X : RatFunc K) else algebraMap K (RatFunc K) (gK i))) :
    HasFormalN (cMono k c w) (fun i ↦ if i = k then t else g i) N' := by
  obtain ⟨K, iF, iD, iC, l, S, hg, hfr⟩ := hf
  obtain ⟨WL, hW, ht⟩ := hw K l S hg
  let _ := ratFuncOfDeriv (GPoly.toPoly l.M w)
  obtain ⟨hj, S', hT, htr, hl, hTt⟩ := step_formalX l.M S w WL hW t ht
  let l0 : Lev (RatFunc K) c := ⟨l.M.mapHom (algebraMap K (RatFunc K)) hj,
    fun i ↦ (l.M.mapHom (algebraMap K (RatFunc K)) hj).sem (c.atom i), fun _ ↦ rfl⟩
  have e : (l0.mono k w RatFunc.X hT htr).g =
      fun i ↦ if i = k then (RatFunc.X : RatFunc K) else algebraMap K (RatFunc K) (l.g i) := by
    funext i
    change (if i = k then RatFunc.X
      else (l.M.mapHom (algebraMap K (RatFunc K)) hj).sem (c.atom i)) = _
    split_ifs
    · rfl
    · rw [← l.hatom]
      rfl
  refine ⟨RatFunc K, inferInstance, ratFuncOfDeriv (GPoly.toPoly l.M w), inferInstance,
    l0.mono k w RatFunc.X hT htr, S', fun i ↦ ?_, ?_⟩
  · change S'.r (if i = k then RatFunc.X
      else (l.M.mapHom (algebraMap K (RatFunc K)) hj).sem (c.atom i)) (if i = k then t else g i)
    split_ifs
    · exact hTt
    · exact hl _ _ (by rw [l.hatom]; exact hg i)
  · rw [e]
    exact hN K l.g hfr

/-- A constant `λ′ = 0`. -/
theorem const (hf : HasFormalN c g N) (k : ℕ) (lam : L) (hlam : lam′ = 0)
    (hN : ∀ (K : Type) [Field K] [Differential K] [CharZero K] [Differential (RatFunc K)]
      (gK : ℕ → K), N K gK → N' (RatFunc K)
        (fun i ↦ if i = k then (RatFunc.X : RatFunc K) else algebraMap K (RatFunc K) (gK i))) :
    HasFormalN (cConst k c) (fun i ↦ if i = k then lam else g i) N' :=
  hf.mono (hN := hN) k [] lam fun K _ _ _ l S hg ↦ ⟨0, RP.zero, by rw [hlam, eval_zero]⟩

/-- An exponential `t′ = a′ t`. -/
theorem exp (hf : HasFormalN c g N) (k : ℕ) (a : ME) (t : L) (ha : a.Good g)
    (ht : t′ = (a.ev g)′ * t)
    (hN : ∀ (K : Type) [Field K] [Differential K] [CharZero K] [Differential (RatFunc K)]
      (gK : ℕ → K), N K gK → N' (RatFunc K)
        (fun i ↦ if i = k then (RatFunc.X : RatFunc K) else algebraMap K (RatFunc K) (gK i))) :
    HasFormalN (cExp k a c) (fun i ↦ if i = k then t else g i) N' := by
  refine hf.mono (hN := hN) k _ t fun K _ _ _ l S hg ↦
    ⟨Polynomial.C 0 + Polynomial.X * (Polynomial.C ((a.ev g)′) + Polynomial.X * 0),
      RP.cons l.M (by rw [l.M.sem_zero]; exact S.zero)
        (RP.cons l.M (by rw [l.M.sem_deriv, l.sem_comp']; exact S.deriv (S.ev hg a ha))
          RP.zero), ?_⟩
  rw [ht]
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero, zero_add]
  ring

/-- A logarithm `θ′ = a′/a`, `a ≠ 0`. -/
theorem log (hf : HasFormalN c g N) (k : ℕ) (a : ME) (θ : L) (ha : a.Good g)
    (h0 : a.ev g ≠ 0) (hθ : θ′ = (a.ev g)′ / a.ev g)
    (hN : ∀ (K : Type) [Field K] [Differential K] [CharZero K] [Differential (RatFunc K)]
      (gK : ℕ → K), N K gK → N' (RatFunc K)
        (fun i ↦ if i = k then (RatFunc.X : RatFunc K) else algebraMap K (RatFunc K) (gK i))) :
    HasFormalN (cPrim k false a c) (fun i ↦ if i = k then θ else g i) N' := by
  refine hf.mono (hN := hN) k [primCode c false a] θ fun K _ _ _ l S hg ↦
    ⟨Polynomial.C ((a.ev g)′ / a.ev g) + Polynomial.X * 0,
      RP.cons l.M (by
        rw [l.sem_primCode]
        exact S.div (S.deriv (S.ev hg a ha)) (S.ev hg a ha) h0) RP.zero, ?_⟩
  rw [hθ]
  simp

/-- An arctangent `θ′ = a′/(1 + a²)`, `1 + a² ≠ 0`. -/
theorem atan (hf : HasFormalN c g N) (k : ℕ) (a : ME) (θ : L) (ha : a.Good g)
    (h0 : 1 + a.ev g ^ 2 ≠ 0) (hθ : θ′ = (a.ev g)′ / (1 + a.ev g ^ 2))
    (hN : ∀ (K : Type) [Field K] [Differential K] [CharZero K] [Differential (RatFunc K)]
      (gK : ℕ → K), N K gK → N' (RatFunc K)
        (fun i ↦ if i = k then (RatFunc.X : RatFunc K) else algebraMap K (RatFunc K) (gK i))) :
    HasFormalN (cPrim k true a c) (fun i ↦ if i = k then θ else g i) N' := by
  refine hf.mono (hN := hN) k [primCode c true a] θ fun K _ _ _ l S hg ↦
    ⟨Polynomial.C ((a.ev g)′ / (1 + a.ev g ^ 2)) + Polynomial.X * 0,
      RP.cons l.M (by
        rw [l.sem_primCode]
        exact S.div (S.deriv (S.ev hg a ha)) (S.add S.one (S.pow (S.ev hg a ha) 2)) h0)
        RP.zero, ?_⟩
  rw [hθ]
  simp

/-- A tangent `v′ = a′ (1 + v²)/2`. -/
theorem tan (hf : HasFormalN c g N) (k : ℕ) (a : ME) (v : L) (ha : a.Good g)
    (hv : v′ = (a.ev g)′ * (1 + v ^ 2) / 2)
    (hN : ∀ (K : Type) [Field K] [Differential K] [CharZero K] [Differential (RatFunc K)]
      (gK : ℕ → K), N K gK → N' (RatFunc K)
        (fun i ↦ if i = k then (RatFunc.X : RatFunc K) else algebraMap K (RatFunc K) (gK i))) :
    HasFormalN (cTan k a c) (fun i ↦ if i = k then v else g i) N' := by
  refine hf.mono (hN := hN) k _ v fun K _ _ _ l S hg ↦
    ⟨Polynomial.C (((1 / 2 : ℚ) : L) * (a.ev g)′) + Polynomial.X * (Polynomial.C 0 +
        Polynomial.X * (Polynomial.C (((1 / 2 : ℚ) : L) * (a.ev g)′) + Polynomial.X * 0)),
      RP.cons l.M (by
          rw [l.M.sem_mul, sem_ratCode, l.M.sem_deriv, l.sem_comp']
          exact S.mul (S.rat _) (S.deriv (S.ev hg a ha)))
        (RP.cons l.M (by rw [l.M.sem_zero]; exact S.zero)
          (RP.cons l.M (by
            rw [l.M.sem_mul, sem_ratCode, l.M.sem_deriv, l.sem_comp']
            exact S.mul (S.rat _) (S.deriv (S.ev hg a ha))) RP.zero)), ?_⟩
  rw [hv]
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero]
  push_cast
  ring

/-- **A radical** `yᵖ = a`, `a ≠ 0`, whose polynomial `Yᵖ − a` is irreducible over the formal
field. -/
theorem rad (hf : HasFormalN c g N) (k p : ℕ) (a : ME) (y : L)
    (ha : a.Good g) (hy : y ^ p = a.ev g) (h0 : a.ev g ≠ 0)
    (hnr : ∀ (K : Type) [Field K] [Differential K] [CharZero K] (gK : ℕ → K) (S : Spec K L),
      (∀ i, S.r (gK i) (g i)) → N K gK →
        0 < p ∧ Irreducible (X ^ p - C (a.ev gK) : K[X]))
    (hN : ∀ (K : Type) [Field K] [Differential K] [CharZero K] (gK : ℕ → K), N K gK →
      ∀ (G : K[X]) [Fact (Irreducible G)], G = X ^ p - C (a.ev gK) →
        ∀ [Differential (AdjoinRoot G)] [CharZero (AdjoinRoot G)], N' (AdjoinRoot G)
          (fun i ↦ if i = k then AdjoinRoot.root G else algebraMap K (AdjoinRoot G) (gK i))) :
    HasFormalN (cRad k p a c) (fun i ↦ if i = k then y else g i) N' := by
  obtain ⟨K, iF, iD, iC, l, S, hg, hfr⟩ := hf
  have hE : S.r (a.ev l.g) (a.ev g) := S.ev hg a ha
  obtain ⟨hp, hirr⟩ := hnr K l.g S hg hfr
  obtain ⟨G, hG⟩ : ∃ G : K[X], G = X ^ p - C (a.ev l.g) := ⟨_, rfl⟩
  rw [← hG] at hirr
  have : Fact (Irreducible G) := ⟨hirr⟩
  obtain ⟨iD', iC', hj, S', hY, hmin, hl, hYy⟩ := rad_stepX S p hp _ _ y hE h0 hy G hG
  let l0 : Lev (AdjoinRoot G) c :=
    ⟨l.M.mapHom (algebraMap K _) hj, fun i ↦ (l.M.mapHom (algebraMap K _) hj).sem (c.atom i),
      fun _ ↦ rfl⟩
  have hev : a.ev l0.g = algebraMap K _ (a.ev l.g) := by
    rw [← l0.sem_comp', ← l.sem_comp']
    rfl
  have hmin' : ∀ P : GPoly c.α, (GPoly.toPoly l0.M P).natDegree < p →
      (GPoly.toPoly l0.M P).eval (AdjoinRoot.root G) = 0 →
        GPoly.toPoly l0.M P = 0 := by
    intro P hdeg h0'
    change (GPoly.toPoly (l.M.mapHom (algebraMap K _) hj) P).natDegree < p at hdeg
    change (GPoly.toPoly (l.M.mapHom (algebraMap K _) hj) P).eval _ = 0 at h0'
    change GPoly.toPoly (l.M.mapHom (algebraMap K _) hj) P = 0
    rw [GPoly.toPoly_mapHom] at hdeg h0' ⊢
    rw [natDegree_map_eq_of_injective (algebraMap K _).injective] at hdeg
    rw [hmin _ hdeg h0', Polynomial.map_zero]
  have e : (l0.rad k p hp a (AdjoinRoot.root _) (by rw [hY, hev]) hmin').g =
      fun i ↦ if i = k then AdjoinRoot.root G
        else algebraMap K _ (l.g i) := by
    funext i
    change (if i = k then AdjoinRoot.root _
      else (l.M.mapHom (algebraMap K _) hj).sem (c.atom i)) = _
    split_ifs
    · rfl
    · rw [← l.hatom]
      rfl
  refine ⟨_, inferInstance, iD', iC',
    l0.rad k p hp a (AdjoinRoot.root _) (by rw [hY, hev]) hmin', S', fun i ↦ ?_, ?_⟩
  · change S'.r (if i = k then AdjoinRoot.root _
      else (l.M.mapHom (algebraMap K _) hj).sem (c.atom i)) (if i = k then y else g i)
    split_ifs
    · exact hYy
    · exact hl _ _ (by rw [l.hatom]; exact hg i)
  · rw [e]
    exact hN K l.g hfr G hG

end HasFormalN

end N287

end GenAnti
