import RischTragerBronstein.Mixed.GCheckReal
import RischTragerBronstein.Computable.Euclid

/-!
# The reading of a parsed expression in a tower, proved (a285)

The command-line tool translates a parsed expression into an expression `m : GenAnti.ME` over
the atoms of a tower (`towerOf`): `x`, at most one constant `L = log c`, `T = exp(x)` (or
`exp(L x)`), `u = tan(q/2)`, and generators (logarithms, arctangents, exponentials, radicals),
each named by the subtree of the input it stands for. The translation was compared with the
input at sample points. Here the link is a theorem:

* `PX`: the trees of the parser (the same twelve constructors as `RTB.CLI.PE`), and `PX.fn`:
  **the function of a tree** on `ℂ`, with the principal branches (`Complex.exp`, `Complex.log`,
  `z ^ (1/n)`, `Complex.sin`, `Complex.cos`, `Complex.arctan`);
* `rd C p m : Bool`: a structural check that `m` is a translation of `p` for the table `C` (the
  atoms of `L`, `T`, `u`, and the list of the subtrees that are atoms). It uses exact rational
  arithmetic only: polynomials (`polyOf`), the forms `α + β x + γ L + δ x L` (`linL`), the
  polynomials of `cos(k q)`, `sin(k q)` in `u = tan(q/2)` (`trigN`) and one rational function
  identity per sine or cosine (`ratU`, `CPoly.beq`);
* **`rd_spec`**: if `rd C p m = true`, then at every point `z` where the atom functions `f` have
  the values the table says (`AtomsOK C f z`) and no denominator of `m` vanishes,
  `p.fn z = m.pv f z`.

No sample point is involved. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial

set_option linter.unusedSectionVars false

noncomputable section

namespace GenAnti.T285

open CPoly

/-- The trees of the parser. -/
inductive PX where
  | x
  | num (q : ℚ)
  | add (a b : PX)
  | mul (a b : PX)
  | neg (a : PX)
  | inv (a : PX)
  | exp (a : PX)
  | log (a : PX)
  | root (n : ℕ) (a : PX)
  | sin (a : PX)
  | cos (a : PX)
  | atan (a : PX)
  deriving DecidableEq, Repr, Inhabited

/-- **The function of a tree** on `ℂ` (principal branches). -/
def PX.fn : PX → ℂ → ℂ
  | .x => fun z ↦ z
  | .num q => fun _ ↦ (q : ℂ)
  | .add a b => fun z ↦ PX.fn a z + PX.fn b z
  | .mul a b => fun z ↦ PX.fn a z * PX.fn b z
  | .neg a => fun z ↦ -PX.fn a z
  | .inv a => fun z ↦ (PX.fn a z)⁻¹
  | .exp a => fun z ↦ Complex.exp (PX.fn a z)
  | .log a => fun z ↦ Complex.log (PX.fn a z)
  | .root n a => fun z ↦ PX.fn a z ^ ((n : ℂ)⁻¹)
  | .sin a => fun z ↦ Complex.sin (PX.fn a z)
  | .cos a => fun z ↦ Complex.cos (PX.fn a z)
  | .atan a => fun z ↦ Complex.arctan (PX.fn a z)

/-! ### Polynomials -/

/-- A tree that is a polynomial in `x` (inverses of non-zero constants allowed). -/
def polyOf : PX → Option (CPoly ℚ)
  | .x => some [0, 1]
  | .num q => some [q]
  | .add a b => do
    let pa ← polyOf a
    let pb ← polyOf b
    pure (CPoly.add pa pb)
  | .mul a b => do
    let pa ← polyOf a
    let pb ← polyOf b
    pure (CPoly.mul pa pb)
  | .neg a => do
    let pa ← polyOf a
    pure (CPoly.neg pa)
  | .inv a =>
    match polyOf a with
    | some [c] => if c = 0 then none else some [c⁻¹]
    | _ => none
  | _ => none

theorem polyOf_spec : ∀ (a : PX) (P : CPoly ℚ), polyOf a = some P →
    ∀ z : ℂ, a.fn z = aeval z (toPoly P)
  | .x, P, h, z => by
    simp only [polyOf, Option.some.injEq] at h
    subst h
    simp [PX.fn, toPoly_cons]
  | .num q, P, h, z => by
    simp only [polyOf, Option.some.injEq] at h
    subst h
    simp [PX.fn, toPoly_cons]
  | .add a b, P, h, z => by
    simp only [polyOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨Pa, ha, Pb, hb, rfl⟩ := h
    simp only [PX.fn, toPoly_add, map_add, polyOf_spec a Pa ha z, polyOf_spec b Pb hb z]
  | .mul a b, P, h, z => by
    simp only [polyOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨Pa, ha, Pb, hb, rfl⟩ := h
    simp only [PX.fn, toPoly_mul, map_mul, polyOf_spec a Pa ha z, polyOf_spec b Pb hb z]
  | .neg a, P, h, z => by
    simp only [polyOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨Pa, ha, rfl⟩ := h
    simp only [PX.fn, toPoly_neg, map_neg, polyOf_spec a Pa ha z]
  | .inv a, P, h, z => by
    simp only [polyOf] at h
    split at h
    · next c hc =>
      split_ifs at h with h0
      simp only [Option.some.injEq] at h
      subst h
      have h1 := polyOf_spec a [c] hc z
      simp only [PX.fn, h1]
      simp [toPoly_cons]
    · cases h
  | .exp _, _, h, _ => by simp [polyOf] at h
  | .log _, _, h, _ => by simp [polyOf] at h
  | .root _ _, _, h, _ => by simp [polyOf] at h
  | .sin _, _, h, _ => by simp [polyOf] at h
  | .cos _, _, h, _ => by simp [polyOf] at h
  | .atan _, _, h, _ => by simp [polyOf] at h

/-! ### The forms `α + β x + γ L + δ x L`, `L = log c` -/

/-- The value of a form. -/
def lfVal (u : ℚ × ℚ × ℚ × ℚ) (z L : ℂ) : ℂ :=
  (u.1 : ℂ) + (u.2.1 : ℂ) * z + (u.2.2.1 : ℂ) * L + (u.2.2.2 : ℂ) * (z * L)

/-- A tree that is `α + β x + γ L + δ x L` with `L = log c`. -/
def linL (c : ℚ) : PX → Option (ℚ × ℚ × ℚ × ℚ)
  | .x => some (0, 1, 0, 0)
  | .num q => some (q, 0, 0, 0)
  | .log a =>
    -- (a287) the argument is a constant tree (`3*1/(2)` for the base `3/2`), not only a numeral
    match polyOf a with
    | some [c'] => if c' = c then some (0, 0, 1, 0) else none
    | _ => none
  | .add a b => do
    let u ← linL c a
    let v ← linL c b
    pure (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)
  | .neg a => do
    let u ← linL c a
    pure (-u.1, -u.2.1, -u.2.2.1, -u.2.2.2)
  | .mul a b => do
    let u ← linL c a
    let v ← linL c b
    if u.2.1 * v.2.1 = 0 ∧ u.2.2.1 * v.2.2.1 = 0 ∧ u.2.1 * v.2.2.2 + u.2.2.2 * v.2.1 = 0 ∧
        u.2.2.1 * v.2.2.2 + u.2.2.2 * v.2.2.1 = 0 ∧ u.2.2.2 * v.2.2.2 = 0 then
      pure (u.1 * v.1, u.1 * v.2.1 + u.2.1 * v.1, u.1 * v.2.2.1 + u.2.2.1 * v.1,
        u.1 * v.2.2.2 + u.2.2.2 * v.1 + u.2.1 * v.2.2.1 + u.2.2.1 * v.2.1)
    else none
  | .inv a => do
    let u ← linL c a
    if u.1 ≠ 0 ∧ u.2.1 = 0 ∧ u.2.2.1 = 0 ∧ u.2.2.2 = 0 then pure (u.1⁻¹, 0, 0, 0) else none
  | _ => none

theorem linL_spec (c : ℚ) : ∀ (a : PX) (u : ℚ × ℚ × ℚ × ℚ), linL c a = some u →
    ∀ z : ℂ, a.fn z = lfVal u z (Complex.log (c : ℂ))
  | .x, u, h, z => by
    simp only [linL, Option.some.injEq] at h
    subst h
    simp [PX.fn, lfVal]
  | .num q, u, h, z => by
    simp only [linL, Option.some.injEq] at h
    subst h
    simp [PX.fn, lfVal]
  | .log a, u, h, z => by
    simp only [linL] at h
    split at h
    · next c' hc' =>
      split_ifs at h with hc
      simp only [Option.some.injEq] at h
      subst h
      subst hc
      have h1 := polyOf_spec a [c'] hc' z
      simp only [PX.fn, h1]
      simp [toPoly_cons, lfVal]
    · cases h
  | .add a b, u, h, z => by
    simp only [linL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ua, ha, ub, hb, rfl⟩ := h
    simp only [PX.fn, linL_spec c a ua ha z, linL_spec c b ub hb z, lfVal]
    push_cast
    ring
  | .neg a, u, h, z => by
    simp only [linL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ua, ha, rfl⟩ := h
    simp only [PX.fn, linL_spec c a ua ha z, lfVal]
    push_cast
    ring
  | .mul a b, u, h, z => by
    simp only [linL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨ua, ha, ub, hb, h⟩ := h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨a0, a1, a2, a3⟩ := ua
    obtain ⟨b0, b1, b2, b3⟩ := ub
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    simp only at h1 h2 h3 h4 h5
    have e1 : (a1 : ℂ) * b1 = 0 := by exact_mod_cast h1
    have e2 : (a2 : ℂ) * b2 = 0 := by exact_mod_cast h2
    have e3 : (a1 : ℂ) * b3 + a3 * b1 = 0 := by exact_mod_cast h3
    have e4 : (a2 : ℂ) * b3 + a3 * b2 = 0 := by exact_mod_cast h4
    have e5 : (a3 : ℂ) * b3 = 0 := by exact_mod_cast h5
    simp only [PX.fn, linL_spec c a _ ha z, linL_spec c b _ hb z, lfVal]
    push_cast
    generalize Complex.log (c : ℂ) = L
    linear_combination z ^ 2 * e1 + L ^ 2 * e2 + z ^ 2 * L * e3 + z * L ^ 2 * e4 +
      z ^ 2 * L ^ 2 * e5
  | .inv a, u, h, z => by
    simp only [linL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨ua, ha, h⟩ := h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨a0, a1, a2, a3⟩ := ua
    obtain ⟨h0, h1, h2, h3⟩ := hc
    simp only at h0 h1 h2 h3
    subst h1 h2 h3
    simp only [PX.fn, linL_spec c a _ ha z, lfVal]
    simp
  | .exp _, _, h, _ => by simp [linL] at h
  | .root _ _, _, h, _ => by simp [linL] at h
  | .sin _, _, h, _ => by simp [linL] at h
  | .cos _, _, h, _ => by simp [linL] at h
  | .atan _, _, h, _ => by simp [linL] at h

/-! ### `cos(k q)`, `sin(k q)` as polynomials in `u = tan(q/2)` over `(1 + u²)ᵏ` -/

/-- The numerators of `cos(k q)`, `sin(k q)` over `(1 + u²)ᵏ`, `u = tan(q/2)`. -/
def trigN : ℕ → CPoly ℚ × CPoly ℚ
  | 0 => ([1], [])
  | k + 1 =>
    (CPoly.sub (CPoly.mul (trigN k).1 [1, 0, -1]) (CPoly.mul (trigN k).2 [0, 2]),
      CPoly.add (CPoly.mul (trigN k).2 [1, 0, -1]) (CPoly.mul (trigN k).1 [0, 2]))

/-- `(1 + u²)ᵏ`. -/
def dpow : ℕ → CPoly ℚ
  | 0 => [1]
  | k + 1 => CPoly.mul (dpow k) [1, 0, 1]

lemma dpow_spec (u : ℂ) : ∀ k : ℕ, aeval u (toPoly (dpow k)) = (1 + u ^ 2) ^ k
  | 0 => by simp [dpow, toPoly_cons]
  | k + 1 => by
    simp only [dpow, toPoly_mul, map_mul, dpow_spec u k, pow_succ]
    simp [toPoly_cons]

lemma one_add_tan_sq {w : ℂ} (hc : Complex.cos w ≠ 0) :
    1 + (Complex.sin w / Complex.cos w) ^ 2 = 1 / Complex.cos w ^ 2 := by
  have h := Complex.sin_sq_add_cos_sq w
  field_simp
  linear_combination h

lemma trigN_spec {w u : ℂ} (hc : Complex.cos w ≠ 0) (hu : u = Complex.sin w / Complex.cos w) :
    ∀ k : ℕ, aeval u (toPoly (trigN k).1) = Complex.cos ((k : ℂ) * (2 * w)) * (1 + u ^ 2) ^ k ∧
      aeval u (toPoly (trigN k).2) = Complex.sin ((k : ℂ) * (2 * w)) * (1 + u ^ 2) ^ k
  | 0 => by simp [trigN, toPoly_cons]
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := trigN_spec hc hu k
    have hsq := Complex.sin_sq_add_cos_sq w
    have hd : 1 + u ^ 2 = 1 / Complex.cos w ^ 2 := by rw [hu]; exact one_add_tan_sq hc
    have hu2 : u ^ 2 = 1 / Complex.cos w ^ 2 - 1 := by linear_combination hd
    have h1 : Complex.cos (2 * w) * (1 + u ^ 2) = 1 - u ^ 2 := by
      rw [Complex.cos_two_mul, hd, hu2]
      field_simp
      try ring
    have h2 : Complex.sin (2 * w) * (1 + u ^ 2) = 2 * u := by
      rw [Complex.sin_two_mul, hd, hu]
      field_simp
      try ring
    have hk : ((k + 1 : ℕ) : ℂ) * (2 * w) = (k : ℂ) * (2 * w) + 2 * w := by push_cast; ring
    have p1 : aeval u (toPoly ([1, 0, -1] : CPoly ℚ)) = 1 - u ^ 2 := by
      simp [toPoly_cons]
      try ring
    have p2 : aeval u (toPoly ([0, 2] : CPoly ℚ)) = 2 * u := by
      simp [toPoly_cons]
      try ring
    constructor
    · simp only [trigN, toPoly_sub, toPoly_mul, map_sub, map_mul, ih1, ih2, p1, p2, hk,
        Complex.cos_add, pow_succ]
      linear_combination -(Complex.cos ((k : ℂ) * (2 * w)) * (1 + u ^ 2) ^ k) * h1 +
        (Complex.sin ((k : ℂ) * (2 * w)) * (1 + u ^ 2) ^ k) * h2
    · simp only [trigN, toPoly_add, toPoly_mul, map_add, map_mul, ih1, ih2, p1, p2, hk,
        Complex.sin_add, pow_succ]
      linear_combination -(Complex.sin ((k : ℂ) * (2 * w)) * (1 + u ^ 2) ^ k) * h1 -
        (Complex.cos ((k : ℂ) * (2 * w)) * (1 + u ^ 2) ^ k) * h2

/-! ### An expression in one atom as a quotient of polynomials -/

/-- An expression in the atom `k` alone, as `P/Q`. -/
def ratU (k : ℕ) : ME → Option (CPoly ℚ × CPoly ℚ)
  | .atom i => if i = k then some ([0, 1], [1]) else none
  | .cst q => some ([q], [1])
  | .add a b => do
    let pa ← ratU k a
    let pb ← ratU k b
    pure (CPoly.add (CPoly.mul pa.1 pb.2) (CPoly.mul pb.1 pa.2), CPoly.mul pa.2 pb.2)
  | .mul a b => do
    let pa ← ratU k a
    let pb ← ratU k b
    pure (CPoly.mul pa.1 pb.1, CPoly.mul pa.2 pb.2)
  | .neg a => do
    let pa ← ratU k a
    pure (CPoly.neg pa.1, pa.2)
  | .inv a => do
    let pa ← ratU k a
    pure (pa.2, pa.1)

theorem ratU_spec (f : ℕ → ℂ → ℂ) (z : ℂ) (k : ℕ) : ∀ (m : ME) (PQ : CPoly ℚ × CPoly ℚ),
    ratU k m = some PQ → (∀ D ∈ m.dens, D.pv f z ≠ 0) →
      aeval (f k z) (toPoly PQ.2) ≠ 0 ∧
        m.pv f z = aeval (f k z) (toPoly PQ.1) / aeval (f k z) (toPoly PQ.2)
  | .atom i, PQ, h, _ => by
    simp only [ratU] at h
    split_ifs at h with hi
    simp only [Option.some.injEq] at h
    subst h
    subst hi
    simp [ME.pv, toPoly_cons]
  | .cst q, PQ, h, _ => by
    simp only [ratU, Option.some.injEq] at h
    subst h
    simp [ME.pv, toPoly_cons]
  | .add a b, PQ, h, hd => by
    simp only [ratU, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨pa, ha, pb, hb, rfl⟩ := h
    obtain ⟨qa, va⟩ := ratU_spec f z k a pa ha fun D hD ↦ hd D (List.mem_append_left _ hD)
    obtain ⟨qb, vb⟩ := ratU_spec f z k b pb hb fun D hD ↦ hd D (List.mem_append_right _ hD)
    refine ⟨by simp only [toPoly_mul, map_mul]; exact mul_ne_zero qa qb, ?_⟩
    simp only [ME.pv, va, vb, toPoly_add, toPoly_mul, map_add, map_mul]
    rw [div_add_div _ _ qa qb]
    ring
  | .mul a b, PQ, h, hd => by
    simp only [ratU, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨pa, ha, pb, hb, rfl⟩ := h
    obtain ⟨qa, va⟩ := ratU_spec f z k a pa ha fun D hD ↦ hd D (List.mem_append_left _ hD)
    obtain ⟨qb, vb⟩ := ratU_spec f z k b pb hb fun D hD ↦ hd D (List.mem_append_right _ hD)
    refine ⟨by simp only [toPoly_mul, map_mul]; exact mul_ne_zero qa qb, ?_⟩
    simp only [ME.pv, va, vb, toPoly_mul, map_mul]
    rw [div_mul_div_comm]
  | .neg a, PQ, h, hd => by
    simp only [ratU, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨pa, ha, rfl⟩ := h
    obtain ⟨qa, va⟩ := ratU_spec f z k a pa ha hd
    refine ⟨qa, ?_⟩
    simp only [ME.pv, va, toPoly_neg, map_neg]
    rw [neg_div]
  | .inv a, PQ, h, hd => by
    simp only [ratU, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨pa, ha, rfl⟩ := h
    obtain ⟨qa, va⟩ := ratU_spec f z k a pa ha fun D hD ↦ hd D (List.mem_cons_of_mem _ hD)
    have h0 : a.pv f z ≠ 0 := hd a List.mem_cons_self
    rw [va] at h0
    have hp : aeval (f k z) (toPoly pa.1) ≠ 0 := fun h ↦ h0 (by rw [h, zero_div])
    refine ⟨hp, ?_⟩
    simp only [ME.pv, va]
    rw [inv_div]

/-! ### Integer powers of an atom -/

/-- `tᵏ` for an integer `k` (the same expression as `mePowZ` of the command-line tool). -/
def pz (t : ME) (k : ℤ) : ME :=
  let p := (List.range k.natAbs).foldl (fun (acc : ME) _ ↦ ME.mul acc t) (ME.cst 1)
  if k < 0 then .inv p else p

lemma foldl_pv (f : ℕ → ℂ → ℂ) (z : ℂ) (t : ME) : ∀ (l : List ℕ) (acc : ME),
    (l.foldl (fun (acc : ME) _ ↦ ME.mul acc t) acc).pv f z = acc.pv f z * t.pv f z ^ l.length
  | [], acc => by simp
  | _ :: l, acc => by
    rw [List.foldl_cons, foldl_pv f z t l]
    simp only [ME.pv, List.length_cons, pow_succ]
    ring

lemma pz_pv (f : ℕ → ℂ → ℂ) (z : ℂ) (t : ME) (k : ℤ) : (pz t k).pv f z = t.pv f z ^ k := by
  unfold pz
  simp only
  split_ifs with hk
  · simp only [ME.pv, foldl_pv, List.length_range, Rat.cast_one, one_mul]
    have : k = -(k.natAbs : ℤ) := by omega
    conv_rhs => rw [this]
    rw [zpow_neg, zpow_natCast]
  · simp only [ME.pv, foldl_pv, List.length_range, Rat.cast_one, one_mul]
    have : k = (k.natAbs : ℤ) := by omega
    conv_rhs => rw [this]
    rw [zpow_natCast]

/-! ### The table of a tower and the check -/

/-- **The table of a reading**: the atom of `L = log c` with `c`, the atom of `T = exp(x)` (or
`exp(L x)` when there is an `L`), the atom of `u = tan(q/2)` with the polynomial `q`, and the
subtrees of the input that are atoms. -/
structure Ctx where
  cL : Option (ℕ × ℚ) := none
  eT : Option ℕ := none
  uT : Option (ℕ × CPoly ℚ) := none
  tab : List (PX × ℕ) := []
  deriving Inhabited

/-- The coefficient of `x` in the exponent of `T`: `log c`, or `1`. -/
def Ctx.lam (C : Ctx) : ℂ :=
  match C.cL with
  | some kc => Complex.log (kc.2 : ℂ)
  | none => 1

/-- **The atom functions have, at `z`, the values the table says.** -/
structure AtomsOK (C : Ctx) (f : ℕ → ℂ → ℂ) (z : ℂ) : Prop where
  hx : f 0 z = z
  hL : ∀ kc, C.cL = some kc → f kc.1 z = Complex.log (kc.2 : ℂ)
  hT : ∀ kT, C.eT = some kT → f kT z = Complex.exp (C.lam * z)
  hU : ∀ kp, C.uT = some kp → ∃ w : ℂ, Complex.cos w ≠ 0 ∧
    f kp.1 z = Complex.sin w / Complex.cos w ∧ aeval z (toPoly kp.2) = 2 * w
  hTab : ∀ e ∈ C.tab, f e.2 z = e.1.fn z

/-- The check of `exp a ↦ m`: `a` is `k x` (or `k L x`) for an integer `k`, `m` is `Tᵏ`. -/
def expChk (C : Ctx) (a : PX) (m : ME) : Bool :=
  match C.eT with
  | none => false
  | some kT =>
    match C.cL with
    | none =>
      match polyOf a with
      | none => false
      | some P =>
        match trim P with
        | [z0, k] => decide (z0 = 0) && decide (k.den = 1) && decide (m = pz (.atom kT) k.num)
        | _ => false
    | some kc =>
      match linL kc.2 a with
      | none => false
      | some u =>
        decide (u.1 = 0) && decide (u.2.1 = 0) && decide (u.2.2.1 = 0) &&
          decide (u.2.2.2.den = 1) && decide (m = pz (.atom kT) u.2.2.2.num)

/-- The check of `log a ↦ m`: `a` is the constant `c` of the table, `m` is the atom `L`. -/
def logChk (C : Ctx) (a : PX) (m : ME) : Bool :=
  match C.cL with
  | none => false
  | some kc =>
    match polyOf a with
    | none => false
    | some P =>
      match trim P with
      | [c'] => decide (c' = kc.2) && decide (m = .atom kc.1)
      | _ => false

/-- The check of `sin a ↦ m` (`isSin`) or `cos a ↦ m`: `a = k q` for an integer `k`, and `m`, a
quotient `P/Q` of polynomials in `u`, satisfies `P (1 + u²)^|k| = N Q` with `N` the numerator of
`sin(k q)` or `cos(k q)`. -/
def trigChk (C : Ctx) (isSin : Bool) (a : PX) (m : ME) : Bool :=
  match C.uT with
  | none => false
  | some kp =>
    match polyOf a with
    | none => false
    | some pa =>
      match ratU kp.1 m with
      | none => false
      | some PQ =>
        let k : ℚ := (trim pa).getLastD 0 / (trim kp.2).getLastD 1
        let n := k.num.natAbs
        let N := if isSin then (if k < 0 then CPoly.neg (trigN n).2 else (trigN n).2)
          else (trigN n).1
        decide (k.den = 1) && CPoly.beq pa (CPoly.smul k kp.2) &&
          CPoly.beq (CPoly.mul PQ.1 (dpow n)) (CPoly.mul N PQ.2)

/-- The atom of a subtree in the table. -/
def hit (C : Ctx) (p : PX) (m : ME) (alt : Bool) : Bool :=
  match C.tab.find? (fun e ↦ decide (e.1 = p)) with
  | some e => decide (m = .atom e.2)
  | none => alt

/-- The two arguments of a sum. -/
def asAdd : ME → Option (ME × ME)
  | .add a b => some (a, b)
  | _ => none

/-- The two arguments of a product. -/
def asMul : ME → Option (ME × ME)
  | .mul a b => some (a, b)
  | _ => none

/-- The argument of an opposite. -/
def asNeg : ME → Option ME
  | .neg a => some a
  | _ => none

/-- The argument of an inverse. -/
def asInv : ME → Option ME
  | .inv a => some a
  | _ => none

lemma asAdd_some {m : ME} {ab : ME × ME} (h : asAdd m = some ab) : m = .add ab.1 ab.2 := by
  cases m with
  | add a b =>
    simp only [asAdd, Option.some.injEq] at h
    subst h
    rfl
  | _ => simp [asAdd] at h

lemma asMul_some {m : ME} {ab : ME × ME} (h : asMul m = some ab) : m = .mul ab.1 ab.2 := by
  cases m with
  | mul a b =>
    simp only [asMul, Option.some.injEq] at h
    subst h
    rfl
  | _ => simp [asMul] at h

lemma asNeg_some {m a : ME} (h : asNeg m = some a) : m = .neg a := by
  cases m with
  | neg a =>
    simp only [asNeg, Option.some.injEq] at h
    subst h
    rfl
  | _ => simp [asNeg] at h

lemma asInv_some {m a : ME} (h : asInv m = some a) : m = .inv a := by
  cases m with
  | inv a =>
    simp only [asInv, Option.some.injEq] at h
    subst h
    rfl
  | _ => simp [asInv] at h

/-- **The check that `m` is a translation of `p`** for the table `C`: a subtree of the table is
its atom; otherwise `x`, the numbers and the field operations are translated one for one, an
exponential, a logarithm, a sine or a cosine by `expChk`, `logChk`, `trigChk`; anything else is
refused. -/
def rd (C : Ctx) : PX → ME → Bool
  | .x, m => hit C .x m (decide (m = .atom 0))
  | .num q, m => hit C (.num q) m (decide (m = .cst q))
  | .add a b, m => hit C (.add a b) m
      (match asAdd m with
      | some ab => rd C a ab.1 && rd C b ab.2
      | none => false)
  | .mul a b, m => hit C (.mul a b) m
      (match asMul m with
      | some ab => rd C a ab.1 && rd C b ab.2
      | none => false)
  | .neg a, m => hit C (.neg a) m
      (match asNeg m with
      | some ma => rd C a ma
      | none => false)
  | .inv a, m => hit C (.inv a) m
      (match asInv m with
      | some ma => rd C a ma
      | none => false)
  | .exp a, m => hit C (.exp a) m (expChk C a m)
  | .log a, m => hit C (.log a) m (logChk C a m)
  | .sin a, m => hit C (.sin a) m (trigChk C true a m)
  | .cos a, m => hit C (.cos a) m (trigChk C false a m)
  | .root n a, m => hit C (.root n a) m false
  | .atan a, m => hit C (.atan a) m false

lemma hit_spec {C : Ctx} {p : PX} {m : ME} {alt : Bool} (h : hit C p m alt = true) :
    (∃ e ∈ C.tab, e.1 = p ∧ m = .atom e.2) ∨ alt = true := by
  unfold hit at h
  split at h
  · next e he =>
    left
    have h1 := List.find?_some he
    have h2 := List.mem_of_find?_eq_some he
    exact ⟨e, h2, by simpa using h1, by simpa using h⟩
  · exact Or.inr h

lemma den_one {k : ℚ} (h : k.den = 1) : ((k.num : ℤ) : ℂ) = (k : ℂ) := by
  have h1 : ((k.num : ℤ) : ℚ) = k := Rat.coe_int_num_of_den_eq_one h
  have h2 := congrArg (fun q : ℚ ↦ (q : ℂ)) h1
  simpa using h2

lemma expChk_spec {C : Ctx} {f : ℕ → ℂ → ℂ} {z : ℂ} (hA : AtomsOK C f z) {a : PX} {m : ME}
    (h : expChk C a m = true) : Complex.exp (a.fn z) = m.pv f z := by
  unfold expChk at h
  split at h
  · cases h
  · next kT hT =>
    have hTv := hA.hT kT hT
    split at h
    · next hL =>
      split at h
      · cases h
      · next P hP =>
        split at h
        · next z0 k hk =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨h0, hden⟩, rfl⟩ := h
          subst h0
          have h1 := polyOf_spec a P hP z
          rw [← toPoly_trim, hk] at h1
          have h2 : a.fn z = (k.num : ℂ) * z := by
            rw [h1, den_one hden]
            simp [toPoly_cons]
            try ring
          rw [pz_pv, h2]
          change _ = f kT z ^ k.num
          rw [hTv, Ctx.lam, hL, one_mul, Complex.exp_int_mul]
        · cases h
    · next kc hL =>
      split at h
      · cases h
      · next u hu =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, hden⟩, rfl⟩ := h
        have h3 := linL_spec kc.2 a u hu z
        obtain ⟨u0, u1, u2, u3⟩ := u
        simp only at h0 h1 h2 hden
        subst h0 h1 h2
        have h4 : a.fn z = (u3.num : ℂ) * (Complex.log (kc.2 : ℂ) * z) := by
          rw [h3, den_one hden]
          simp only [lfVal]
          push_cast
          ring
        rw [pz_pv, h4]
        change _ = f kT z ^ u3.num
        rw [hTv, Ctx.lam, hL, Complex.exp_int_mul]

lemma logChk_spec {C : Ctx} {f : ℕ → ℂ → ℂ} {z : ℂ} (hA : AtomsOK C f z) {a : PX} {m : ME}
    (h : logChk C a m = true) : Complex.log (a.fn z) = m.pv f z := by
  unfold logChk at h
  split at h
  · cases h
  · next kc hL =>
    split at h
    · cases h
    · next P hP =>
      split at h
      · next c' hk =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h1 := polyOf_spec a P hP z
        rw [← toPoly_trim, hk] at h1
        have h2 : a.fn z = (kc.2 : ℂ) := by
          rw [h1]
          simp [toPoly_cons]
        rw [h2]
        exact (hA.hL kc hL).symm
      · cases h

lemma trigChk_spec {C : Ctx} {f : ℕ → ℂ → ℂ} {z : ℂ} (hA : AtomsOK C f z) {isSin : Bool}
    {a : PX} {m : ME} (h : trigChk C isSin a m = true) (hd : ∀ D ∈ m.dens, D.pv f z ≠ 0) :
    (if isSin then Complex.sin (a.fn z) else Complex.cos (a.fn z)) = m.pv f z := by
  unfold trigChk at h
  split at h
  · cases h
  · next kp hU =>
    obtain ⟨w, hc, hu, hq⟩ := hA.hU kp hU
    split at h
    · cases h
    · next pa hpa =>
      split at h
      · cases h
      · next PQ hPQ =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hden, hb1⟩, hb2⟩ := h
        set k : ℚ := (trim pa).getLastD 0 / (trim kp.2).getLastD 1 with hk
        set n := k.num.natAbs with hn
        set u := f kp.1 z with hu'
        obtain ⟨hQ, hm⟩ := ratU_spec f z kp.1 m PQ hPQ hd
        have ha : a.fn z = (k.num : ℂ) * (2 * w) := by
          rw [polyOf_spec a pa hpa z, (CPoly.beq_iff _ _).mp hb1, toPoly_smul, map_mul, hq,
            den_one hden]
          simp
        have hD : aeval u (toPoly (dpow n)) ≠ 0 := by
          rw [dpow_spec, hu, one_add_tan_sq hc]
          exact pow_ne_zero _ (one_div_ne_zero (pow_ne_zero _ hc))
        obtain ⟨t1, t2⟩ := trigN_spec hc hu n
        have hb2' := congrArg (fun P ↦ aeval u P) ((CPoly.beq_iff _ _).mp hb2)
        simp only [toPoly_mul, map_mul] at hb2'
        rw [hm]
        rw [eq_div_iff hQ]
        have key : ∀ N : ℂ, aeval u (toPoly PQ.1) * aeval u (toPoly (dpow n)) =
            N * aeval u (toPoly (dpow n)) * aeval u (toPoly PQ.2) →
            N * aeval u (toPoly PQ.2) = aeval u (toPoly PQ.1) := by
          intro N hN
          have := mul_right_cancel₀ hD (by linear_combination hN :
            aeval u (toPoly PQ.1) * aeval u (toPoly (dpow n)) =
              N * aeval u (toPoly PQ.2) * aeval u (toPoly (dpow n)))
          exact this.symm
        have hD' := dpow_spec u n
        rcases lt_or_ge k 0 with hneg | hpos
        · have hnum : k.num < 0 := Rat.num_neg.mpr hneg
          have hkn : (k.num : ℂ) = -(n : ℂ) := by
            have : k.num = -(n : ℤ) := by omega
            rw [this]; push_cast; ring
          rw [ha, hkn, neg_mul]
          cases isSin
          · simp only [Bool.false_eq_true, ↓reduceIte] at hb2' ⊢
            rw [Complex.cos_neg]
            apply key
            rw [hb2', t1, hD']
          · simp only [↓reduceIte] at hb2' ⊢
            rw [ite_eq_left hneg] at hb2'
            simp only [toPoly_neg, map_neg] at hb2'
            rw [Complex.sin_neg]
            apply key
            rw [hb2', t2, hD']
            ring
        · have hnum : 0 ≤ k.num := Rat.num_nonneg.mpr hpos
          have hkn : (k.num : ℂ) = (n : ℂ) := by
            have : k.num = (n : ℤ) := by omega
            rw [this]; push_cast; ring
          rw [ha, hkn]
          cases isSin
          · simp only [Bool.false_eq_true, ↓reduceIte] at hb2' ⊢
            apply key
            rw [hb2', t1, hD']
          · simp only [↓reduceIte] at hb2' ⊢
            rw [ite_eq_right (not_lt.mpr hpos)] at hb2'
            apply key
            rw [hb2', t2, hD']

/-- **A checked translation is the function of the tree**: at every point where the atom
functions have the values the table says and no denominator of `m` vanishes. -/
theorem rd_spec {C : Ctx} {f : ℕ → ℂ → ℂ} {z : ℂ} (hA : AtomsOK C f z) :
    ∀ (p : PX) (m : ME), rd C p m = true → (∀ D ∈ m.dens, D.pv f z ≠ 0) → p.fn z = m.pv f z := by
  have tabc : ∀ (p : PX) (m : ME), (∃ e ∈ C.tab, e.1 = p ∧ m = .atom e.2) →
      p.fn z = m.pv f z := by
    rintro p m ⟨e, he, rfl, rfl⟩
    exact (hA.hTab e he).symm
  intro p
  induction p with
  | x =>
    intro m h _
    rw [rd] at h
    rcases hit_spec h with h1 | h1 <;> clear h
    · exact tabc _ _ h1
    · simp only [decide_eq_true_eq] at h1
      subst h1
      exact hA.hx.symm
  | num q =>
    intro m h _
    rw [rd] at h
    rcases hit_spec h with h1 | h1 <;> clear h
    · exact tabc _ _ h1
    · simp only [decide_eq_true_eq] at h1
      subst h1
      rfl
  | add a b iha ihb =>
    intro m h hd
    rw [rd] at h
    rcases hit_spec h with h1 | h1 <;> clear h
    · exact tabc _ _ h1
    · split at h1
      · next ab hab =>
        have hm := asAdd_some hab
        subst hm
        simp only [Bool.and_eq_true] at h1
        change a.fn z + b.fn z = ab.1.pv f z + ab.2.pv f z
        rw [iha ab.1 h1.1 fun D hD ↦ hd D (List.mem_append_left _ hD),
          ihb ab.2 h1.2 fun D hD ↦ hd D (List.mem_append_right _ hD)]
      · cases h1
  | mul a b iha ihb =>
    intro m h hd
    rw [rd] at h
    rcases hit_spec h with h1 | h1 <;> clear h
    · exact tabc _ _ h1
    · split at h1
      · next ab hab =>
        have hm := asMul_some hab
        subst hm
        simp only [Bool.and_eq_true] at h1
        change a.fn z * b.fn z = ab.1.pv f z * ab.2.pv f z
        rw [iha ab.1 h1.1 fun D hD ↦ hd D (List.mem_append_left _ hD),
          ihb ab.2 h1.2 fun D hD ↦ hd D (List.mem_append_right _ hD)]
      · cases h1
  | neg a iha =>
    intro m h hd
    rw [rd] at h
    rcases hit_spec h with h1 | h1 <;> clear h
    · exact tabc _ _ h1
    · split at h1
      · next ma hma =>
        have hm := asNeg_some hma
        subst hm
        change -a.fn z = -ma.pv f z
        rw [iha ma h1 hd]
      · cases h1
  | inv a iha =>
    intro m h hd
    rw [rd] at h
    rcases hit_spec h with h1 | h1 <;> clear h
    · exact tabc _ _ h1
    · split at h1
      · next ma hma =>
        have hm := asInv_some hma
        subst hm
        change (a.fn z)⁻¹ = (ma.pv f z)⁻¹
        rw [iha ma h1 fun D hD ↦ hd D (List.mem_cons_of_mem _ hD)]
      · cases h1
  | exp a _ =>
    intro m h _
    rw [rd] at h
    rcases hit_spec h with h1 | h1 <;> clear h
    · exact tabc _ _ h1
    · exact expChk_spec hA h1
  | log a _ =>
    intro m h _
    rw [rd] at h
    rcases hit_spec h with h1 | h1 <;> clear h
    · exact tabc _ _ h1
    · exact logChk_spec hA h1
  | root n a _ =>
    intro m h _
    rw [rd] at h
    rcases hit_spec h with h1 | h1 <;> clear h
    · exact tabc _ _ h1
    · cases h1
  | sin a _ =>
    intro m h hd
    rw [rd] at h
    rcases hit_spec h with h1 | h1 <;> clear h
    · exact tabc _ _ h1
    · exact trigChk_spec hA (isSin := true) h1 hd
  | cos a _ =>
    intro m h hd
    rw [rd] at h
    rcases hit_spec h with h1 | h1 <;> clear h
    · exact tabc _ _ h1
    · exact trigChk_spec hA (isSin := false) h1 hd
  | atan a _ =>
    intro m h _
    rw [rd] at h
    rcases hit_spec h with h1 | h1 <;> clear h
    · exact tabc _ _ h1
    · cases h1

end GenAnti.T285
