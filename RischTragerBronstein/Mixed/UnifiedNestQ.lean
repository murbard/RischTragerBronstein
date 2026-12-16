import RischTragerBronstein.Mixed.UnifiedTwRead

/-!
# A root of `ℓ₀ + ℓ₁ x + c √q` over a conic, read in a new variable (a137)

`y = √q`, `q = a₂x² + a₁x + a₀` (`a₂ ≠ 0`), and `w = ⁿ√(ℓ₀ + ℓ₁x + c y)` (`n ≥ 2`, `c ≠ 0`):
`√(x + √(2x² − 3x − 3))`, `√(√(−x² − 2) + 3)`, `∛(x + √(x² + 3x + 3))/x`. The curve
`(wⁿ − ℓ₀ − ℓ₁x)² = c² q(x)` is of degree two in `x`:

  `A x² − B(w) x + C(w) = 0`, `A = ℓ₁² − c²a₂`, `B = 2ℓ₁(wⁿ − ℓ₀) + c²a₁`, `C = (wⁿ − ℓ₀)² − c²a₀`,

so for `A ≠ 0` the element `s = 2A x − B(w)` satisfies `s² = Δ(w) = B² − 4AC` (a polynomial of
degree `2n` in `w`) and `x = (B(w) + s)/(2A)`, `y = (wⁿ − ℓ₀ − ℓ₁x)/c`: the field
`ℚ(x, y, w)` is `ℚ(w, s)`, **one square root over `ℚ(w)`** (genus `n − 1` at most). For the
derivation `(1/w′) d/dx` the element `w` is a variable; `dx/dw = 2n wⁿ⁻¹ y/(2ℓ₁y + c q′(x))`.

`nqRun D`: an integrand whose only nodes are `y` and `w` (any rational expression in `x`, `y`,
`w`) is read in `w` (`nqSig`: `x ↦ (B + s)/(2A)`, `y ↦ (wⁿ − ℓ₀ − ℓ₁x)/c`, `w ↦ w`), times
`dx/dw`, and decided by any decider `D` correct in the shape of `uDecideS_spec` (`UOK`):
`nqRun_ok`, `nqDecide_ok`. The non-vanishing of `y`, `w` and of `2ℓ₁y + c q′(x)` comes from
`x′ = 1` (a nonzero quadratic polynomial does not vanish at `x`: `quad_ne`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

namespace Uni

open UE CPoly Biquad

/-! ### The radicand of `w`: `P(x) + C(x) y` -/

/-- An expression in `x` and `y = yN` (no other node, `y` to the first power at most), as
`P(x) + C(x) y`. -/
def linY (yN : UE) : UE → Option (CPoly ℚ × CPoly ℚ)
  | .x => some ([0, 1], [])
  | .cst q => some ([q], [])
  | .add a b =>
    match linY yN a, linY yN b with
    | some (p₁, c₁), some (p₂, c₂) => some (CPoly.add p₁ p₂, CPoly.add c₁ c₂)
    | _, _ => none
  | .mul a b =>
    match linY yN a, linY yN b with
    | some (p₁, c₁), some (p₂, c₂) =>
      if CPoly.trim c₂ = [] then some (CPoly.mul p₁ p₂, CPoly.mul c₁ p₂)
      else if CPoly.trim c₁ = [] then some (CPoly.mul p₁ p₂, CPoly.mul p₁ c₂)
      else none
    | _, _ => none
  | .neg a =>
    match linY yN a with
    | some (p, c) => some (CPoly.mul [-1] p, CPoly.mul [-1] c)
    | none => none
  | .inv _ => none
  | .root n a => if UE.root n a = yN then some ([], [1]) else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

section Val

variable {F : Type*} [Field F] [CharZero F]

lemma nq_P_trim (x : F) (p : CPoly ℚ) : P x (CPoly.trim p) = P x p := by
  unfold P; rw [toPoly_trim]

lemma nq_P_nil (x : F) : P x ([] : CPoly ℚ) = 0 := by simp [P, CPoly.toPoly]

lemma nq_P_trim_nil (x : F) (p : CPoly ℚ) (h : CPoly.trim p = []) : P x p = 0 := by
  rw [← nq_P_trim, h, nq_P_nil]

lemma nq_P2 (x : F) (a b : ℚ) : P x [a, b] = (a : F) + b * x := by
  simp only [P, CPoly.toPoly]; simp; try ring

lemma nq_P3 (x : F) (a b c : ℚ) : P x [a, b, c] = (a : F) + b * x + c * x ^ 2 := by
  simp only [P, CPoly.toPoly]; simp; try ring

lemma nq_P_neg (x : F) (p : CPoly ℚ) : P x (CPoly.mul [-1] p) = -P x p := by
  rw [P_mul, P_cst]; push_cast; ring

lemma linY_val (x : F) (ρ : UE → F) (yN : UE) :
    ∀ (a : UE) (p c : CPoly ℚ), linY yN a = some (p, c) →
      UE.val x ρ a = P x p + P x c * ρ yN
  | .x, p, c, h => by
    simp only [linY, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [P_X, nq_P_nil]; simp [UE.val]
  | .cst q, p, c, h => by
    simp only [linY, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [P_cst, nq_P_nil]; simp [UE.val]
  | .add a b, p, c, h => by
    simp only [linY] at h
    cases ha : linY yN a with
    | none => simp [ha] at h
    | some pa =>
      cases hb : linY yN b with
      | none => simp [ha, hb] at h
      | some pb =>
        obtain ⟨p₁, c₁⟩ := pa
        obtain ⟨p₂, c₂⟩ := pb
        simp only [ha, hb, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [UE.val, linY_val x ρ yN a p₁ c₁ ha, linY_val x ρ yN b p₂ c₂ hb, P_add, P_add]
        ring
  | .mul a b, p, c, h => by
    simp only [linY] at h
    cases ha : linY yN a with
    | none => simp [ha] at h
    | some pa =>
      cases hb : linY yN b with
      | none => simp [ha, hb] at h
      | some pb =>
        obtain ⟨p₁, c₁⟩ := pa
        obtain ⟨p₂, c₂⟩ := pb
        simp only [ha, hb] at h
        rw [UE.val, linY_val x ρ yN a p₁ c₁ ha, linY_val x ρ yN b p₂ c₂ hb]
        split_ifs at h with h2 h1
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [P_mul, P_mul, nq_P_trim_nil x c₂ h2]
          ring
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [P_mul, P_mul, nq_P_trim_nil x c₁ h1]
          ring
  | .neg a, p, c, h => by
    simp only [linY] at h
    cases ha : linY yN a with
    | none => simp [ha] at h
    | some pa =>
      obtain ⟨p₁, c₁⟩ := pa
      simp only [ha, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [UE.val, linY_val x ρ yN a p₁ c₁ ha, nq_P_neg, nq_P_neg]
      ring
  | .inv a, p, c, h => by simp [linY] at h
  | .root k a, p, c, h => by
    simp only [linY] at h
    split_ifs at h with hk
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [nq_P_nil, P_cst, ← hk]
    simp [UE.val]
  | .exp a, p, c, h => by simp [linY] at h
  | .log a, p, c, h => by simp [linY] at h
  | .atan a, p, c, h => by simp [linY] at h

end Val

/-! ### The reading in `w` -/

/-- **The reading**: `x ↦ X`, `y ↦ Y`, `w ↦ w` (the new variable); no other node. -/
def nqSig (yN wN X Y : UE) : UE → Option UE
  | .x => some X
  | .cst q => some (.cst q)
  | .add a b =>
    match nqSig yN wN X Y a, nqSig yN wN X Y b with
    | some a', some b' => some (.add a' b')
    | _, _ => none
  | .mul a b =>
    match nqSig yN wN X Y a, nqSig yN wN X Y b with
    | some a', some b' => some (.mul a' b')
    | _, _ => none
  | .neg a => (nqSig yN wN X Y a).map .neg
  | .inv a => (nqSig yN wN X Y a).map .inv
  | .root n a => if UE.root n a = yN then some Y else if UE.root n a = wN then some .x else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

lemma nqSig_nodes (yN wN X Y : UE) : ∀ (e e' : UE), nqSig yN wN X Y e = some e' →
    ∀ m ∈ e'.nodes, m ∈ X.nodes ∨ m ∈ Y.nodes
  | .x, e', h, m, hm => by
    simp only [nqSig, Option.some.injEq] at h; subst h; exact Or.inl hm
  | .cst q, e', h, m, hm => by
    simp only [nqSig, Option.some.injEq] at h; subst h; simp [UE.nodes] at hm
  | .add a b, e', h, m, hm => by
    simp only [nqSig] at h
    cases ha : nqSig yN wN X Y a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : nqSig yN wN X Y b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp only [UE.nodes, List.mem_append] at hm
        rcases hm with hm | hm
        · exact nqSig_nodes yN wN X Y a a' ha m hm
        · exact nqSig_nodes yN wN X Y b b' hb m hm
  | .mul a b, e', h, m, hm => by
    simp only [nqSig] at h
    cases ha : nqSig yN wN X Y a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : nqSig yN wN X Y b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp only [UE.nodes, List.mem_append] at hm
        rcases hm with hm | hm
        · exact nqSig_nodes yN wN X Y a a' ha m hm
        · exact nqSig_nodes yN wN X Y b b' hb m hm
  | .neg a, e', h, m, hm => by
    simp only [nqSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact nqSig_nodes yN wN X Y a a' ha m hm
  | .inv a, e', h, m, hm => by
    simp only [nqSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact nqSig_nodes yN wN X Y a a' ha m hm
  | .root k a, e', h, m, hm => by
    simp only [nqSig] at h
    split_ifs at h
    · simp only [Option.some.injEq] at h; subst h; exact Or.inr hm
    · simp only [Option.some.injEq] at h; subst h; simp [UE.nodes] at hm
  | .exp _, e', h, _, _ => by simp [nqSig] at h
  | .log _, e', h, _, _ => by simp [nqSig] at h
  | .atan _, e', h, _, _ => by simp [nqSig] at h

lemma nqSig_val {F : Type*} [Field F] (x w : F) (ρ ρ' : UE → F) (yN wN X Y : UE)
    (hX : UE.val w ρ' X = x) (hY : UE.val w ρ' Y = ρ yN) (hW : ρ wN = w) :
    ∀ (e e' : UE), nqSig yN wN X Y e = some e' → UE.val w ρ' e' = UE.val x ρ e
  | .x, e', h => by
    simp only [nqSig, Option.some.injEq] at h; subst h; exact hX
  | .cst q, e', h => by
    simp only [nqSig, Option.some.injEq] at h; subst h; rfl
  | .add a b, e', h => by
    simp only [nqSig] at h
    cases ha : nqSig yN wN X Y a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : nqSig yN wN X Y b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp only [UE.val, nqSig_val x w ρ ρ' yN wN X Y hX hY hW a a' ha,
          nqSig_val x w ρ ρ' yN wN X Y hX hY hW b b' hb]
  | .mul a b, e', h => by
    simp only [nqSig] at h
    cases ha : nqSig yN wN X Y a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : nqSig yN wN X Y b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp only [UE.val, nqSig_val x w ρ ρ' yN wN X Y hX hY hW a a' ha,
          nqSig_val x w ρ ρ' yN wN X Y hX hY hW b b' hb]
  | .neg a, e', h => by
    simp only [nqSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, nqSig_val x w ρ ρ' yN wN X Y hX hY hW a a' ha]
  | .inv a, e', h => by
    simp only [nqSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, nqSig_val x w ρ ρ' yN wN X Y hX hY hW a a' ha]
  | .root k a, e', h => by
    simp only [nqSig] at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq] at h; subst h
      rw [hY, ← h1]; rfl
    · simp only [Option.some.injEq] at h; subst h
      show w = ρ (UE.root k a)
      rw [h2, hW]
  | .exp _, e', h => by simp [nqSig] at h
  | .log _, e', h => by simp [nqSig] at h
  | .atan _, e', h => by simp [nqSig] at h

/-! ### The data and the expressions in `w` -/

/-- `q = a₀ + a₁x + a₂x²`, `wⁿ = ℓ₀ + ℓ₁x + c y`. -/
structure NQD where
  a0 : ℚ
  a1 : ℚ
  a2 : ℚ
  l0 : ℚ
  l1 : ℚ
  c : ℚ
  n : ℕ

/-- `A = ℓ₁² − c²a₂`. -/
def NQD.A (d : NQD) : ℚ := d.l1 ^ 2 - d.c ^ 2 * d.a2

/-- The `k`-th power of a polynomial. -/
def cpPow (p : CPoly ℚ) : ℕ → CPoly ℚ
  | 0 => [1]
  | k + 1 => CPoly.mul (cpPow p k) p

lemma P_cpPow {F : Type*} [Field F] [CharZero F] (w : F) (p : CPoly ℚ) :
    ∀ k : ℕ, P w (cpPow p k) = P w p ^ k
  | 0 => by simp [cpPow, P_cst]
  | k + 1 => by rw [cpPow, P_mul, P_cpPow w p k, pow_succ]

/-- `U = wⁿ − ℓ₀`. -/
def NQD.U (d : NQD) : CPoly ℚ := CPoly.add (cpPow [0, 1] d.n) [-d.l0]
/-- `B = 2ℓ₁U + c²a₁`. -/
def NQD.B (d : NQD) : CPoly ℚ := CPoly.add (CPoly.mul [2 * d.l1] d.U) [d.c ^ 2 * d.a1]
/-- `C = U² − c²a₀`. -/
def NQD.C (d : NQD) : CPoly ℚ := CPoly.add (CPoly.mul d.U d.U) [-(d.c ^ 2 * d.a0)]
/-- `Δ = B² − 4AC`. -/
def NQD.Dl (d : NQD) : CPoly ℚ := CPoly.add (CPoly.mul d.B d.B) (CPoly.mul [-4 * d.A] d.C)

/-- `s = √Δ(w)`. -/
def NQD.S (d : NQD) : UE := .root 2 (twPolyUE (CPoly.trim d.Dl))
/-- `x = (B(w) + s)/(2A)`. -/
def NQD.X (d : NQD) : UE := .mul (.add (twPolyUE (CPoly.trim d.B)) d.S) (.cst (1 / (2 * d.A)))
/-- `y = (wⁿ − ℓ₀ − ℓ₁x)/c`. -/
def NQD.Y (d : NQD) : UE :=
  .mul (.add (twPolyUE (CPoly.trim d.U)) (.neg (.mul (.cst d.l1) d.X))) (.cst (1 / d.c))
/-- `dx/dw = 2n wⁿ⁻¹ y/(2ℓ₁y + c(2a₂x + a₁))`. -/
def NQD.DX (d : NQD) : UE :=
  .mul (.mul (.cst (2 * d.n)) (.mul (twPolyUE (CPoly.trim (cpPow [0, 1] (d.n - 1)))) d.Y))
    (.inv (.add (.mul (.cst (2 * d.l1)) d.Y) (.mul (.cst d.c) (.add (.mul (.cst (2 * d.a2)) d.X)
      (.cst d.a1)))))

lemma NQD.X_nodes (d : NQD) : d.X.nodes = [d.S] := by
  simp [NQD.X, NQD.S, UE.nodes, twPolyUE_nodes]

lemma NQD.Y_nodes (d : NQD) : d.Y.nodes = [d.S] := by
  simp [NQD.Y, NQD.X, NQD.S, UE.nodes, twPolyUE_nodes]

lemma NQD.S_mem_DX (d : NQD) : d.S ∈ d.DX.nodes := by
  simp [NQD.DX, NQD.Y, NQD.X, NQD.S, UE.nodes, twPolyUE_nodes]

/-! ### `A = 0`: the field is `ℚ(w)` -/

/-- `x = C(w)/B(w)`. -/
def NQD.X0 (d : NQD) : UE := .mul (twPolyUE (CPoly.trim d.C)) (.inv (twPolyUE (CPoly.trim d.B)))
/-- `y = (wⁿ − ℓ₀ − ℓ₁x)/c`. -/
def NQD.Y0 (d : NQD) : UE :=
  .mul (.add (twPolyUE (CPoly.trim d.U)) (.neg (.mul (.cst d.l1) d.X0))) (.cst (1 / d.c))
/-- `dx/dw`. -/
def NQD.DX0 (d : NQD) : UE :=
  .mul (.mul (.cst (2 * d.n)) (.mul (twPolyUE (CPoly.trim (cpPow [0, 1] (d.n - 1)))) d.Y0))
    (.inv (.add (.mul (.cst (2 * d.l1)) d.Y0) (.mul (.cst d.c) (.add (.mul (.cst (2 * d.a2)) d.X0)
      (.cst d.a1)))))

lemma NQD.X0_nodes (d : NQD) : d.X0.nodes = [] := by
  simp [NQD.X0, UE.nodes, twPolyUE_nodes]

lemma NQD.Y0_nodes (d : NQD) : d.Y0.nodes = [] := by
  simp [NQD.Y0, NQD.X0, UE.nodes, twPolyUE_nodes]

lemma NQD.DX0_nodes (d : NQD) : d.DX0.nodes = [] := by
  simp [NQD.DX0, NQD.Y0, NQD.X0, UE.nodes, twPolyUE_nodes]

/-- Three rational numbers not all zero. -/
def nz3 (α β γ : ℚ) : Bool := decide (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0)

/-- The checks for `A = 0`: `w ≠ 0`, `2ℓ₁y + c q′(x) ≠ 0` and `B(w) ≠ 0` from quadratics in `x`
with a nonzero coefficient. -/
def nqChk0 (d : NQD) (q p cc : CPoly ℚ) : Bool :=
  decide (CPoly.trim q = CPoly.trim [d.a0, d.a1, d.a2]) &&
    decide (CPoly.trim p = CPoly.trim [d.l0, d.l1]) && decide (CPoly.trim cc = CPoly.trim [d.c]) &&
    decide (d.a2 ≠ 0) && decide (d.c ≠ 0) && decide (d.A = 0) && decide (2 ≤ d.n) &&
    nz3 (-d.A) (d.c ^ 2 * d.a1 - 2 * d.l0 * d.l1) (d.c ^ 2 * d.a0 - d.l0 ^ 2) &&
    nz3 (4 * d.a2 * d.A) (4 * d.l1 ^ 2 * d.a1 - 4 * d.c ^ 2 * d.a2 * d.a1)
      (4 * d.l1 ^ 2 * d.a0 - d.c ^ 2 * d.a1 ^ 2) &&
    nz3 (4 * d.l1 ^ 2 * d.c ^ 2 * d.a2 - 4 * d.l1 ^ 4) 0
      (4 * d.l1 ^ 2 * d.c ^ 2 * d.a0 - d.c ^ 4 * d.a1 ^ 2)

/-- The data read from `q`, `ℓ₀ + ℓ₁x`, `c` and `n`. -/
def nqData (q p cc : CPoly ℚ) (n : ℕ) : NQD :=
  ⟨(CPoly.trim q).getD 0 0, (CPoly.trim q).getD 1 0, (CPoly.trim q).getD 2 0,
    (CPoly.trim p).getD 0 0, (CPoly.trim p).getD 1 0, (CPoly.trim cc).getD 0 0, n⟩

/-- The checks on the data. -/
def nqChk (d : NQD) (q p cc : CPoly ℚ) : Bool :=
  decide (CPoly.trim q = CPoly.trim [d.a0, d.a1, d.a2]) &&
    decide (CPoly.trim p = CPoly.trim [d.l0, d.l1]) && decide (CPoly.trim cc = CPoly.trim [d.c]) &&
    decide (d.a2 ≠ 0) && decide (d.c ≠ 0) && decide (d.A ≠ 0) && decide (2 ≤ d.n)

/-- **The decision in `w`** for `y = √a0U`, `w = ⁿ√a1U`. -/
def nqRun (D : UE → Option Bool) (a0U : UE) (n : ℕ) (a1U : UE) (e : UE) : Option Bool :=
  match polyOf a0U, linY (.root 2 a0U) a1U with
  | some q, some (p, cc) =>
    if nqChk (nqData q p cc n) q p cc && decide (UE.root 2 a0U ∈ e.nodes) &&
        decide (UE.root n a1U ∈ e.nodes) &&
        e.nodes.all (fun m ↦ decide (m = .root 2 a0U) || decide (m = .root n a1U)) then
      (nqSig (.root 2 a0U) (.root n a1U) (nqData q p cc n).X (nqData q p cc n).Y e).bind
        fun e' ↦ D (.mul (nqData q p cc n).DX e')
    else none
  | _, _ => none

/-- **The decision in `w` when `A = 0`**: `x = C(w)/B(w)`, an expression in `w` alone. -/
def nqRun0 (D : UE → Option Bool) (a0U : UE) (n : ℕ) (a1U : UE) (e : UE) : Option Bool :=
  match polyOf a0U, linY (.root 2 a0U) a1U with
  | some q, some (p, cc) =>
    if nqChk0 (nqData q p cc n) q p cc && decide (UE.root 2 a0U ∈ e.nodes) &&
        decide (UE.root n a1U ∈ e.nodes) &&
        e.nodes.all (fun m ↦ decide (m = .root 2 a0U) || decide (m = .root n a1U)) then
      (nqSig (.root 2 a0U) (.root n a1U) (nqData q p cc n).X0 (nqData q p cc n).Y0 e).bind
        fun e' ↦ D (.mul (nqData q p cc n).DX0 e')
    else none
  | _, _ => none

/-- The candidates `y`, `w` (untrusted: `nqRun` checks them). -/
def nqFind (e : UE) : Option (UE × ℕ × UE) :=
  e.nodes.findSome? fun m ↦
    match m with
    | .root 2 a0 =>
      match polyOf a0 with
      | some q =>
        if (CPoly.trim q).length = 3 then
          e.nodes.findSome? fun m2 ↦
            match m2 with
            | .root k a1 =>
              if 2 ≤ k && (linY (.root 2 a0) a1).isSome && m2 != m then some (a0, k, a1) else none
            | _ => none
        else none
      | none => none
    | _ => none

/-- **The decision**: the candidates, then `nqRun`. -/
def nqDecide (D : UE → Option Bool) (e : UE) : Option Bool :=
  (nqFind e).bind fun t ↦ (nqRun D t.1 t.2.1 t.2.2 e).orElse fun _ ↦ nqRun0 D t.1 t.2.1 t.2.2 e

/-! ### Correctness -/

section Deriv

variable {F : Type*} [Field F] [CharZero F] [Differential F]

/-- A nonzero quadratic polynomial does not vanish at `x` when `x′ = 1`. -/
lemma quad_ne (x : F) (hx : x′ = 1) (α β γ : ℚ) (hα : α ≠ 0) :
    (α : F) * x ^ 2 + β * x + γ ≠ 0 := by
  intro h0
  have h1 : ((α : F) * x ^ 2 + β * x + γ)′ = 0 := by rw [h0]; simp
  rw [map_add, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, hx,
    deriv_ratCast_L, deriv_ratCast_L, deriv_ratCast_L] at h1
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, mul_one] at h1
  have h2 : (2 * (α : F) * x + β)′ = 0 := by
    rw [show 2 * (α : F) * x + β = 0 by linear_combination h1]; simp
  rw [map_add, Derivation.leibniz, hx, deriv_ratCast_L] at h2
  have h3 : (2 * (α : F))′ = 0 := by
    rw [Derivation.leibniz, deriv_ratCast_L]
    have : ((2 : F))′ = 0 := by
      have := deriv_ratCast_L (L := F) 2; simpa using this
    rw [this]; simp
  rw [h3] at h2
  simp only [smul_eq_mul, mul_one, add_zero] at h2
  have : (α : F) = 0 := by linear_combination h2 / 2
  exact hα (by exact_mod_cast this)

/-- A quadratic polynomial with a nonzero coefficient does not vanish at `x` when `x′ = 1`. -/
lemma quad_ne' (x : F) (hx : x′ = 1) (α β γ : ℚ) (h : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) :
    (α : F) * x ^ 2 + β * x + γ ≠ 0 := by
  by_cases hα : α = 0
  · subst hα
    intro h0
    have h1 : ((((0 : ℚ) : F) * x ^ 2 + β * x + γ))′ = 0 := by rw [h0]; simp
    rw [map_add, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, hx,
      deriv_ratCast_L, deriv_ratCast_L, deriv_ratCast_L] at h1
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, mul_one, Rat.cast_zero,
      zero_mul, zero_add] at h1
    have hβ : β = 0 := by exact_mod_cast h1
    subst hβ
    have hγ : (γ : F) = 0 := by simpa using h0
    have hγ' : γ = 0 := by exact_mod_cast hγ
    subst hγ'
    simp at h
  · exact quad_ne x hx α β γ hα

end Deriv

universe u

set_option maxHeartbeats 6400000 in
-- the values, the non-vanishing, the rescaled derivation, the generation
/-- **`nqRun` is correct** for every correct `D`. -/
theorem nqRun_ok (D : UE → Option Bool) (hD : UOK D) (a0U : UE) (n : ℕ) (a1U : UE) :
    UOK (nqRun D a0U n a1U) := by
  intro e ans h K F _ _ _ _ dF _ _ _ hC hconst x ρ hx hR hG
  unfold nqRun at h
  cases hq : polyOf a0U with
  | none => simp [hq] at h
  | some q =>
  cases hl : linY (.root 2 a0U) a1U with
  | none => simp [hq, hl] at h
  | some pc =>
  obtain ⟨p, cc⟩ := pc
  simp only [hq, hl] at h
  split_ifs at h with hchk
  generalize hdd : nqData q p cc n = d at h hchk
  have hdn : d.n = n := by rw [← hdd]; rfl
  simp only [nqChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq3, hp2⟩, hc1⟩, ha2⟩, hc0⟩, hA0⟩, hn2⟩, hyN⟩, hwN⟩, hall⟩ := hchk
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  -- the values of `q`, `ℓ₀ + ℓ₁ x + c y`
  set y : F := ρ (.root 2 a0U) with hyd
  set w : F := ρ (.root n a1U) with hwd
  have hy2 : y ^ 2 = d.a0 + d.a1 * x + d.a2 * x ^ 2 := by
    have h1 := hR.1 2 a0U hyN
    rw [polyOf_val x ρ a0U q hq, ← nq_P_trim, hq3, nq_P_trim, nq_P3] at h1
    rw [h1]
  have hwn : w ^ n = d.l0 + d.l1 * x + d.c * y := by
    have h1 := hR.1 n a1U hwN
    rw [linY_val x ρ _ a1U p cc hl, ← nq_P_trim x p, hp2, nq_P_trim, ← nq_P_trim x cc, hc1,
      nq_P_trim, nq_P2, P_cst] at h1
    rw [h1]
  have hA : (d.A : F) = (d.l1 : F) ^ 2 - (d.c : F) ^ 2 * d.a2 := by
    simp [NQD.A]
  have hA0' : (d.A : F) ≠ 0 := by exact_mod_cast hA0
  have hc0' : (d.c : F) ≠ 0 := by exact_mod_cast hc0
  -- the curve: `A x² − B x + C = 0`
  set Bw : F := 2 * d.l1 * (w ^ n - d.l0) + d.c ^ 2 * d.a1 with hBw
  set Cw : F := (w ^ n - d.l0) ^ 2 - d.c ^ 2 * d.a0 with hCw
  have hcurve : (d.A : F) * x ^ 2 - Bw * x + Cw = 0 := by
    rw [hA, hBw, hCw]
    linear_combination (w ^ n - d.l0 - d.l1 * x + d.c * y) * hwn + (d.c : F) ^ 2 * hy2
  set s : F := 2 * d.A * x - Bw with hsd
  have hs2 : s ^ 2 = Bw ^ 2 - 4 * d.A * Cw := by
    rw [hsd]; linear_combination 4 * (d.A : F) * hcurve
  -- the non-vanishing
  have hy0 : y ≠ 0 := by
    intro h0
    apply quad_ne x hx d.a2 d.a1 d.a0 ha2
    rw [h0] at hy2
    linear_combination -hy2
  have hw0 : w ≠ 0 := by
    intro h0
    have hpow : w ^ n = 0 := by rw [h0]; exact zero_pow (by omega)
    rw [hpow] at hwn
    apply quad_ne x hx (-d.A) (d.c ^ 2 * d.a1 - 2 * d.l0 * d.l1) (d.c ^ 2 * d.a0 - d.l0 ^ 2)
      (neg_ne_zero.mpr hA0)
    push_cast
    rw [hA]
    linear_combination (d.l0 + d.l1 * x - d.c * y) * hwn - (d.c : F) ^ 2 * hy2
  set den : F := 2 * d.l1 * y + d.c * (2 * d.a2 * x + d.a1) with hden
  have hden0 : den ≠ 0 := by
    intro h0
    apply quad_ne x hx (4 * d.a2 * d.A) (4 * d.l1 ^ 2 * d.a1 - 4 * d.c ^ 2 * d.a2 * d.a1)
      (4 * d.l1 ^ 2 * d.a0 - d.c ^ 2 * d.a1 ^ 2) (mul_ne_zero (mul_ne_zero (by norm_num) ha2) hA0)
    push_cast
    rw [hA]
    linear_combination (2 * d.l1 * y - d.c * (2 * d.a2 * x + d.a1)) * h0 - 4 * (d.l1 : F) ^ 2 * hy2
  -- the derivatives: `y′ = (2a₂x + a₁)/(2y)`, `w′ = den/(2 n wⁿ⁻¹ y)`
  have hy' : 2 * y * y′ = 2 * d.a2 * x + d.a1 := by
    have h1 : (y ^ 2)′ = ((d.a0 : F) + d.a1 * x + d.a2 * x ^ 2)′ := by rw [hy2]
    rw [Derivation.leibniz_pow, map_add, map_add, Derivation.leibniz, Derivation.leibniz,
      Derivation.leibniz_pow, hx, deriv_ratCast_L, deriv_ratCast_L, deriv_ratCast_L] at h1
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, zero_add, mul_one] at h1
    push_cast at h1
    linear_combination h1
  have hn1 : n = (n - 1) + 1 := by omega
  have hw' : w′ = den / (2 * n * w ^ (n - 1) * y) := by
    have h1 : (w ^ n)′ = ((d.l0 : F) + d.l1 * x + d.c * y)′ := by rw [hwn]
    rw [Derivation.leibniz_pow, map_add, map_add, Derivation.leibniz, Derivation.leibniz, hx,
      deriv_ratCast_L, deriv_ratCast_L, deriv_ratCast_L] at h1
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, zero_add, mul_one] at h1
    have hwp : w ^ (n - 1) ≠ 0 := pow_ne_zero _ hw0
    have hnF : (n : F) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [hden]
    field_simp
    linear_combination 2 * y * h1 + (d.c : F) * hy'
  -- the rescaled derivation `(dx/dw) d/dx`
  set k : F := 2 * n * w ^ (n - 1) * y / den with hk
  have hk0 : k ≠ 0 := by
    have hnF : (n : F) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [hk]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hnF)
      (pow_ne_zero _ hw0)) hy0) hden0
  have hd : ∀ z : F, (rescale dF k).deriv z = k * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra K F _ _ _ _ (rescale dF k) :=
    @DifferentialAlgebra.mk K F _ _ _ _ (rescale dF k) (fun a ↦ by
      change k * dF.deriv (algebraMap K F a) = algebraMap K F (a′)
      rw [show dF.deriv (algebraMap K F a) = algebraMap K F (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hconst' : ∀ z : F, (rescale dF k).deriv z = 0 → z ∈ Set.range (algebraMap K F) :=
    fun z hz ↦ by
      rw [hd] at hz
      exact hconst z ((mul_eq_zero.mp hz).resolve_left hk0)
  have hDw : (rescale dF k).deriv w = 1 := by
    have hnF : (n : F) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hwp : w ^ (n - 1) ≠ 0 := pow_ne_zero _ hw0
    rw [hd, hw', hk]
    field_simp
  -- the values of the expressions in `w`
  set ρ' : UE → F := fun _ ↦ s with hρ'
  have hPw : ∀ r : CPoly ℚ, UE.val w ρ' (twPolyUE (CPoly.trim r)) = P w r := fun r ↦ by
    rw [twPolyUE_val, nq_P_trim]
  have hU : P w d.U = w ^ n - d.l0 := by
    rw [NQD.U, P_add, P_cpPow, P_X, P_cst, hdn]; push_cast; ring
  have hB : P w d.B = Bw := by
    rw [NQD.B, P_add, P_mul, P_cst, P_cst, hU, hBw]; push_cast; ring
  have hCc : P w d.C = Cw := by
    rw [NQD.C, P_add, P_mul, P_cst, hU, hCw]; push_cast; ring
  have hDl : P w d.Dl = Bw ^ 2 - 4 * d.A * Cw := by
    rw [NQD.Dl, P_add, P_mul, P_mul, P_cst, hB, hCc]; push_cast; ring
  have hSv : UE.val w ρ' d.S = s := rfl
  have hXv : UE.val w ρ' d.X = x := by
    simp only [NQD.X, UE.val]
    rw [hPw, hB, hSv, hsd]
    push_cast
    field_simp
    ring
  have hYv : UE.val w ρ' d.Y = y := by
    simp only [NQD.Y, UE.val]
    rw [hPw, hU, hXv]
    push_cast
    field_simp
    linear_combination hwn
  have hDXv : UE.val w ρ' d.DX = k := by
    simp only [NQD.DX, UE.val]
    rw [hPw, hYv, hXv, P_cpPow, P_X, hk, hden]
    push_cast
    rw [hdn]
    ring
  have hval : UE.val w ρ' (.mul d.DX e') = k * UE.val x ρ e := by
    show UE.val w ρ' d.DX * UE.val w ρ' e' = _
    rw [hDXv, nqSig_val x w ρ ρ' _ _ d.X d.Y hXv hYv rfl e e' he']
  -- the nodes of the image: `s` alone
  have hnodes : ∀ m ∈ (UE.mul d.DX e').nodes, m = d.S := by
    intro m hm
    simp only [UE.nodes, List.mem_append] at hm
    rcases hm with hm | hm
    · simpa [NQD.DX, NQD.Y, NQD.X, NQD.S, UE.nodes, twPolyUE_nodes] using hm
    · rcases nqSig_nodes _ _ d.X d.Y e e' he' m hm with hm | hm
      · rw [NQD.X_nodes] at hm; simpa using hm
      · rw [NQD.Y_nodes] at hm; simpa using hm
  have hR' : @UE.Realizes F _ _ (rescale dF k) w ρ' (.mul d.DX e') := by
    refine ⟨fun j a' hm ↦ ?_, fun a' hm ↦ ?_, fun a' hm ↦ ?_, fun a' hm ↦ ?_,
      fun q' hm _ _ _ ↦ ?_⟩
    · have := hnodes _ hm
      simp only [NQD.S, UE.root.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      show s ^ 2 = _
      rw [hPw, hDl, hs2]
    · exact absurd (hnodes _ hm) (by simp [NQD.S])
    · exact absurd (hnodes _ hm) (by simp [NQD.S])
    · exact absurd (hnodes _ hm) (by simp [NQD.S])
    · exact absurd (hnodes _ hm) (by simp [NQD.S])
  have hG' : UE.Gen K w ρ' (.mul d.DX e') := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    set M := adjoin K (insert w (ρ' '' {t | t ∈ (UE.mul d.DX e').nodes})) with hM
    have hwM : w ∈ M := subset_adjoin K _ (Or.inl rfl)
    have hsM : s ∈ M := subset_adjoin K _ (Or.inr ⟨d.S, by
      simp only [Set.mem_ofPred_eq, UE.nodes, List.mem_append]; exact Or.inl d.S_mem_DX, rfl⟩)
    have hcM : ∀ q : ℚ, (q : F) ∈ M := fun q ↦ by
      rw [← map_ratCast (algebraMap K F) q]
      exact IntermediateField.algebraMap_mem _ _
    have hxM : x ∈ M := by
      have : x = (2 * d.l1 * (w ^ n - d.l0) + d.c ^ 2 * d.a1 + s) * (1 / (2 * d.A) : ℚ) := by
        rw [hsd, hBw]; push_cast; field_simp; ring
      rw [this]
      refine mul_mem (add_mem (add_mem (mul_mem (mul_mem (by simpa using hcM 2) (hcM _)) (sub_mem
        (pow_mem hwM _) (hcM _))) (mul_mem (pow_mem (hcM _) _) (hcM _))) hsM) (hcM _)
    have hyM : y ∈ M := by
      have : y = (w ^ n - d.l0 - d.l1 * x) * (1 / d.c : ℚ) := by
        push_cast; field_simp; linear_combination -hwn
      rw [this]
      exact mul_mem (sub_mem (sub_mem (pow_mem hwM _) (hcM _)) (mul_mem (hcM _) hxM)) (hcM _)
    rintro v (rfl | ⟨m, hm, rfl⟩)
    · exact hxM
    · rcases hall m hm with h1 | h1
      · rw [h1]; exact hyM
      · rw [h1]; exact hwM
  have key := @hD (.mul d.DX e') ans h K F _ _ _ _ (rescale dF k) hDA _ _ hC hconst' w ρ' hDw
    hR' hG'
  rw [key, hval]
  exact hasElementaryIntegral_rescale_iff dF k _ hk0

set_option maxHeartbeats 6400000 in
-- the values, the non-vanishing, the rescaled derivation, the generation
/-- **`nqRun0` is correct** for every correct `D`. -/
theorem nqRun0_ok (D : UE → Option Bool) (hD : UOK D) (a0U : UE) (n : ℕ) (a1U : UE) :
    UOK (nqRun0 D a0U n a1U) := by
  intro e ans h K F _ _ _ _ dF _ _ _ hC hconst x ρ hx hR hG
  unfold nqRun0 at h
  cases hq : polyOf a0U with
  | none => simp [hq] at h
  | some q =>
  cases hl : linY (.root 2 a0U) a1U with
  | none => simp [hq, hl] at h
  | some pc =>
  obtain ⟨p, cc⟩ := pc
  simp only [hq, hl] at h
  split_ifs at h with hchk
  generalize hdd : nqData q p cc n = d at h hchk
  have hdn : d.n = n := by rw [← hdd]; rfl
  simp only [nqChk0, nz3, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq3, hp2⟩, hc1⟩, ha2⟩, hc0⟩, hA0⟩, hn2⟩, hz1⟩, hz2⟩, hz3⟩, hyN⟩, hwN⟩,
    hall⟩ := hchk
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  set y : F := ρ (.root 2 a0U) with hyd
  set w : F := ρ (.root n a1U) with hwd
  have hy2 : y ^ 2 = d.a0 + d.a1 * x + d.a2 * x ^ 2 := by
    have h1 := hR.1 2 a0U hyN
    rw [polyOf_val x ρ a0U q hq, ← nq_P_trim, hq3, nq_P_trim, nq_P3] at h1
    rw [h1]
  have hwn : w ^ n = d.l0 + d.l1 * x + d.c * y := by
    have h1 := hR.1 n a1U hwN
    rw [linY_val x ρ _ a1U p cc hl, ← nq_P_trim x p, hp2, nq_P_trim, ← nq_P_trim x cc, hc1,
      nq_P_trim, nq_P2, P_cst] at h1
    rw [h1]
  have hA : (d.l1 : F) ^ 2 = (d.c : F) ^ 2 * d.a2 := by
    have h2 : d.l1 ^ 2 = d.c ^ 2 * d.a2 := by
      have := hA0; simp only [NQD.A] at this; linarith
    have := congrArg (fun r : ℚ ↦ (r : F)) h2
    push_cast at this; exact this
  have hc0' : (d.c : F) ≠ 0 := by exact_mod_cast hc0
  set Bw : F := 2 * d.l1 * (w ^ n - d.l0) + d.c ^ 2 * d.a1 with hBw
  set Cw : F := (w ^ n - d.l0) ^ 2 - d.c ^ 2 * d.a0 with hCw
  have hcurve : Cw = Bw * x := by
    rw [hBw, hCw]
    linear_combination (w ^ n - d.l0 - d.l1 * x + d.c * y) * hwn + (d.c : F) ^ 2 * hy2 - x ^ 2 * hA
  have hy0 : y ≠ 0 := by
    intro h0
    apply quad_ne x hx d.a2 d.a1 d.a0 ha2
    rw [h0] at hy2
    linear_combination -hy2
  have hw0 : w ≠ 0 := by
    intro h0
    have hpow : w ^ n = 0 := by rw [h0]; exact zero_pow (by omega)
    rw [hpow] at hwn
    apply quad_ne' x hx (-d.A) (d.c ^ 2 * d.a1 - 2 * d.l0 * d.l1) (d.c ^ 2 * d.a0 - d.l0 ^ 2) hz1
    push_cast
    simp only [NQD.A]
    push_cast
    linear_combination (d.l0 + d.l1 * x - d.c * y) * hwn - (d.c : F) ^ 2 * hy2
  have hB0 : Bw ≠ 0 := by
    intro h0
    apply quad_ne' x hx (4 * d.l1 ^ 2 * d.c ^ 2 * d.a2 - 4 * d.l1 ^ 4) 0
      (4 * d.l1 ^ 2 * d.c ^ 2 * d.a0 - d.c ^ 4 * d.a1 ^ 2) hz3
    push_cast
    rw [hBw] at h0
    linear_combination (2 * d.l1 * d.c * y - 2 * d.l1 ^ 2 * x - d.c ^ 2 * d.a1) * h0 +
      -(2 * d.l1 * (2 * d.l1 * d.c * y - 2 * d.l1 ^ 2 * x - d.c ^ 2 * d.a1)) * hwn -
      4 * (d.l1 : F) ^ 2 * d.c ^ 2 * hy2
  set den : F := 2 * d.l1 * y + d.c * (2 * d.a2 * x + d.a1) with hden
  have hden0 : den ≠ 0 := by
    intro h0
    apply quad_ne' x hx (4 * d.a2 * d.A) (4 * d.l1 ^ 2 * d.a1 - 4 * d.c ^ 2 * d.a2 * d.a1)
      (4 * d.l1 ^ 2 * d.a0 - d.c ^ 2 * d.a1 ^ 2) hz2
    push_cast
    simp only [NQD.A]
    push_cast
    linear_combination (2 * d.l1 * y - d.c * (2 * d.a2 * x + d.a1)) * h0 - 4 * (d.l1 : F) ^ 2 * hy2
  have hy' : 2 * y * y′ = 2 * d.a2 * x + d.a1 := by
    have h1 : (y ^ 2)′ = ((d.a0 : F) + d.a1 * x + d.a2 * x ^ 2)′ := by rw [hy2]
    rw [Derivation.leibniz_pow, map_add, map_add, Derivation.leibniz, Derivation.leibniz,
      Derivation.leibniz_pow, hx, deriv_ratCast_L, deriv_ratCast_L, deriv_ratCast_L] at h1
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, zero_add, mul_one] at h1
    push_cast at h1
    linear_combination h1
  have hn1 : n = (n - 1) + 1 := by omega
  have hw' : w′ = den / (2 * n * w ^ (n - 1) * y) := by
    have h1 : (w ^ n)′ = ((d.l0 : F) + d.l1 * x + d.c * y)′ := by rw [hwn]
    rw [Derivation.leibniz_pow, map_add, map_add, Derivation.leibniz, Derivation.leibniz, hx,
      deriv_ratCast_L, deriv_ratCast_L, deriv_ratCast_L] at h1
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, zero_add, mul_one] at h1
    have hwp : w ^ (n - 1) ≠ 0 := pow_ne_zero _ hw0
    have hnF : (n : F) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [hden]
    field_simp
    linear_combination 2 * y * h1 + (d.c : F) * hy'
  set k : F := 2 * n * w ^ (n - 1) * y / den with hk
  have hk0 : k ≠ 0 := by
    have hnF : (n : F) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [hk]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hnF)
      (pow_ne_zero _ hw0)) hy0) hden0
  have hd : ∀ z : F, (rescale dF k).deriv z = k * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra K F _ _ _ _ (rescale dF k) :=
    @DifferentialAlgebra.mk K F _ _ _ _ (rescale dF k) (fun a ↦ by
      change k * dF.deriv (algebraMap K F a) = algebraMap K F (a′)
      rw [show dF.deriv (algebraMap K F a) = algebraMap K F (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hconst' : ∀ z : F, (rescale dF k).deriv z = 0 → z ∈ Set.range (algebraMap K F) :=
    fun z hz ↦ by
      rw [hd] at hz
      exact hconst z ((mul_eq_zero.mp hz).resolve_left hk0)
  have hDw : (rescale dF k).deriv w = 1 := by
    have hnF : (n : F) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hwp : w ^ (n - 1) ≠ 0 := pow_ne_zero _ hw0
    rw [hd, hw', hk]
    field_simp
  set ρ' : UE → F := fun _ ↦ 0 with hρ'
  have hPw : ∀ r : CPoly ℚ, UE.val w ρ' (twPolyUE (CPoly.trim r)) = P w r := fun r ↦ by
    rw [twPolyUE_val, nq_P_trim]
  have hU : P w d.U = w ^ n - d.l0 := by
    rw [NQD.U, P_add, P_cpPow, P_X, P_cst, hdn]; push_cast; ring
  have hB : P w d.B = Bw := by
    rw [NQD.B, P_add, P_mul, P_cst, P_cst, hU, hBw]; push_cast; ring
  have hCc : P w d.C = Cw := by
    rw [NQD.C, P_add, P_mul, P_cst, hU, hCw]; push_cast; ring
  have hxB : x = Cw / Bw := by rw [hcurve]; field_simp
  have hXv : UE.val w ρ' d.X0 = x := by
    simp only [NQD.X0, UE.val]
    rw [hPw, hPw, hB, hCc, hxB, div_eq_mul_inv]
  have hYv : UE.val w ρ' d.Y0 = y := by
    simp only [NQD.Y0, UE.val]
    rw [hPw, hU, hXv]
    push_cast
    field_simp
    linear_combination hwn
  have hDXv : UE.val w ρ' d.DX0 = k := by
    simp only [NQD.DX0, UE.val]
    rw [hPw, hYv, hXv, P_cpPow, P_X, hk, hden]
    push_cast
    rw [hdn]
    ring
  have hval : UE.val w ρ' (.mul d.DX0 e') = k * UE.val x ρ e := by
    show UE.val w ρ' d.DX0 * UE.val w ρ' e' = _
    rw [hDXv, nqSig_val x w ρ ρ' _ _ d.X0 d.Y0 hXv hYv rfl e e' he']
  have hnodes : ∀ m, m ∉ (UE.mul d.DX0 e').nodes := by
    intro m hm
    simp only [UE.nodes, List.mem_append, NQD.DX0_nodes, List.not_mem_nil, false_or] at hm
    rcases nqSig_nodes _ _ d.X0 d.Y0 e e' he' m hm with hm | hm
    · rw [NQD.X0_nodes] at hm; simp at hm
    · rw [NQD.Y0_nodes] at hm; simp at hm
  have hR' : @UE.Realizes F _ _ (rescale dF k) w ρ' (.mul d.DX0 e') :=
    ⟨fun _ _ hm ↦ absurd hm (hnodes _), fun _ hm ↦ absurd hm (hnodes _),
      fun _ hm ↦ absurd hm (hnodes _), fun _ hm ↦ absurd hm (hnodes _),
      fun _ hm ↦ absurd hm (hnodes _)⟩
  have hG' : UE.Gen K w ρ' (.mul d.DX0 e') := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    set M := adjoin K (insert w (ρ' '' {t | t ∈ (UE.mul d.DX0 e').nodes})) with hM
    have hwM : w ∈ M := subset_adjoin K _ (Or.inl rfl)
    have hcM : ∀ q : ℚ, (q : F) ∈ M := fun q ↦ by
      rw [← map_ratCast (algebraMap K F) q]
      exact IntermediateField.algebraMap_mem _ _
    have hxM : x ∈ M := by
      rw [hxB, hCw, hBw]
      refine div_mem (sub_mem (pow_mem (sub_mem (pow_mem hwM _) (hcM _)) _)
        (mul_mem (pow_mem (hcM _) _) (hcM _))) (add_mem (mul_mem (mul_mem (by simpa using hcM 2)
        (hcM _)) (sub_mem (pow_mem hwM _) (hcM _))) (mul_mem (pow_mem (hcM _) _) (hcM _)))
    have hyM : y ∈ M := by
      have : y = (w ^ n - d.l0 - d.l1 * x) * (1 / d.c : ℚ) := by
        push_cast; field_simp; linear_combination -hwn
      rw [this]
      exact mul_mem (sub_mem (sub_mem (pow_mem hwM _) (hcM _)) (mul_mem (hcM _) hxM)) (hcM _)
    rintro v (rfl | ⟨m, hm, rfl⟩)
    · exact hxM
    · rcases hall m hm with h1 | h1
      · rw [h1]; exact hyM
      · rw [h1]; exact hwM
  have key := @hD (.mul d.DX0 e') ans h K F _ _ _ _ (rescale dF k) hDA _ _ hC hconst' w ρ' hDw
    hR' hG'
  rw [key, hval]
  exact hasElementaryIntegral_rescale_iff dF k _ hk0

/-- **`nqDecide` is correct** for every correct `D`. -/
theorem nqDecide_ok (D : UE → Option Bool) (hD : UOK D) : UOK (nqDecide D) := by
  intro e ans h
  obtain ⟨t, -, ht⟩ := Option.bind_eq_some_iff.mp h
  exact (UOK.orElse (nqRun_ok D hD t.1 t.2.1 t.2.2) (nqRun0_ok D hD t.1 t.2.1 t.2.2)) e ans ht

end Uni
