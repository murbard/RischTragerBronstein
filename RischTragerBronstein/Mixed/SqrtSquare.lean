import RischTragerBronstein.Mixed.FunSem

/-!
# The square root of a square

`√(e^{2x} + 2eˣ + 1)`, `√(x² + 2x + 1)`: the radicand is `b²` for a polynomial `b` in one node `t`
(or in `x`). Under `Realizes` the root is `±b` (`θ² = b²` in a field), the sign depending on the
realization: `e` with the root replaced by `b` and by `−b` (`repl_core`) are decided, and when the
two answers agree this is the decision for `e` (`sqRun_ok`). With dependent exponentials
(`e^{2x} = (eˣ)²`) the expression is first normalized by `normDep` (`depRun_spec`, in the function
semantics `RealizesF`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE Sup

/-! ### Polynomials in one subterm -/

/-- `u` as a polynomial with rational coefficients in the subterm `t`. -/
def polyIn (t : UE) : UE → Option (CPoly ℚ)
  | .cst q => if UE.cst q = t then some [0, 1] else some [q]
  | .add a b => if UE.add a b = t then some [0, 1] else
      (polyIn t a).bind fun p ↦ (polyIn t b).map fun q ↦ CPoly.add p q
  | .mul a b => if UE.mul a b = t then some [0, 1] else
      (polyIn t a).bind fun p ↦ (polyIn t b).map fun q ↦ CPoly.mul p q
  | .neg a => if UE.neg a = t then some [0, 1] else (polyIn t a).map CPoly.neg
  | u => if u = t then some [0, 1] else none

lemma P_trimQ {E : Type*} [Field E] [CharZero E] (y : E) (l : CPoly ℚ) :
    P y (CPoly.trim l) = P y l := by
  simp [P]

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (t : UE)

lemma polyIn_val : ∀ (u : UE) (p : CPoly ℚ), polyIn t u = some p → val x ρ u = P (val x ρ t) p := by
  intro u
  induction u with
  | cst q =>
    intro p h
    simp only [polyIn] at h
    split_ifs at h with ht
    · obtain rfl := Option.some.inj h; rw [P_X, ht]
    · obtain rfl := Option.some.inj h; rw [P_cst]; rfl
  | add a b iha ihb =>
    intro p h
    simp only [polyIn] at h
    split_ifs at h with ht
    · obtain rfl := Option.some.inj h; rw [P_X, ht]
    · obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨p₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [UE.val, iha p₁ h₁, ihb p₂ h₂, P_add]
  | mul a b iha ihb =>
    intro p h
    simp only [polyIn] at h
    split_ifs at h with ht
    · obtain rfl := Option.some.inj h; rw [P_X, ht]
    · obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨p₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [UE.val, iha p₁ h₁, ihb p₂ h₂, P_mul]
  | neg a iha =>
    intro p h
    simp only [polyIn] at h
    split_ifs at h with ht
    · obtain rfl := Option.some.inj h; rw [P_X, ht]
    · obtain ⟨p₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [UE.val, iha p₁ h₁, P_neg]
  | x =>
    intro p h
    simp only [polyIn] at h
    split_ifs at h with ht
    obtain rfl := Option.some.inj h; rw [P_X, ht]
  | inv a _ =>
    intro p h
    simp only [polyIn] at h
    split_ifs at h with ht
    obtain rfl := Option.some.inj h; rw [P_X, ht]
  | root n a _ =>
    intro p h
    simp only [polyIn] at h
    split_ifs at h with ht
    obtain rfl := Option.some.inj h; rw [P_X, ht]
  | exp a _ =>
    intro p h
    simp only [polyIn] at h
    split_ifs at h with ht
    obtain rfl := Option.some.inj h; rw [P_X, ht]
  | log a _ =>
    intro p h
    simp only [polyIn] at h
    split_ifs at h with ht
    obtain rfl := Option.some.inj h; rw [P_X, ht]
  | atan a _ =>
    intro p h
    simp only [polyIn] at h
    split_ifs at h with ht
    obtain rfl := Option.some.inj h; rw [P_X, ht]

end Val

/-- A polynomial in `t`, by Horner's rule. -/
def hornerT (t : UE) : CPoly ℚ → UE
  | [] => .cst 0
  | c :: cs => .add (.cst c) (.mul t (hornerT t cs))

lemma hornerT_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (t : UE) :
    ∀ p : CPoly ℚ, val x ρ (hornerT t p) = P (val x ρ t) p
  | [] => by simp [hornerT, UE.val, P_nil]
  | c :: cs => by
    rw [hornerT, UE.val, UE.val, UE.val, hornerT_val x ρ t cs, P_cons (val x ρ t) c cs]

/-- `± b`. -/
def sqTerm (t : UE) (pb : CPoly ℚ) (pos : Bool) : UE :=
  if pos then hornerT t pb else .mul (.cst (-1)) (hornerT t pb)

/-! ### The decision with the two signs -/

/-- **The square root `root(2, a)` of `a = b²` replaced by `± b`**: the decisions of `D` for the two
signs, when they agree. -/
def sqRun (D : UE → Option Bool) (a t : UE) (pb : CPoly ℚ) (e : UE) : Option Bool :=
  match polyIn t a with
  | some pa =>
    if decide (UE.root 2 a ∈ e.nodes) &&
        decide (CPoly.trim (CPoly.mul pb pb) = CPoly.trim pa) &&
        replOK (.root 2 a) (sqTerm t pb true) (repl (.root 2 a) (sqTerm t pb true) e) e &&
        replOK (.root 2 a) (sqTerm t pb false) (repl (.root 2 a) (sqTerm t pb false) e) e then
      (D (repl (.root 2 a) (sqTerm t pb true) e)).bind fun b₁ ↦
        (D (repl (.root 2 a) (sqTerm t pb false) e)).bind fun b₂ ↦
          if b₁ = b₂ then some b₁ else none
    else none
  | none => none

/-- **`sqRun` is correct** for every correct `D`, in every realization (whatever the sign of the
square root in it). -/
theorem sqRun_ok (D : UE → Option Bool) (hD : UOK D) (a t : UE) (pb : CPoly ℚ) :
    UOK (sqRun D a t pb) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold sqRun at h
  split at h
  next pa hpa =>
    split_ifs at h with hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hr, hsq⟩, hok₁⟩, hok₂⟩ := hok
    obtain ⟨b₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hb
    subst hb
    obtain rfl := Option.some.inj h
    have h2 : ρ (.root 2 a) ^ 2 = UE.val x ρ a := hR.1 2 a hr
    have hva := polyIn_val x ρ t a pa hpa
    have hP : P (val x ρ t) pa = P (val x ρ t) pb ^ 2 := by
      rw [← P_trimQ (val x ρ t) pa, ← hsq, P_trimQ, P_mul, sq]
    have hsq' : ρ (.root 2 a) ^ 2 = (P (val x ρ t) pb) ^ 2 := by rw [h2, hva, hP]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
    · obtain ⟨hR', hG', hval⟩ := repl_core _ _ _ e hok₁ x ρ hR hG (by
        simp only [sqTerm, ↓reduceIte, hornerT_val, UE.val]
        exact hpos.symm)
      have key := hD _ b₁ h₁ K' F' hC hconst x _ hx hR' hG'
      rw [hval] at key
      exact key
    · obtain ⟨hR', hG', hval⟩ := repl_core _ _ _ e hok₂ x ρ hR hG (by
        simp only [sqTerm, Bool.false_eq_true, ↓reduceIte, hornerT_val, UE.val]
        rw [hneg]; push_cast; ring)
      have key := hD _ b₁ h₂ K' F' hC hconst x _ hx hR' hG'
      rw [hval] at key
      exact key
  next => cases h

/-! ### After the normalization of dependent nodes -/

/-- **`D` on the normal form of `normDep`.** -/
def depRun (D : UE → Option Bool) (e : UE) : Option Bool :=
  if depOK e then D (normDep e) else none

/-- **`depRun` is correct** in the function semantics (`RealizesF`: `exp(m a) = exp(a)ᵐ`, the
roots of one radicand powers of one branch). -/
theorem depRun_spec (D : UE → Option Bool) (hD : UOK D) (e : UE) (ans : Bool)
    (h : depRun D e = some ans) {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hRF : RealizesF x ρ e) (hG : Gen K' x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold depRun at h
  split_ifs at h with hd
  obtain ⟨ρ', hR', hG', hv⟩ := normDep_spec e hd x ρ hRF hG
  rw [← hv]
  exact hD _ ans h K' F' hC hconst x ρ' hx hR' hG'

/-! ### The plan (library code, not trusted) -/

/-- The square root of a non-negative rational square. -/
def ratSqrt (q : ℚ) : Option ℚ :=
  if q < 0 then none else
  let n := Nat.sqrt q.num.natAbs
  let d := Nat.sqrt q.den
  if n * n = q.num.natAbs ∧ d * d = q.den then some ((n : ℚ) / d) else none

/-- The next coefficient of the square root, from the top. -/
def sqStep (p : CPoly ℚ) (m : ℕ) (bm : ℚ) : ℕ → List ℚ → List ℚ
  | 0, bs => bs
  | k + 1, bs =>
    let j := bs.length
    let s := ((List.range (j + 1)).filter (fun i ↦ 0 < i ∧ i < j)).foldl
      (fun acc i ↦ acc + bs.getD i 0 * bs.getD (j - i) 0) 0
    sqStep p m bm k (bs ++ [(p.getD (2 * m - j) 0 - s) / (2 * bm)])

/-- **A square root of a polynomial** (the check `b² = p` is in `sqRun`). -/
def polySqrt (p : CPoly ℚ) : Option (CPoly ℚ) :=
  let p := CPoly.trim p
  if p.length % 2 = 0 then none else
  let m := (p.length - 1) / 2
  match ratSqrt (p.getD (2 * m) 0) with
  | some bm =>
    if bm = 0 then none else
    let b := (sqStep p m bm m [bm]).reverse
    if CPoly.trim (CPoly.mul b b) = p then some b else none
  | none => none

/-- **The plan**: a square root of `e` whose radicand is the square of a polynomial in one of its
nodes, or in `x`, of positive degree. -/
def sqFind (e : UE) : Option (UE × UE × CPoly ℚ) :=
  e.nodes.findSome? fun n ↦
    match n with
    | .root 2 a => (UE.x :: a.nodes).findSome? fun t ↦
        (polyIn t a).bind fun pa ↦ (polySqrt pa).bind fun pb ↦
          if 2 ≤ (CPoly.trim pb).length then some (a, t, pb) else none
    | _ => none

/-- **The decision with a square root of a square**: `sqRun` with the plan of `sqFind`, then
`cfChain`. -/
def sqDecide (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  match sqFind e with
  | some (a, t, pb) => sqRun (cfChain search cert) a t pb e
  | none => none

theorem sqDecide_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (sqDecide search cert) := by
  intro e ans h
  unfold sqDecide at h
  split at h
  next a t pb _ => exact sqRun_ok _ (cfChain_ok search cert) a t pb e ans h
  next => cases h

/-- **The same after the normalization of dependent nodes** (`e^{2x} = (eˣ)²`). -/
def sqDecideD (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  depRun (sqDecide search cert) e

/-- **`sqDecideD` is correct** in the function semantics `RealizesF`. -/
theorem sqDecideD_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : sqDecideD search cert e = some ans) {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hRF : RealizesF x ρ e) (hG : Gen K' x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) :=
  depRun_spec _ (sqDecide_spec search cert) e ans h hC hconst x ρ hx hRF hG

end Uni
