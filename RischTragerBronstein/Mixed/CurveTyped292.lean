import RischTragerBronstein.Mixed.Where202

/-!
# (a292) The curve readings `radDecideD`, `swapDecideD`, `lsDecideD` for the equation as typed

`Uni.radDecideD_spec`, `Uni.swapDecideD_spec` are statements about the roots `y` of a polynomial
`Fq` in `x`, `y` given by its coefficients, and `Uni.LS202.lsDecideD_spec` about `Q(y) = log x`
for a coefficient list `Q`. The command line computes `Fq` and `Q` from the typed equation
`lhs = rhs` by unverified code (`curveOf`, `PE.a202LinLog`). Here:

* `toBP` — a typed polynomial expression in `x`, `y` as a polynomial, with its value
  (`toBP_ev`); `curveChk Lh Rh Fq c`: the zero test of `lhs − rhs − c · Fq`, `c ≠ 0`;
  **`curve_typed`**: then every `y` with `lhs(x, y) = rhs(x, y)` is a root of `Fq(x, ·)`.
* **`radDecide_typed`**, **`swapDecide_typed`**: the statements of `radDecideD_spec`,
  `swapDecideD_spec` with the hypothesis "the two typed sides have the same value at `(x, y)`".
* `lin` — a typed expression `F(y) + c · log x`, with its value (`lin_ev`); `lsChk Lh Rh Q`;
  **`lsDecide_typed`**: the statement of `lsDecideD_spec` with the hypothesis "the two typed
  sides have the same value at `(x, y, t)`", `t` the logarithm of `x`.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Uni.CT292

open Curves Curves.LT Curves.MT CPoly Sup Curves.MT.Front GenAnti Biquad UE

/-! ### The typed equation as a polynomial -/

/-- A typed polynomial expression in `x` and `y` (a division only by a rational number). -/
def toBP : EE → Option (BPoly ℚ)
  | .x => some [[0, 1]]
  | .y => some [[], [1]]
  | .cst q => some [[q]]
  | .add a b => (toBP a).bind fun p ↦ (toBP b).map fun q ↦ addB p q
  | .mul a b => (toBP a).bind fun p ↦ (toBP b).map fun q ↦ mulB p q
  | .neg a => (toBP a).map fun p ↦ smulB [-1] p
  | .inv a =>
    match a with
    | .cst c => if c = 0 then none else some [[1 / c]]
    | _ => none
  | .exp _ => none
  | .log _ => none

/-- **The check that `Fq` is the typed curve up to the constant `c`**: `lhs − rhs − c · Fq` is
the zero polynomial. -/
def curveChk (Lh Rh : EE) (Fq : BPoly ℚ) (c : ℚ) : Bool :=
  match toBP Lh, toBP Rh with
  | some a, some b =>
    !(c == 0) && (addB (addB a (smulB [-1] b)) (smulB [-c] Fq)).all (fun w ↦ isZero w)
  | _, _ => false

universe u

section Val

variable (Kc : Type u) {E : Type u} [Field Kc] [Field E] [Algebra Kc E] [CharZero Kc]
  [CharZero E] (x y : E)

/-- The value at `(x, y)` of a polynomial in two variables, as the curve theorems write it. -/
noncomputable def bev (W : ℚ[X][X]) : E :=
  ((W.map (mapRingHom (algebraMap ℚ Kc))).map (aeval x).toRingHom).eval y

/-- `bev` as a ring homomorphism. -/
noncomputable def bevH : ℚ[X][X] →+* E :=
  (evalRingHom y).comp
    ((mapRingHom (aeval (R := Kc) x).toRingHom).comp (mapRingHom (mapRingHom (algebraMap ℚ Kc))))

lemma bev_eq (W : ℚ[X][X]) : bev Kc x y W = bevH Kc x y W := rfl

lemma bevH_CC (q : ℚ) : bevH Kc x y (C (C q)) = (q : E) := by
  simp [bevH]

lemma bevH_CX : bevH Kc x y (C X) = x := by
  simp [bevH]

lemma bevH_X : bevH Kc x y X = y := by
  simp [bevH]

/-- **The polynomial of a typed expression has its value.** -/
lemma toBP_ev : ∀ (e : EE) (W : BPoly ℚ), toBP e = some W →
    bevH Kc x y (toB W) = evRaw x y e
  | .x, W, h => by
    obtain rfl := Option.some.inj h
    simp only [toB_cons, toB_nil, toPoly_cons, toPoly_nil, mul_zero, add_zero, map_add, map_mul,
      map_zero, map_one, zero_add, mul_one, C_0, C_1, bevH_CX, evRaw]
  | .y, W, h => by
    obtain rfl := Option.some.inj h
    simp only [toB_cons, toB_nil, toPoly_cons, toPoly_nil, mul_zero, add_zero, map_add, map_mul,
      map_zero, map_one, zero_add, mul_one, C_0, C_1, bevH_X, evRaw]
  | .cst q, W, h => by
    obtain rfl := Option.some.inj h
    simp only [toB_cons, toB_nil, toPoly_cons, toPoly_nil, mul_zero, add_zero, bevH_CC, evRaw]
  | .add a b, W, h => by
    simp only [toBP] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [toB_addB, map_add, toBP_ev a p hp, toBP_ev b q hq]
    rfl
  | .mul a b, W, h => by
    simp only [toBP] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [toB_mulB, map_mul, toBP_ev a p hp, toBP_ev b q hq]
    rfl
  | .neg a, W, h => by
    simp only [toBP] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [toB_smulB, map_mul, toBP_ev a p hp]
    simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, bevH_CC, evRaw]
    push_cast
    ring
  | .inv a, W, h => by
    cases a with
    | cst c =>
      simp only [toBP] at h
      split_ifs at h with hc
      obtain rfl := Option.some.inj h
      simp only [toB_cons, toB_nil, toPoly_cons, toPoly_nil, mul_zero, add_zero, bevH_CC, evRaw]
      push_cast
      simp
    | x => simp [toBP] at h
    | y => simp [toBP] at h
    | add _ _ => simp [toBP] at h
    | mul _ _ => simp [toBP] at h
    | neg _ => simp [toBP] at h
    | inv _ => simp [toBP] at h
    | exp _ => simp [toBP] at h
    | log _ => simp [toBP] at h
  | .exp _, W, h => by simp [toBP] at h
  | .log _, W, h => by simp [toBP] at h

/-- **A root of the typed equation is a root of the checked curve**, in the form of the
hypothesis of `radDecideD_spec` and `swapDecideD_spec`. -/
theorem curve_typed (Lh Rh : EE) (Fq : BPoly ℚ) (c : ℚ) (h : curveChk Lh Rh Fq c = true)
    (hy : evRaw x y Lh = evRaw x y Rh) :
    (((toB Fq).map (mapRingHom (algebraMap ℚ Kc))).map (aeval x).toRingHom).eval y = 0 := by
  change bev Kc x y (toB Fq) = 0
  rw [bev_eq]
  unfold curveChk at h
  split at h
  · rename_i a b ha hb
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
    obtain ⟨hc, hz⟩ := h
    have h0 := toB_eq_zero_of_all _ hz
    rw [toB_addB, toB_addB, toB_smulB, toB_smulB] at h0
    have h1 := congrArg (bevH Kc x y) h0
    rw [map_add, map_add, map_mul, map_mul, toBP_ev Kc x y Lh a ha, toBP_ev Kc x y Rh b hb,
      map_zero] at h1
    simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, bevH_CC] at h1
    have hcE : (c : E) ≠ 0 := Rat.cast_ne_zero.mpr hc
    have h2 : (c : E) * bevH Kc x y (toB Fq) = 0 := by
      have e1 : ((-1 : ℚ) : E) = -1 := by push_cast; ring
      have e2 : ((-c : ℚ) : E) = -(c : E) := by push_cast; ring
      rw [e1, e2, hy] at h1
      linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left hcE
  · cases h

end Val

/-- **`radDecideD` for the equation as typed.** -/
theorem radDecide_typed (D : UE → Option Bool) (hD : UCorrect.{u} D) (Fq : BPoly ℚ) (n : ℕ)
    (a : UE) (b : Option UE) (e : EE) (ans : Bool) (h : radDecideD D Fq n a b e = some ans)
    (Lh Rh : EE) (c : ℚ) (hc : curveChk Lh Rh Fq c = true)
    {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (hx : x′ = 1) (hy : evRaw x y Lh = evRaw x y Rh)
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) :
    ans = true ↔ HasElementaryIntegral (evRaw x y e) :=
  radDecideD_spec D hD Fq n a b e ans h hC hconst x y hx
    (curve_typed Kc x y Lh Rh Fq c hc hy) hgen

/-- **`swapDecideD` for the equation as typed.** -/
theorem swapDecide_typed (D : UE → Option Bool) (hD : UCorrect.{u} D) (Fq : BPoly ℚ) (m : ℕ)
    (c : ℚ) (a : UE) (b : Option UE) (a' : UE) (b' : Option UE) (e : EE) (ans : Bool)
    (h : swapDecideD D Fq m c a b a' b' e = some ans)
    (Lh Rh : EE) (c' : ℚ) (hc : curveChk Lh Rh Fq c' = true)
    {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (hx : x′ = 1) (hy : evRaw x y Lh = evRaw x y Rh)
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) :
    ans = true ↔ HasElementaryIntegral (evRaw x y e) :=
  swapDecideD_spec D hD Fq m c a b a' b' e ans h hC hconst x y hx
    (curve_typed Kc x y Lh Rh Fq c' hc hy) hgen

/-! ### The equation `F(y) + c log x = 0` as typed -/

open LS202

/-- A typed expression `F(y) + c · log x`. -/
def lin : EE → Option (CPoly ℚ × ℚ)
  | .cst q => some ([q], 0)
  | .y => some ([0, 1], 0)
  | .log a => if a = EE.x then some ([], 1) else none
  | .add a b => (lin a).bind fun p ↦ (lin b).map fun q ↦ (CPoly.add p.1 q.1, p.2 + q.2)
  | .neg a => (lin a).map fun p ↦ (CPoly.neg p.1, -p.2)
  | .mul a b => (lin a).bind fun p ↦ (lin b).bind fun q ↦
      if p.2 = 0 ∧ q.2 = 0 then some (CPoly.mul p.1 q.1, 0)
      else match a, b with
        | .cst k, _ => some (CPoly.smul k q.1, k * q.2)
        | _, .cst k => some (CPoly.smul k p.1, k * p.2)
        | _, _ => none
  | .inv a =>
    match a with
    | .cst c => if c = 0 then none else some ([1 / c], 0)
    | _ => none
  | .x => none
  | .exp _ => none

/-- **The check that `Q(y) = log x` is the typed equation**: `lhs − rhs = F(y) + c log x` with
`c ≠ 0` and `F + c Q` the zero polynomial. -/
def lsChk (Lh Rh : EE) (Q : CPoly ℚ) : Bool :=
  match lin (.add Lh (.neg Rh)) with
  | some (F, c) => !(c == 0) && isZero (CPoly.add F (CPoly.smul c Q))
  | none => false

section ValL

variable {M : Type*} [Field M] [CharZero M] (x y t : M)

lemma P_one_cst (q : ℚ) : P y [q] = (q : M) := by
  simp [P, toPoly_cons]

lemma lin_ev : ∀ (e : EE) (p : CPoly ℚ) (c : ℚ), lin e = some (p, c) →
    LS202.evL x y t e = P y p + (c : M) * t
  | .cst q, p, c, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp [LS202.evL, P_one_cst]
  | .y, p, c, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp [LS202.evL, P, toPoly_cons]
  | .log a, p, c, h => by
    simp only [lin] at h
    split_ifs at h with ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp [LS202.evL, ha, P_nil]
  | .add a b, p, c, h => by
    simp only [lin] at h
    obtain ⟨p1, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q1, hq, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [LS202.evL, lin_ev a p1.1 p1.2 hp, lin_ev b q1.1 q1.2 hq, P_add]
    push_cast
    ring
  | .neg a, p, c, h => by
    simp only [lin] at h
    obtain ⟨p1, hp, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [LS202.evL, lin_ev a p1.1 p1.2 hp, P_neg]
    push_cast
    ring
  | .mul a b, p, c, h => by
    simp only [lin] at h
    obtain ⟨p1, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q1, hq, h⟩ := Option.bind_eq_some_iff.mp h
    have ha := lin_ev a p1.1 p1.2 hp
    have hb := lin_ev b q1.1 q1.2 hq
    split_ifs at h with h0
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [LS202.evL, ha, hb, P_mul, h0.1, h0.2]
      push_cast
      ring
    · split at h
      · rename_i k _
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [LS202.evL, hb, P_smul]
        push_cast
        ring
      · rename_i k _
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [LS202.evL, ha, P_smul]
        push_cast
        ring
      · cases h
  | .inv a, p, c, h => by
    cases a with
    | cst c' =>
      simp only [lin] at h
      split_ifs at h with hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [LS202.evL, P_one_cst]
    | x => simp [lin] at h
    | y => simp [lin] at h
    | add _ _ => simp [lin] at h
    | mul _ _ => simp [lin] at h
    | neg _ => simp [lin] at h
    | inv _ => simp [lin] at h
    | exp _ => simp [lin] at h
    | log _ => simp [lin] at h
  | .x, p, c, h => by simp [lin] at h
  | .exp _, p, c, h => by simp [lin] at h

/-- **A solution of the typed equation satisfies `Q(y) = t`.** -/
theorem ls_typed (Lh Rh : EE) (Q : CPoly ℚ) (h : lsChk Lh Rh Q = true)
    (hy : LS202.evL x y t Lh = LS202.evL x y t Rh) : P y Q = t := by
  unfold lsChk at h
  split at h
  · rename_i F c hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
    obtain ⟨hc, hz⟩ := h
    have h1 := lin_ev x y t _ F c hl
    have h2 : LS202.evL x y t (EE.add Lh (EE.neg Rh)) = 0 := by
      simp only [LS202.evL, hy]; ring
    rw [h2] at h1
    have h3 : P y (CPoly.add F (CPoly.smul c Q)) = 0 := by
      simp only [P]
      rw [(CPoly.isZero_iff _).mp hz]
      simp
    rw [P_add, P_smul] at h3
    have hcM : (c : M) ≠ 0 := Rat.cast_ne_zero.mpr hc
    have h4 : (c : M) * (P y Q - t) = 0 := by linear_combination h3 + h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left hcM)
  · cases h

end ValL

/-- **`lsDecideD` for the equation as typed.** -/
theorem lsDecide_typed (D : UE → Option Bool) (hD : UCorrect.{u} D) (Q : CPoly ℚ) (e : EE)
    (ans : Bool) (h : lsDecideD D Q e = some ans)
    (Lh Rh : EE) (hc : lsChk Lh Rh Q = true)
    {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [dE : Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y t : E) (hx : x′ = 1) (ht : x * t′ = 1) (hy : LS202.evL x y t Lh = LS202.evL x y t Rh)
    (hgen : ∀ z : E, z ∈ adjoin Kc ({x, y, t} : Set E)) :
    ans = true ↔ HasElementaryIntegral (LS202.evL x y t e) :=
  lsDecideD_spec D hD Q e ans h hC hconst x y t hx ht (ls_typed x y t Lh Rh Q hc hy) hgen

end Uni.CT292
