import RischTragerBronstein.Mixed.FrontNatural

/-!
# The total integrator for `exp` and `log` as functions

`ExpLog L`: maps `exp, log : L → L` on a differential field with `(exp a)′ = a′ exp a`,
`exp a ≠ 0`, `(log a)′ = a′/a`. `evF X x e` is the value of the expression `e`, by recursion on
`e` (no tower, no list of nodes). `integrateTF_none_sem`, `integrateTF_some_sem`: the answers of
the total integrator `integrateTF` are about `evF X x e`, in every field generated over its
constants by `x` and the values of the nodes of `e`.

**Dependent exponentials.** When the map `exp` is additive (`exp (a + b) = exp a · exp b`), the
rewriting `normalizeS` (`exp(a + b) = exp a exp b`, `exp(n a) = (exp a)ⁿ`, a common generator
`exp(u/D)` for the rational multiples of `u`) preserves the value (`evF_normalizeS`), so the
integrator applied to `normalizeS e` decides `e` itself: `integrateS_none`, `integrateS_some`.
No law is assumed on `log`: `log(a b) = log a + log b` and `log(exp a) = a` hold only up to
additive constants, and the corresponding rewritings are not used here.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

universe u

/-- **Exponential and logarithm maps** on a differential field. -/
structure ExpLog (L : Type u) [Field L] [Differential L] where
  exp : L → L
  log : L → L
  exp_ne : ∀ a, exp a ≠ 0
  exp_deriv : ∀ a, (exp a)′ = a′ * exp a
  log_deriv : ∀ a, (log a)′ = a′ / a

variable {L : Type u} [Field L] [Differential L] [CharZero L]

/-- **The value of an expression**, by recursion on the expression. -/
noncomputable def evF (X : ExpLog L) (c0 : CPoly ℚ) (x : L) : EE → L
  | EE.x => x
  | EE.y => -aeval x (toPoly c0)
  | EE.cst c => (c : L)
  | EE.add a b => evF X c0 x a + evF X c0 x b
  | EE.mul a b => evF X c0 x a * evF X c0 x b
  | EE.neg a => -evF X c0 x a
  | EE.inv a => (evF X c0 x a)⁻¹
  | EE.exp a => X.exp (evF X c0 x a)
  | EE.log a => X.log (evF X c0 x a)

/-- The value of node `i`. -/
noncomputable def nodeVal (X : ExpLog L) (c0 : CPoly ℚ) (x : L) (nodes : List EE) (i : ℕ) : L :=
  match nodes[i]? with
  | some a => evF X c0 x a
  | none => 0

section Sem

variable (X : ExpLog L) (c0 : CPoly ℚ) (x : L)

/-- The evaluation through the nodes is the evaluation of the expression. -/
lemma evN_eq_evF (nodes : List EE) (k : ℕ) : ∀ a : EE, belowE nodes k a = true →
    evN c0 x (nodeVal X c0 x nodes) nodes a = evF X c0 x a
  | EE.x, _ => rfl
  | EE.y, _ => rfl
  | EE.cst _, _ => rfl
  | EE.add a b, h => by
    simp only [belowE, Bool.and_eq_true] at h
    simp only [evF, evN, evN_eq_evF nodes k a h.1, evN_eq_evF nodes k b h.2]
  | EE.mul a b, h => by
    simp only [belowE, Bool.and_eq_true] at h
    simp only [evF, evN, evN_eq_evF nodes k a h.1, evN_eq_evF nodes k b h.2]
  | EE.neg a, h => by
    simp only [belowE] at h
    simp only [evF, evN, evN_eq_evF nodes k a h]
  | EE.inv a, h => by
    simp only [belowE] at h
    simp only [evF, evN, evN_eq_evF nodes k a h]
  | EE.exp a, h => by
    simp only [belowE] at h
    simp only [evN]
    cases hi : nodes.idxOf? (EE.exp a) with
    | none => rw [hi] at h; cases h
    | some i =>
      obtain ⟨hlt, hget, -⟩ := List.idxOf?_eq_some_iff.mp hi
      change nodeVal X c0 x nodes i = _
      unfold nodeVal
      rw [List.getElem?_eq_getElem hlt, hget]
  | EE.log a, h => by
    simp only [belowE] at h
    simp only [evN]
    cases hi : nodes.idxOf? (EE.log a) with
    | none => rw [hi] at h; cases h
    | some i =>
      obtain ⟨hlt, hget, -⟩ := List.idxOf?_eq_some_iff.mp hi
      change nodeVal X c0 x nodes i = _
      unfold nodeVal
      rw [List.getElem?_eq_getElem hlt, hget]

/-- From the node check: the argument of node `i` refers to earlier nodes. -/
lemma nodesOK_below (e : EE) (hno : nodesOK c0 e = true) (i : ℕ) (b : Bool) (a : EE)
    (hna : nodeArg e.nodesOf i = some (b, a)) (hi : i < e.nodesOf.length) :
    belowE e.nodesOf i a = true := by
  simp only [nodesOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hno
  have := hno.2 i hi
  rw [hna] at this
  simp only [Bool.and_eq_true] at this
  exact this.2

lemma sem_hexp (e : EE) (hno : nodesOK c0 e = true) (i : ℕ) (a : EE)
    (hnd : e.nodesOf[i]? = some (EE.exp a)) :
    (nodeVal X c0 x e.nodesOf i)′ =
        (evN c0 x (nodeVal X c0 x e.nodesOf) e.nodesOf a)′ * nodeVal X c0 x e.nodesOf i ∧
      nodeVal X c0 x e.nodesOf i ≠ 0 := by
  have hi : i < e.nodesOf.length := (List.getElem?_eq_some_iff.mp hnd).1
  have hna : nodeArg e.nodesOf i = some (true, a) := by unfold nodeArg; rw [hnd]
  have hb := nodesOK_below c0 e hno i true a hna hi
  have hts : nodeVal X c0 x e.nodesOf i = X.exp (evF X c0 x a) := by
    unfold nodeVal; rw [hnd]; rfl
  rw [hts, evN_eq_evF X c0 x e.nodesOf i a hb]
  exact ⟨X.exp_deriv _, X.exp_ne _⟩

lemma sem_hlog (e : EE) (hno : nodesOK c0 e = true) (i : ℕ) (a : EE)
    (hnd : e.nodesOf[i]? = some (EE.log a)) :
    (nodeVal X c0 x e.nodesOf i)′ =
      (evN c0 x (nodeVal X c0 x e.nodesOf) e.nodesOf a)′ /
        evN c0 x (nodeVal X c0 x e.nodesOf) e.nodesOf a := by
  have hi : i < e.nodesOf.length := (List.getElem?_eq_some_iff.mp hnd).1
  have hna : nodeArg e.nodesOf i = some (false, a) := by unfold nodeArg; rw [hnd]
  have hb := nodesOK_below c0 e hno i false a hna hi
  have hts : nodeVal X c0 x e.nodesOf i = X.log (evF X c0 x a) := by
    unfold nodeVal; rw [hnd]; rfl
  rw [hts, evN_eq_evF X c0 x e.nodesOf i a hb]
  exact X.log_deriv _

lemma nodesOK_top (e : EE) (hno : nodesOK c0 e = true) :
    belowE e.nodesOf e.nodesOf.length e = true := by
  simp only [nodesOK, Bool.and_eq_true] at hno
  exact hno.1

/-- **`none` means not elementary**: about the value of the expression. -/
theorem integrateTF_none_sem (hx : x′ = 1) (e : EE) (h : frontOK c0 e = true)
    (hno : nodesOK c0 e = true)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (constants L)
      (insert x (nodeVal X c0 x e.nodesOf '' Set.Iio e.nodesOf.length)))
    (hw : integrateTF c0 e h = none) : ¬HasElementaryIntegral (evF X c0 x e) := by
  have := integrateTF_none_nat c0 e x (nodeVal X c0 x e.nodesOf) hx h hno
    (sem_hexp X c0 x e hno) (sem_hlog X c0 x e hno) hgen hw
  rwa [evN_eq_evF X c0 x e.nodesOf _ e (nodesOK_top c0 e hno)] at this

/-- **`some w` means elementary**: about the value of the expression. -/
theorem integrateTF_some_sem (hx : x′ = 1) (e : EE) (h : frontOK c0 e = true)
    (hno : nodesOK c0 e = true)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (constants L)
      (insert x (nodeVal X c0 x e.nodesOf '' Set.Iio e.nodesOf.length)))
    (w : ADW e.nodesOf.length) (hw : integrateTF c0 e h = some w) :
    HasElementaryIntegral (evF X c0 x e) ∧
      ∃ T : MTower (lineC c0) (ksOf (lineC c0) e) (constants L) L, ∃ q,
        T.ev e.nodesOf.length q = evF X c0 x e ∧ T.ValidW e.nodesOf.length q w := by
  have := integrateTF_some_nat c0 e x (nodeVal X c0 x e.nodesOf) hx h hno
    (sem_hexp X c0 x e hno) (sem_hlog X c0 x e hno) hgen w hw
  rwa [evN_eq_evF X c0 x e.nodesOf _ e (nodesOK_top c0 e hno)] at this

end Sem

/-! ### Dependent exponentials: the rewriting and its correctness -/

namespace EE

/-- A product without the factor `1`. -/
def mulS (a b : EE) : EE := if a = cst 1 then b else if b = cst 1 then a else mul a b

/-- The rational factor: `e = c · e'`. -/
def scal : EE → ℚ × EE
  | cst c => (c, cst 1)
  | mul a b => ((scal a).1 * (scal b).1, mulS (scal a).2 (scal b).2)
  | neg a => (-(scal a).1, (scal a).2)
  | inv a => ((scal a).1⁻¹, if (scal a).2 = cst 1 then cst 1 else inv (scal a).2)
  | e => (1, e)

/-- `gᵏ`, with `g¹ = g`. -/
def zpowS (g : EE) (k : ℤ) : EE := if k = 1 then g else zpowE g k

/-- `exp u` for `u = c · u'`: a power of `exp u'` when `c` is an integer. -/
def expG (u : EE) : EE :=
  if (scal u).1 = 1 then exp (scal u).2
  else if (scal u).1.den = 1 then zpowE (exp (scal u).2) (scal u).1.num
  else exp (mul (cst (scal u).1) (scal u).2)

/-- `exp u`, split along sums, negatives and integer multiples. -/
def expS : EE → EE
  | add u v => mul (expS u) (expS v)
  | neg u => inv (expS u)
  | x => expG x
  | y => expG y
  | cst c => expG (cst c)
  | mul a b => expG (mul a b)
  | inv a => expG (inv a)
  | exp a => expG (exp a)
  | log a => expG (log a)

/-- The rewriting of the exponentials (bottom-up); logarithms are kept. -/
def normS : EE → EE
  | x => x
  | y => y
  | cst c => cst c
  | add a b => add (normS a) (normS b)
  | mul a b => mul (normS a) (normS b)
  | neg a => neg (normS a)
  | inv a => inv (normS a)
  | exp a => expS (normS a)
  | log a => log (normS a)

/-- The common generator for `exp a`, `a'` being the rewritten argument. -/
def expC (atoms : List (ℚ × EE)) : EE → EE → EE
  | mul (cst _) u, mul (cst c) u' =>
    let D := atomDen atoms u
    if D ≤ 1 ∨ (c * D).den ≠ 1 then exp (mul (cst c) u')
    else zpowS (exp (mul (cst (1 / D)) u')) (c * D).num
  | a, a' =>
    let D := atomDen atoms a
    if D ≤ 1 then exp a' else pow (exp (mul (cst (1 / D)) a')) D

/-- **Common generators**: `exp(c u) = exp(u/D)^{c D}`. -/
def commonExpS (atoms : List (ℚ × EE)) : EE → EE
  | x => x
  | y => y
  | cst c => cst c
  | add a b => add (commonExpS atoms a) (commonExpS atoms b)
  | mul a b => mul (commonExpS atoms a) (commonExpS atoms b)
  | neg a => neg (commonExpS atoms a)
  | inv a => inv (commonExpS atoms a)
  | log a => log (commonExpS atoms a)
  | exp a => expC atoms a (commonExpS atoms a)

/-- **The rewriting of dependent exponentials.** -/
def normalizeS (e : EE) : EE := commonExpS (expAtoms (normS e)) (normS e)

end EE

section Laws

variable (X : ExpLog L) (c0 : CPoly ℚ) (x : L)
variable (hadd : ∀ a b : L, X.exp (a + b) = X.exp a * X.exp b)

include hadd

lemma ExpLog.exp_zero : X.exp 0 = 1 :=
  mul_left_cancel₀ (X.exp_ne 0) (by rw [← hadd, add_zero, mul_one])

lemma ExpLog.exp_neg (a : L) : X.exp (-a) = (X.exp a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← hadd, neg_add_cancel, X.exp_zero hadd])

lemma ExpLog.exp_nsmul (n : ℕ) (a : L) : X.exp ((n : L) * a) = X.exp a ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, X.exp_zero hadd, pow_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, ih, pow_succ]

lemma ExpLog.exp_zsmul (k : ℤ) (a : L) : X.exp ((k : L) * a) = X.exp a ^ k := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [Int.cast_natCast, zpow_natCast, X.exp_nsmul hadd]
  · rw [Int.cast_neg, Int.cast_natCast, neg_mul, X.exp_neg hadd, X.exp_nsmul hadd, zpow_neg,
      zpow_natCast]

omit hadd in
lemma evF_pow (g : EE) (k : ℕ) : evF X c0 x (EE.pow g k) = evF X c0 x g ^ k := by
  induction k with
  | zero => simp [EE.pow, evF]
  | succ k ih => simp only [EE.pow, evF, ih, pow_succ]

omit hadd in
lemma evF_zpowE (g : EE) (k : ℤ) : evF X c0 x (EE.zpowE g k) = evF X c0 x g ^ k := by
  unfold EE.zpowE
  split_ifs with hk
  · rw [evF_pow]
    conv_rhs => rw [← Int.toNat_of_nonneg hk]
    rw [zpow_natCast]
  · have hk' : k = -(k.natAbs : ℤ) := by omega
    conv_rhs => rw [hk']
    rw [zpow_neg, zpow_natCast]
    simp only [evF, evF_pow]

omit hadd in
lemma evF_mulS (a b : EE) : evF X c0 x (EE.mulS a b) = evF X c0 x a * evF X c0 x b := by
  unfold EE.mulS
  split_ifs with h1 h2
  · rw [h1]; simp [evF]
  · rw [h2]; simp [evF]
  · rfl

omit hadd in
/-- The rational factor is a factor. -/
theorem evF_scal : ∀ e : EE, evF X c0 x e = ((EE.scal e).1 : L) * evF X c0 x (EE.scal e).2
  | EE.cst c => by simp [EE.scal, evF]
  | EE.mul a b => by
    simp only [EE.scal, evF_mulS, Rat.cast_mul]
    rw [evF, evF_scal a, evF_scal b]
    ring
  | EE.neg a => by
    simp only [EE.scal, Rat.cast_neg]
    rw [evF, evF_scal a]
    ring
  | EE.inv a => by
    simp only [EE.scal, Rat.cast_inv]
    rw [evF, evF_scal a, mul_inv]
    split_ifs with h
    · rw [h]; simp [evF]
    · rfl
  | EE.x => by simp [EE.scal]
  | EE.y => by simp [EE.scal]
  | EE.add _ _ => by simp [EE.scal]
  | EE.exp _ => by simp [EE.scal]
  | EE.log _ => by simp [EE.scal]

theorem evF_expG (u : EE) : evF X c0 x (EE.expG u) = X.exp (evF X c0 x u) := by
  unfold EE.expG
  rw [evF_scal X c0 x u]
  split_ifs with h1 hc
  · rw [h1, Rat.cast_one, one_mul]; rfl
  · rw [evF_zpowE]
    change X.exp (evF X c0 x (EE.scal u).2) ^ _ = _
    rw [← X.exp_zsmul hadd]
    congr 2
    rw [Rat.cast_def (EE.scal u).1, hc, Nat.cast_one, div_one]
  · rfl

theorem evF_expS : ∀ u : EE, evF X c0 x (EE.expS u) = X.exp (evF X c0 x u)
  | EE.add u v => by
    simp only [EE.expS, evF, evF_expS u, evF_expS v, hadd]
  | EE.neg u => by
    simp only [EE.expS, evF, evF_expS u, X.exp_neg hadd]
  | EE.x => evF_expG X c0 x hadd _
  | EE.y => evF_expG X c0 x hadd _
  | EE.cst _ => evF_expG X c0 x hadd _
  | EE.mul _ _ => evF_expG X c0 x hadd _
  | EE.inv _ => evF_expG X c0 x hadd _
  | EE.exp _ => evF_expG X c0 x hadd _
  | EE.log _ => evF_expG X c0 x hadd _

theorem evF_normS : ∀ e : EE, evF X c0 x (EE.normS e) = evF X c0 x e
  | EE.x => rfl
  | EE.y => rfl
  | EE.cst _ => rfl
  | EE.add a b => by simp only [EE.normS, evF, evF_normS a, evF_normS b]
  | EE.mul a b => by simp only [EE.normS, evF, evF_normS a, evF_normS b]
  | EE.neg a => by simp only [EE.normS, evF, evF_normS a]
  | EE.inv a => by simp only [EE.normS, evF, evF_normS a]
  | EE.exp a => by simp only [EE.normS, evF, evF_expS X c0 x hadd, evF_normS a]
  | EE.log a => by simp only [EE.normS, evF, evF_normS a]

lemma exp_gen (D : ℕ) (hD : D ≠ 0) (v : L) :
    X.exp (((1 / (D : ℚ) : ℚ) : L) * v) ^ D = X.exp v := by
  rw [← X.exp_nsmul hadd]
  congr 1
  have : (D : L) ≠ 0 := Nat.cast_ne_zero.mpr hD
  push_cast
  field_simp

omit hadd in
lemma evF_zpowS (g : EE) (k : ℤ) : evF X c0 x (EE.zpowS g k) = evF X c0 x g ^ k := by
  unfold EE.zpowS
  split_ifs with hk
  · rw [hk, zpow_one]
  · exact evF_zpowE X c0 x g k

theorem evF_expC (atoms : List (ℚ × EE)) (a a' : EE) (h : evF X c0 x a' = evF X c0 x a) :
    evF X c0 x (EE.expC atoms a a') = X.exp (evF X c0 x a) := by
  unfold EE.expC
  split
  · rename_i c0' u c u'
    simp only
    split_ifs with hD
    · rw [← h]; rfl
    · rw [not_or, not_le, not_not] at hD
      obtain ⟨hD1, hden⟩ := hD
      rw [evF_zpowS, ← h]
      have hk : (((c * (EE.atomDen atoms u : ℚ)).num : ℤ) : ℚ) = c * (EE.atomDen atoms u : ℚ) :=
        Rat.coe_int_num_of_den_eq_one hden
      have hDne : ((EE.atomDen atoms u : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      change X.exp (((1 / (EE.atomDen atoms u : ℚ) : ℚ) : L) * evF X c0 x u') ^ _ =
        X.exp ((c : L) * evF X c0 x u')
      rw [← X.exp_zsmul hadd]
      congr 1
      have hkL : (((c * (EE.atomDen atoms u : ℚ)).num : ℤ) : L) =
          (c : L) * (EE.atomDen atoms u : L) := by
        have := congrArg (fun q : ℚ ↦ (q : L)) hk
        simpa using this
      rw [hkL]
      push_cast
      field_simp
  · simp only
    split_ifs with hD
    · rw [← h]; rfl
    · rw [evF_pow, ← h]
      exact exp_gen X hadd _ (by omega) _

theorem evF_commonExpS (atoms : List (ℚ × EE)) :
    ∀ e : EE, evF X c0 x (EE.commonExpS atoms e) = evF X c0 x e
  | EE.x => rfl
  | EE.y => rfl
  | EE.cst _ => rfl
  | EE.add a b => by
    simp only [EE.commonExpS, evF, evF_commonExpS atoms a, evF_commonExpS atoms b]
  | EE.mul a b => by
    simp only [EE.commonExpS, evF, evF_commonExpS atoms a, evF_commonExpS atoms b]
  | EE.neg a => by simp only [EE.commonExpS, evF, evF_commonExpS atoms a]
  | EE.inv a => by simp only [EE.commonExpS, evF, evF_commonExpS atoms a]
  | EE.log a => by simp only [EE.commonExpS, evF, evF_commonExpS atoms a]
  | EE.exp a => by
    simp only [EE.commonExpS]
    rw [evF_expC X c0 x hadd atoms a _ (evF_commonExpS atoms a)]
    rfl

/-- **The rewriting preserves the value**, for an additive `exp`. -/
theorem evF_normalizeS (e : EE) : evF X c0 x e.normalizeS = evF X c0 x e := by
  unfold EE.normalizeS
  rw [evF_commonExpS X c0 x hadd, evF_normS X c0 x hadd]

/-- **Dependent exponentials, `none`**: the integrator on the rewritten expression decides the
expression itself. -/
theorem integrateS_none (hx : x′ = 1) (e : EE) (h : frontOK c0 e.normalizeS = true)
    (hno : nodesOK c0 e.normalizeS = true)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (constants L)
      (insert x (nodeVal X c0 x e.normalizeS.nodesOf '' Set.Iio e.normalizeS.nodesOf.length)))
    (hw : integrateTF c0 e.normalizeS h = none) : ¬HasElementaryIntegral (evF X c0 x e) := by
  rw [← evF_normalizeS X c0 x hadd e]
  exact integrateTF_none_sem X c0 x hx _ h hno hgen hw

/-- **Dependent exponentials, `some w`.** -/
theorem integrateS_some (hx : x′ = 1) (e : EE) (h : frontOK c0 e.normalizeS = true)
    (hno : nodesOK c0 e.normalizeS = true)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (constants L)
      (insert x (nodeVal X c0 x e.normalizeS.nodesOf '' Set.Iio e.normalizeS.nodesOf.length)))
    (w : ADW e.normalizeS.nodesOf.length) (hw : integrateTF c0 e.normalizeS h = some w) :
    HasElementaryIntegral (evF X c0 x e) ∧
      ∃ T : MTower (lineC c0) (ksOf (lineC c0) e.normalizeS) (constants L) L, ∃ q,
        T.ev e.normalizeS.nodesOf.length q = evF X c0 x e ∧
          T.ValidW e.normalizeS.nodesOf.length q w := by
  rw [← evF_normalizeS X c0 x hadd e]
  exact integrateTF_some_sem X c0 x hx _ h hno hgen w hw

end Laws

end Curves.MT.Front
