import RischTragerBronstein.Algebraic.Genus0AutoPt
import RischTragerBronstein.Algebraic.Genus0AutoRoot
import RischTragerBronstein.Algebraic.Genus0AutoSq

/-!
# A total decider for the function field of a conic with a rational point

For `y² = q(x)`, `q ∈ ℚ[x]` of degree `1` or `2`, and an integrand `u(x) + v(x) y`
(`ICode 0`), `conicDecide q A` finds a rational parametrisation of the conic (a rational root of
`q`, a rational point, or a square leading coefficient: `conicParams`, an untrusted search whose
result is checked) and answers by `elemNX` on the substituted integrand. There is no search bound
and no tower: `conicDecide_spec` states that every answer is the iff, by `genus0_root_decides`,
`genus0_pt_decides`, `genus0_sq_decides` — the substitution is part of the theorem.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Tower.Genus0Auto

open Tower Tower.PrimN Tower.NestP Tower.NestM Tower.NestX CPoly

/-- A code of value `0` at every level. -/
def zc : (m : ℕ) → ICode m
  | 0 => ((([] : CPoly ℚ), ([1] : CPoly ℚ)), (([] : CPoly ℚ), ([1] : CPoly ℚ)))
  | _ + 1 => (([] : List (ICode _)), ([] : List (ICode _)))

lemma wfI_zc : ∀ m, wfI m (zc m) = true
  | 0 => by decide
  | _ + 1 => rfl

/-- A rational parametrisation of a conic `y² = q(x)`. -/
inductive ConicParam where
  /-- `q = (x − e)(A x + k)` -/
  | root (e A k : ℚ)
  /-- `q = y₀² + d (x − x₀) + a (x − x₀)²` -/
  | pt (x₀ y₀ a d : ℚ)
  /-- `q = s² x² + b x + c` -/
  | sq (s b c : ℚ)

namespace ConicParam

/-- The polynomial `q` of the conic. -/
def poly : ConicParam → CPoly ℚ
  | root e A k => [-(e * k), k - A * e, A]
  | pt x₀ y₀ a d => [y₀ ^ 2 - d * x₀ + a * x₀ ^ 2, d - 2 * a * x₀, a]
  | sq s b c => [c, b, s ^ 2]

/-- The non-degeneracy conditions. -/
def ok : ConicParam → Bool
  | root e A k => decide (A * e + k ≠ 0)
  | pt _ y₀ a d => decide (d ^ 2 - 4 * a * y₀ ^ 2 ≠ 0)
  | sq s b c => decide (s ≠ 0) && decide (b ^ 2 - 4 * s ^ 2 * c ≠ 0)

/-- The decision for `u + v y` through the parametrisation. -/
def decide : ConicParam → ICode 0 → Bool
  | root e A k, I =>
    elemNX (fun m ↦ trK (rootP e A k) (rootQ e A k) (rootR e A k) (rootQ e A k) (rootρ e A k) m
        (IKind.prim (zc m)))
      (fun m ↦ tr (rootP e A k) (rootQ e A k) (rootR e A k) (rootQ e A k) m (zc m)) 0
      (scal (rootρ e A k) 0 (tr (rootP e A k) (rootQ e A k) (rootR e A k) (rootQ e A k) 0 I))
  | pt x₀ y₀ a d, I =>
    elemNX (fun m ↦ trK (ptP x₀ y₀ a d) (ptQ x₀ y₀ a d) (ptR x₀ y₀ a d) (ptQ x₀ y₀ a d)
        (ptρ x₀ y₀ a d) m (IKind.prim (zc m)))
      (fun m ↦ tr (ptP x₀ y₀ a d) (ptQ x₀ y₀ a d) (ptR x₀ y₀ a d) (ptQ x₀ y₀ a d) m (zc m)) 0
      (scal (ptρ x₀ y₀ a d) 0
        (tr (ptP x₀ y₀ a d) (ptQ x₀ y₀ a d) (ptR x₀ y₀ a d) (ptQ x₀ y₀ a d) 0 I))
  | sq s b c, I =>
    elemNX (fun m ↦ trK (eulerP s b c) (eulerQ s b c) (eulerR s b c) (eulerQ s b c)
        (eulerρ s b c) m (IKind.prim (zc m)))
      (fun m ↦ tr (eulerP s b c) (eulerQ s b c) (eulerR s b c) (eulerQ s b c) m (zc m)) 0
      (scal (eulerρ s b c) 0
        (tr (eulerP s b c) (eulerQ s b c) (eulerR s b c) (eulerQ s b c) 0 I))

end ConicParam

section Spec

variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma evI_zc (x y : E) (ts : ℕ → E) : ∀ m, evI Kc x y ts m (zc m) = 0
  | 0 => by simp [evI, zc, PrimN.evx, toPoly_nil]
  | _ + 1 => by simp [evI, zc]

/-- **The decision through a parametrisation is correct.** -/
theorem ConicParam.decide_spec (hC : ∀ c : Kc, c′ = 0)
    (hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x y : E) (hx : x′ = 1)
    (π : ConicParam) (hok : π.ok = true) (hy : y ^ 2 = aeval x (toPoly π.poly))
    (hgen : ∀ z : E, z ∈ IntermediateField.adjoin Kc ({x, y} : Set E))
    (I : ICode 0) (hw : wfI 0 I = true) :
    HasElementaryIntegral (evI Kc x y (fun _ ↦ 0) 0 I) ↔ π.decide I = true := by
  have hts : ∀ m, ((fun _ ↦ 0 : ℕ → E) m)′ =
      kderI Kc x y (fun _ ↦ 0) m (IKind.prim (zc m)) := fun m ↦ by
    simp only [kderI, evI_zc, map_zero]
  have hts0 : ∀ m (b : ICode m), (IKind.prim (zc m) : IKind m) = .exp b →
      (fun _ ↦ 0 : ℕ → E) m ≠ 0 := fun m b h ↦ by cases h
  have hwk : ∀ m, wfK m (IKind.prim (zc m)) = true := fun m ↦ wfI_zc m
  have hgen' : ∀ z : E, z ∈ IntermediateField.adjoin Kc
      (insert x (insert y ((fun _ ↦ 0 : ℕ → E) '' Set.Iio 0))) := fun z ↦ by
    have h0 : ((fun _ ↦ 0 : ℕ → E) '' Set.Iio 0) = ∅ := by
      ext w; simp
    rw [h0, LawfulSingleton.insert_empty_eq]
    exact hgen z
  cases π with
  | root e A k =>
    simp only [ConicParam.ok, decide_eq_true_eq] at hok
    have hy' : y ^ 2 = (x - e) * (A * x + k) := by
      rw [hy]
      simp only [ConicParam.poly, toPoly_cons, toPoly_nil, mul_zero, add_zero, map_add, map_mul,
        aeval_X, aeval_C, eq_ratCast]
      push_cast
      ring
    exact genus0_root_decides hC hCall x y hx e A k hok hy' _ zc _ hts hts0 hwk 0 hgen' rfl I hw
  | pt x₀ y₀ a d =>
    simp only [ConicParam.ok, decide_eq_true_eq] at hok
    have hy' : y ^ 2 = y₀ ^ 2 + d * (x - x₀) + a * (x - x₀) ^ 2 := by
      rw [hy]
      simp only [ConicParam.poly, toPoly_cons, toPoly_nil, mul_zero, add_zero, map_add, map_mul,
        aeval_X, aeval_C, eq_ratCast]
      push_cast
      ring
    exact genus0_pt_decides hC hCall x y hx x₀ y₀ a d hok hy' _ zc _ hts hts0 hwk 0 hgen' rfl I hw
  | sq s b c =>
    simp only [ConicParam.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hy' : y ^ 2 = s ^ 2 * x ^ 2 + b * x + c := by
      rw [hy]
      simp only [ConicParam.poly, toPoly_cons, toPoly_nil, mul_zero, add_zero, map_add, map_mul,
        aeval_X, aeval_C, eq_ratCast]
      push_cast
      ring
    exact genus0_sq_decides hC hCall x y hx s b c hok.1 hok.2 hy' _ zc _ hts hts0 hwk 0 hgen' rfl
      I hw

end Spec

/-! ### One exponential or logarithm over the conic -/

/-- The kinds of a tower of height one (zero codes above). -/
def iks1 (k : IKind 0) : (m : ℕ) → IKind m
  | 0 => k
  | m + 1 => IKind.prim (zc (m + 1))

/-- The logarithm arguments of a tower of height one. -/
def ilv1 (l : ICode 0) : (m : ℕ) → ICode m
  | 0 => l
  | m + 1 => zc (m + 1)

/-- The parametrisation data `(P, Q, R, ρ)` (`S = Q`). -/
def ConicParam.dat : ConicParam → CPoly ℚ × CPoly ℚ × CPoly ℚ × Code 1
  | .root e A k => (rootP e A k, rootQ e A k, rootR e A k, rootρ e A k)
  | .pt x₀ y₀ a d => (ptP x₀ y₀ a d, ptQ x₀ y₀ a d, ptR x₀ y₀ a d, ptρ x₀ y₀ a d)
  | .sq s b c => (eulerP s b c, eulerQ s b c, eulerR s b c, eulerρ s b c)

/-- **The decision for an integrand in `ℚ(x, y)(t)`**, `t` an exponential or a logarithm over the
conic (kind `k`, logarithm argument `l`): `none` if the tower is not certified or a code is not
well formed. -/
def ConicParam.decide1 (π : ConicParam) (k : IKind 0) (l : ICode 0) (I : ICode 1) : Option Bool :=
  let P := π.dat.1
  let Q := π.dat.2.1
  let R := π.dat.2.2.1
  let ρ := π.dat.2.2.2
  if certX (fun m ↦ trK P Q R Q ρ m (iks1 k m)) (fun m ↦ tr P Q R Q m (ilv1 l m)) 1 &&
      wfK 0 k && wfI 1 I then
    some (elemNX (fun m ↦ trK P Q R Q ρ m (iks1 k m)) (fun m ↦ tr P Q R Q m (ilv1 l m)) 1
      (scal ρ 1 (tr P Q R Q 1 I)))
  else none

section Spec1

variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The generators of a tower of height one. -/
def ts1 (t : E) : ℕ → E := fun m ↦ if m = 0 then t else 0

/-- **The decision over one exponential or logarithm on a conic is correct.** -/
theorem ConicParam.decide1_spec (hC : ∀ c : Kc, c′ = 0)
    (hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x y t : E) (hx : x′ = 1)
    (π : ConicParam) (hok : π.ok = true) (hy : y ^ 2 = aeval x (toPoly π.poly))
    (k : IKind 0) (l : ICode 0)
    (ht : t′ = kderI Kc x y (ts1 t) 0 k) (ht0 : ∀ b : ICode 0, k = .exp b → t ≠ 0)
    (hgen : ∀ z : E, z ∈ IntermediateField.adjoin Kc ({x, y, t} : Set E))
    (I : ICode 1) (b : Bool) (h : π.decide1 k l I = some b) :
    HasElementaryIntegral (evI Kc x y (ts1 t) 1 I) ↔ b = true := by
  unfold ConicParam.decide1 at h
  simp only at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hcert, hwk0⟩, hwI⟩ := hchk
  obtain rfl := Option.some.inj h
  have hts : ∀ m, (ts1 t m)′ = kderI Kc x y (ts1 t) m (iks1 k m) := by
    intro m
    cases m with
    | zero => simpa [ts1, iks1] using ht
    | succ m => simp only [ts1, iks1, kderI, evI_zc, map_zero, Nat.succ_ne_zero, if_false]
  have hts0 : ∀ m (a : ICode m), iks1 k m = .exp a → ts1 t m ≠ 0 := by
    intro m a ha
    cases m with
    | zero => simpa [ts1] using ht0 a ha
    | succ m => simp only [iks1] at ha; cases ha
  have hwk : ∀ m, wfK m (iks1 k m) = true := by
    intro m
    cases m with
    | zero => exact hwk0
    | succ m => exact wfI_zc (m + 1)
  have hgen' : ∀ z : E, z ∈ IntermediateField.adjoin Kc
      (insert x (insert y (ts1 t '' Set.Iio 1))) := fun z ↦ by
    have h1 : (ts1 t '' Set.Iio 1) = {t} := by
      ext w
      simp only [Set.mem_image, Set.mem_Iio, Nat.lt_one_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨m, rfl, rfl⟩; simp [ts1]
      · rintro rfl; exact ⟨0, rfl, by simp [ts1]⟩
    rw [h1]
    exact hgen z
  cases π with
  | root e A k' =>
    simp only [ConicParam.ok, decide_eq_true_eq] at hok
    have hy' : y ^ 2 = (x - e) * (A * x + k') := by
      rw [hy]
      simp only [ConicParam.poly, toPoly_cons, toPoly_nil, mul_zero, add_zero, map_add, map_mul,
        aeval_X, aeval_C, eq_ratCast]
      push_cast
      ring
    exact genus0_root_decides hC hCall x y hx e A k' hok hy' (iks1 k) (ilv1 l) (ts1 t) hts hts0 hwk
      1 hgen' hcert I hwI
  | pt x₀ y₀ a d =>
    simp only [ConicParam.ok, decide_eq_true_eq] at hok
    have hy' : y ^ 2 = y₀ ^ 2 + d * (x - x₀) + a * (x - x₀) ^ 2 := by
      rw [hy]
      simp only [ConicParam.poly, toPoly_cons, toPoly_nil, mul_zero, add_zero, map_add, map_mul,
        aeval_X, aeval_C, eq_ratCast]
      push_cast
      ring
    exact genus0_pt_decides hC hCall x y hx x₀ y₀ a d hok hy' (iks1 k) (ilv1 l) (ts1 t) hts hts0
      hwk 1 hgen' hcert I hwI
  | sq s b' c =>
    simp only [ConicParam.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hy' : y ^ 2 = s ^ 2 * x ^ 2 + b' * x + c := by
      rw [hy]
      simp only [ConicParam.poly, toPoly_cons, toPoly_nil, mul_zero, add_zero, map_add, map_mul,
        aeval_X, aeval_C, eq_ratCast]
      push_cast
      ring
    exact genus0_sq_decides hC hCall x y hx s b' c hok.1 hok.2 hy' (iks1 k) (ilv1 l) (ts1 t) hts
      hts0 hwk 1 hgen' hcert I hwI

end Spec1

/-! ### Finding a parametrisation (untrusted, checked) -/

/-- A square root in `ℚ`, if there is one. -/
def ratSqrt? (c : ℚ) : Option ℚ :=
  if 0 ≤ c.num ∧ c.num.toNat.sqrt ^ 2 = c.num.toNat ∧ c.den.sqrt ^ 2 = c.den then
    some ((c.num.toNat.sqrt : ℚ) / c.den.sqrt)
  else none

/-- Candidate parametrisations of `y² = q(x)`. -/
def conicParams (q : CPoly ℚ) : List ConicParam :=
  match trim q with
  | [c, b] => [ConicParam.root (-c / b) 0 b]
  | [c, b, a] =>
    let roots := match ratSqrt? (b * b - 4 * a * c) with
      | some r =>
        let e := (-b + r) / (2 * a)
        let e' := (-b - r) / (2 * a)
        [ConicParam.root e a (-a * e')]
      | none => []
    let cands : List ℚ := (List.range 21).flatMap fun n ↦ (List.range 6).flatMap fun d ↦
      [(n : ℚ) / (d + 1), -(n : ℚ) / (d + 1)]
    let pts := (cands.filterMap fun x₀ ↦
      (ratSqrt? (c + b * x₀ + a * x₀ * x₀)).map fun y₀ ↦
        ConicParam.pt x₀ y₀ a (2 * a * x₀ + b)).take 4
    let sqs := match ratSqrt? a with
      | some s => [ConicParam.sq s b c]
      | none => []
    roots ++ pts ++ sqs
  | _ => []

/-- **The total decider on a conic**: `none` when no parametrisation is found (or the integrand
has a zero denominator). -/
def conicDecide (q : CPoly ℚ) (I : ICode 0) : Option Bool :=
  if wfI 0 I then
    ((conicParams q).find? fun π ↦ π.ok && (trim π.poly == trim q)).map fun π ↦ π.decide I
  else none

/-- **The total decider over one exponential or logarithm on a conic.** -/
def conicDecide1 (q : CPoly ℚ) (k : IKind 0) (l : ICode 0) (I : ICode 1) : Option Bool :=
  ((conicParams q).find? fun π ↦ π.ok && (trim π.poly == trim q)).bind fun π ↦ π.decide1 k l I

section Spec2

variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `conicDecide` is correct**: for `y² = q(x)` and `E = Kc(x, y)`,
`∫ (u(x) + v(x) y)` is elementary iff the answer is `true`. -/
theorem conicDecide_spec (hC : ∀ c : Kc, c′ = 0)
    (hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x y : E) (hx : x′ = 1)
    (q : CPoly ℚ) (hy : y ^ 2 = aeval x (toPoly q))
    (hgen : ∀ z : E, z ∈ IntermediateField.adjoin Kc ({x, y} : Set E))
    (I : ICode 0) (b : Bool) (h : conicDecide q I = some b) :
    HasElementaryIntegral (evI Kc x y (fun _ ↦ 0) 0 I) ↔ b = true := by
  unfold conicDecide at h
  split_ifs at h with hw
  obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp h
  have hπ' := List.find?_some hπ
  simp only [Bool.and_eq_true, beq_iff_eq] at hπ'
  obtain ⟨hok, hq⟩ := hπ'
  have hy' : y ^ 2 = aeval x (toPoly π.poly) := by
    rw [hy, ← toPoly_trim q, ← hq, toPoly_trim]
  exact ConicParam.decide_spec hC hCall x y hx π hok hy' hgen I hw

/-- **Every answer of `conicDecide1` is correct.** -/
theorem conicDecide1_spec (hC : ∀ c : Kc, c′ = 0)
    (hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x y t : E) (hx : x′ = 1)
    (q : CPoly ℚ) (hy : y ^ 2 = aeval x (toPoly q)) (k : IKind 0) (l : ICode 0)
    (ht : t′ = kderI Kc x y (ts1 t) 0 k) (ht0 : ∀ b : ICode 0, k = .exp b → t ≠ 0)
    (hgen : ∀ z : E, z ∈ IntermediateField.adjoin Kc ({x, y, t} : Set E))
    (I : ICode 1) (b : Bool) (h : conicDecide1 q k l I = some b) :
    HasElementaryIntegral (evI Kc x y (ts1 t) 1 I) ↔ b = true := by
  unfold conicDecide1 at h
  obtain ⟨π, hπ, hd⟩ := Option.bind_eq_some_iff.mp h
  have hπ' := List.find?_some hπ
  simp only [Bool.and_eq_true, beq_iff_eq] at hπ'
  obtain ⟨hok, hq⟩ := hπ'
  have hy' : y ^ 2 = aeval x (toPoly π.poly) := by
    rw [hy, ← toPoly_trim q, ← hq, toPoly_trim]
  exact ConicParam.decide1_spec hC hCall x y t hx π hok hy' k l ht ht0 hgen I b hd

end Spec2

end Tower.Genus0Auto
