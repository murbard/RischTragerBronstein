import RischTragerBronstein.Mixed.PowRead228

/-!
# Dependent exponentials and logarithms rewritten, as identities of the functions (a274, Q2)

When the certificate of the tower of an expression fails at a node, the node depends on the
nodes below it (`Mixed/MTRelC.lean`): a dependent exponential `exp(a)` with
`a = ∑ nᵢ bᵢ + ∑ mⱼ log(vⱼ)` (integers `nᵢ, mⱼ`) is `∏ exp(bᵢ)^{nᵢ} ∏ vⱼ^{mⱼ}`, and a dependent
logarithm `log(v)` with `vᵈ = ∏ exp(bᵢ)^{nᵢ} ∏ wⱼ^{mⱼ}` is `(∑ nᵢ bᵢ + ∑ mⱼ log(wⱼ))/d`. In an
abstract differential field these hold only up to a constant factor, resp. an additive constant.
For the FUNCTIONS typed (complex `exp`, principal `log`, as in `Uni.RM.fv`) they are identities
near a point, which this file proves, so no constant is left free:

* `Step.expP a le ll lr`: `exp(a) ↦ ∏ exp(b)^n ∏ v^m ∏ root(d, w)^k`. Checked by `req` (the
  exponent `a` equals `∑ n b + ∑ m log(v) + ∑ (k/d) log(w)` as a rational function in the atoms
  `x` and the nodes, denominators non-zero at the point by rational enclosures) and `nzChk` on
  the `v`, `w`. An identity of `exp` wherever the `v`, `w` are non-zero (`exp_add`,
  `exp(m log v) = v^m`, `root(d, w) = exp(log(w)/d)` the principal root): no condition of sign.
* `Step.logS v d le ll`: `log(v) ↦ (∑ n b + ∑ m log(w))/d`. Checked by `req` on
  `vᵈ = ∏ exp(b)^n ∏ w^m`, with `v` and the `w` positive reals and the `b` real at the point
  (`rposChk`, `realChk`: enclosures); then the two sides differ by a constant of `2πi ℤ/d` which
  is `0` at the point (principal branch).
* `Step.ok_spec`: the old and the new subterm have the same function near the point.
* `runPlan t plan e`: the steps applied in order (`replU`), each checked at the rational point
  `t`, the expression good at `t` after each step (`Uni.RM.goodChk`).
* **`hei_runPlan`**: `runPlan t plan e = some e'` and `e` good at `t` give
  `HasElementaryIntegral (gR t ov0 e) ↔ HasElementaryIntegral (gR t ov0 e')`: the input and the
  rewritten expression have an elementary integral together, each over the differential field
  generated over `ℂ` by the germs at `t` of `x` and of its own node functions.

* `canon`, `fv_canon`, `hei_canon`: a canonical form (products associated to the left, no
  factor `1`, signs and rational constants gathered) with the same function everywhere, used to
  compare the printed reading, parsed back, with the expression of the theorem.

The plan is data: who proposes it does not matter (`Mixed/DepBuild274.lean` reads it off
`relQC`). No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Differential Filter Topology

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.show false

namespace Uni.DR

open Uni.RM Uni.GE Uni.HR Uni.CR179

/-! ### Rational functions in atoms -/

/-- Numerator and denominator: sums, products, negations and inverses expanded; every other
subterm is an atom. -/
def nd : UE → UE × UE
  | .add a b => (.add (.mul (nd a).1 (nd b).2) (.mul (nd b).1 (nd a).2), .mul (nd a).2 (nd b).2)
  | .mul a b => (.mul (nd a).1 (nd b).1, .mul (nd a).2 (nd b).2)
  | .neg a => (.neg (nd a).1, (nd a).2)
  | .inv a => ((nd a).2, (nd a).1)
  | .x => (.x, .cst 1)
  | .cst c => (.cst c, .cst 1)
  | .root n a => (.root n a, .cst 1)
  | .exp a => (.exp a, .cst 1)
  | .log a => (.log a, .cst 1)
  | .atan a => (.atan a, .cst 1)

/-- The arguments of the inverses (outside the nodes) are non-zero at `z`. -/
def DN (z : ℂ) : UE → Prop
  | .add a b => DN z a ∧ DN z b
  | .mul a b => DN z a ∧ DN z b
  | .neg a => DN z a
  | .inv a => DN z a ∧ fv ov0 a z ≠ 0
  | .x => True
  | .cst _ => True
  | .root _ _ => True
  | .exp _ => True
  | .log _ => True
  | .atan _ => True

/-- The check of `DN` near the rational point `t`: the enclosure of each inverted subterm does
not contain `0`. -/
def dnChk (t : ℚ) : UE → Bool
  | .add a b => dnChk t a && dnChk t b
  | .mul a b => dnChk t a && dnChk t b
  | .neg a => dnChk t a
  | .inv a => dnChk t a && nzChk t a
  | .x => true
  | .cst _ => true
  | .root _ _ => true
  | .exp _ => true
  | .log _ => true
  | .atan _ => true

theorem dnChk_spec {t : ℚ} : ∀ a : UE, dnChk t a = true → ∀ᶠ z in 𝓝 (t : ℂ), DN z a
  | .add a b, h => by
    simp only [dnChk, Bool.and_eq_true] at h
    filter_upwards [dnChk_spec a h.1, dnChk_spec b h.2] with z ha hb
    exact ⟨ha, hb⟩
  | .mul a b, h => by
    simp only [dnChk, Bool.and_eq_true] at h
    filter_upwards [dnChk_spec a h.1, dnChk_spec b h.2] with z ha hb
    exact ⟨ha, hb⟩
  | .neg a, h => by
    simp only [dnChk] at h
    filter_upwards [dnChk_spec a h] with z ha
    exact ha
  | .inv a, h => by
    simp only [dnChk, Bool.and_eq_true] at h
    filter_upwards [dnChk_spec a h.1, nzChk_spec h.2] with z ha hb
    exact ⟨ha, hb⟩
  | .x, _ => Eventually.of_forall fun _ ↦ trivial
  | .cst _, _ => Eventually.of_forall fun _ ↦ trivial
  | .root _ _, _ => Eventually.of_forall fun _ ↦ trivial
  | .exp _, _ => Eventually.of_forall fun _ ↦ trivial
  | .log _, _ => Eventually.of_forall fun _ ↦ trivial
  | .atan _, _ => Eventually.of_forall fun _ ↦ trivial

lemma fv_cst_one (z : ℂ) : fv ov0 (.cst 1) z = 1 := by
  show ((1 : ℚ) : ℂ) = 1
  norm_num

/-- **The value is numerator over denominator**, where the inverted subterms are non-zero. -/
theorem nd_spec (z : ℂ) : ∀ a : UE, DN z a →
    fv ov0 (nd a).2 z ≠ 0 ∧ fv ov0 a z = fv ov0 (nd a).1 z / fv ov0 (nd a).2 z
  | .add a b, h => by
    obtain ⟨ha0, ha⟩ := nd_spec z a h.1
    obtain ⟨hb0, hb⟩ := nd_spec z b h.2
    refine ⟨mul_ne_zero ha0 hb0, ?_⟩
    show fv ov0 a z + fv ov0 b z =
      (fv ov0 (nd a).1 z * fv ov0 (nd b).2 z + fv ov0 (nd b).1 z * fv ov0 (nd a).2 z) /
        (fv ov0 (nd a).2 z * fv ov0 (nd b).2 z)
    rw [ha, hb]
    field_simp
  | .mul a b, h => by
    obtain ⟨ha0, ha⟩ := nd_spec z a h.1
    obtain ⟨hb0, hb⟩ := nd_spec z b h.2
    refine ⟨mul_ne_zero ha0 hb0, ?_⟩
    show fv ov0 a z * fv ov0 b z =
      (fv ov0 (nd a).1 z * fv ov0 (nd b).1 z) / (fv ov0 (nd a).2 z * fv ov0 (nd b).2 z)
    rw [ha, hb]
    field_simp
  | .neg a, h => by
    obtain ⟨ha0, ha⟩ := nd_spec z a h
    refine ⟨ha0, ?_⟩
    show -fv ov0 a z = -fv ov0 (nd a).1 z / fv ov0 (nd a).2 z
    rw [ha, neg_div]
  | .inv a, h => by
    obtain ⟨ha0, ha⟩ := nd_spec z a h.1
    have hn : fv ov0 (nd a).1 z ≠ 0 := by
      intro h0
      apply h.2
      rw [ha, h0, zero_div]
    refine ⟨hn, ?_⟩
    show (fv ov0 a z)⁻¹ = fv ov0 (nd a).2 z / fv ov0 (nd a).1 z
    rw [ha, inv_div]
  | .x, _ => ⟨by rw [nd, fv_cst_one]; exact one_ne_zero, by rw [nd, fv_cst_one, div_one]⟩
  | .cst c, _ => ⟨by rw [nd, fv_cst_one]; exact one_ne_zero, by rw [nd, fv_cst_one, div_one]⟩
  | .root n a, _ => ⟨by rw [nd, fv_cst_one]; exact one_ne_zero, by rw [nd, fv_cst_one, div_one]⟩
  | .exp a, _ => ⟨by rw [nd, fv_cst_one]; exact one_ne_zero, by rw [nd, fv_cst_one, div_one]⟩
  | .log a, _ => ⟨by rw [nd, fv_cst_one]; exact one_ne_zero, by rw [nd, fv_cst_one, div_one]⟩
  | .atan a, _ => ⟨by rw [nd, fv_cst_one]; exact one_ne_zero, by rw [nd, fv_cst_one, div_one]⟩

/-- **Two expressions equal as rational functions in atoms**, the inverted subterms non-zero
near `t`. -/
def req (t : ℚ) (a b : UE) : Bool :=
  dnChk t a && dnChk t b && peq (.mul (nd a).1 (nd b).2) (.mul (nd b).1 (nd a).2)

theorem req_spec {t : ℚ} {a b : UE} (h : req t a b = true) :
    ∀ᶠ z in 𝓝 (t : ℂ), fv ov0 a z = fv ov0 b z := by
  simp only [req, Bool.and_eq_true] at h
  obtain ⟨⟨ha, hb⟩, hp⟩ := h
  filter_upwards [dnChk_spec a ha, dnChk_spec b hb] with z hza hzb
  obtain ⟨ha0, hae⟩ := nd_spec z a hza
  obtain ⟨hb0, hbe⟩ := nd_spec z b hzb
  have hpe : fv ov0 (nd a).1 z * fv ov0 (nd b).2 z = fv ov0 (nd b).1 z * fv ov0 (nd a).2 z :=
    peq_spec hp z
  rw [hae, hbe, div_eq_div_iff ha0 hb0]
  exact hpe

/-! ### Powers, sums and products as expressions -/

/-- `uᵏ`. -/
def powU (u : UE) : ℕ → UE
  | 0 => .cst 1
  | k + 1 => .mul (powU u k) u

lemma fv_powU (u : UE) (z : ℂ) : ∀ k : ℕ, fv ov0 (powU u k) z = fv ov0 u z ^ k
  | 0 => by rw [powU, fv_cst_one, pow_zero]
  | k + 1 => by
    show fv ov0 (powU u k) z * fv ov0 u z = _
    rw [fv_powU u z k, pow_succ]

/-- `uⁿ`, `n` an integer. -/
def zpowU (u : UE) (n : ℤ) : UE :=
  if n = 1 then u else if 0 ≤ n then powU u n.toNat else .inv (powU u n.natAbs)

lemma fv_zpowU (u : UE) (n : ℤ) (z : ℂ) : fv ov0 (zpowU u n) z = fv ov0 u z ^ n := by
  unfold zpowU
  split_ifs with h1 h0
  · rw [h1, zpow_one]
  · rw [fv_powU]
    conv_rhs => rw [← Int.toNat_of_nonneg h0]
    rw [zpow_natCast]
  · have hk : n = -(n.natAbs : ℤ) := by omega
    show (fv ov0 (powU u n.natAbs) z)⁻¹ = _
    rw [fv_powU]
    conv_rhs => rw [hk]
    rw [zpow_neg, zpow_natCast]

/-- `∑ nᵢ bᵢ`. -/
def sumB : List (UE × ℤ) → UE
  | [] => .cst 0
  | bn :: r => .add (.mul (.cst (bn.2 : ℚ)) bn.1) (sumB r)

/-- `∑ mⱼ log(vⱼ)`. -/
def sumL : List (UE × ℤ) → UE
  | [] => .cst 0
  | vn :: r => .add (.mul (.cst (vn.2 : ℚ)) (.log vn.1)) (sumL r)

/-- `∏ exp(bᵢ)^{nᵢ}`. -/
def prodB : List (UE × ℤ) → UE
  | [] => .cst 1
  | bn :: r => .mul (zpowU (.exp bn.1) bn.2) (prodB r)

/-- `∏ vⱼ^{mⱼ}`. -/
def prodL : List (UE × ℤ) → UE
  | [] => .cst 1
  | vn :: r => .mul (zpowU vn.1 vn.2) (prodL r)

lemma fv_cst_zero (z : ℂ) : fv ov0 (.cst 0) z = 0 := by
  show ((0 : ℚ) : ℂ) = 0
  norm_num

/-- **`∏ exp(bᵢ)^{nᵢ} = exp(∑ nᵢ bᵢ)`**, everywhere. -/
lemma fv_prodB (z : ℂ) : ∀ le : List (UE × ℤ),
    fv ov0 (prodB le) z = Complex.exp (fv ov0 (sumB le) z)
  | [] => by rw [prodB, sumB, fv_cst_one, fv_cst_zero, Complex.exp_zero]
  | bn :: r => by
    show fv ov0 (zpowU (.exp bn.1) bn.2) z * fv ov0 (prodB r) z =
      Complex.exp (((bn.2 : ℚ) : ℂ) * fv ov0 bn.1 z + fv ov0 (sumB r) z)
    rw [fv_zpowU, fv_prodB z r, Complex.exp_add]
    congr 1
    show Complex.exp (fv ov0 bn.1 z) ^ bn.2 = _
    rw [← Complex.exp_int_mul]
    push_cast
    rfl

lemma fv_sumL (z : ℂ) : ∀ ll : List (UE × ℤ), fv ov0 (sumL ll) z = lsum ll z
  | [] => by rw [sumL, fv_cst_zero]; rfl
  | vn :: r => by
    show ((vn.2 : ℚ) : ℂ) * Complex.log (fv ov0 vn.1 z) + fv ov0 (sumL r) z = _
    rw [fv_sumL z r]
    show _ = (vn.2 : ℂ) * Complex.log (fv ov0 vn.1 z) + lsum r z
    push_cast
    rfl

lemma fv_prodL (z : ℂ) : ∀ ll : List (UE × ℤ), fv ov0 (prodL ll) z = lprod ll z
  | [] => by rw [prodL, fv_cst_one]; rfl
  | vn :: r => by
    show fv ov0 (zpowU vn.1 vn.2) z * fv ov0 (prodL r) z = _
    rw [fv_zpowU, fv_prodL z r]
    rfl

/-- `∏ vⱼ^{mⱼ} = exp(∑ mⱼ log vⱼ)` where the `vⱼ` are non-zero. -/
lemma lprod_exp (z : ℂ) (ll : List (UE × ℤ)) (h : ∀ ak ∈ ll, fv ov0 ak.1 z ≠ 0) :
    lprod ll z = Complex.exp (lsum ll z) := by
  rw [← lprodC_one, ← exp_lsum 1 z ll h, one_mul]

/-- `∑ (mₖ/dₖ) log(vₖ)`. -/
def sumR : List (UE × ℕ × ℤ) → UE
  | [] => .cst 0
  | vr :: r => .add (.mul (.cst ((vr.2.2 : ℚ) / (vr.2.1 : ℚ))) (.log vr.1)) (sumR r)

/-- `∏ root(dₖ, vₖ)^{mₖ}`. -/
def prodR : List (UE × ℕ × ℤ) → UE
  | [] => .cst 1
  | vr :: r => .mul (zpowU (.root vr.2.1 vr.1) vr.2.2) (prodR r)

/-- **`∏ root(dₖ, vₖ)^{mₖ} = exp(∑ (mₖ/dₖ) log vₖ)`** where the `vₖ` are non-zero (the root
is the principal one, `v^(1/d) = exp(log(v)/d)`). -/
lemma fv_prodR (z : ℂ) : ∀ lr : List (UE × ℕ × ℤ),
    (∀ vr ∈ lr, fv ov0 vr.1 z ≠ 0 ∧ vr.2.1 ≠ 0) →
    fv ov0 (prodR lr) z = Complex.exp (fv ov0 (sumR lr) z)
  | [], _ => by rw [prodR, sumR, fv_cst_one, fv_cst_zero, Complex.exp_zero]
  | vr :: r, h => by
    obtain ⟨hv, hd⟩ := h vr (List.mem_cons_self ..)
    show fv ov0 (zpowU (.root vr.2.1 vr.1) vr.2.2) z * fv ov0 (prodR r) z =
      Complex.exp ((((vr.2.2 : ℚ) / (vr.2.1 : ℚ) : ℚ) : ℂ) * Complex.log (fv ov0 vr.1 z) +
        fv ov0 (sumR r) z)
    rw [fv_zpowU, fv_prodR z r fun w hw ↦ h w (List.mem_cons_of_mem _ hw), Complex.exp_add]
    congr 1
    show (fv ov0 vr.1 z ^ ((vr.2.1 : ℂ)⁻¹)) ^ vr.2.2 = _
    rw [Complex.cpow_def_of_ne_zero hv, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring

/-! ### Tidying: no factor `1`, no term `0` -/

/-- Products without the factor `1`, sums without the term `0` (outside the nodes). -/
def tidy : UE → UE
  | .add a b =>
    if tidy b = .cst 0 then tidy a else if tidy a = .cst 0 then tidy b
    else .add (tidy a) (tidy b)
  | .mul a b =>
    if tidy b = .cst 1 then tidy a else if tidy a = .cst 1 then tidy b
    else .mul (tidy a) (tidy b)
  | .neg a => .neg (tidy a)
  | .inv a => .inv (tidy a)
  | .x => .x
  | .cst c => .cst c
  | .root n a => .root n a
  | .exp a => .exp a
  | .log a => .log a
  | .atan a => .atan a

theorem fv_tidy (z : ℂ) : ∀ e : UE, fv ov0 (tidy e) z = fv ov0 e z
  | .add a b => by
    have ha := fv_tidy z a
    have hb := fv_tidy z b
    show _ = fv ov0 a z + fv ov0 b z
    unfold tidy
    split_ifs with h1 h2
    · rw [← hb, h1, fv_cst_zero, add_zero, ha]
    · rw [← ha, h2, fv_cst_zero, zero_add, hb]
    · show fv ov0 (tidy a) z + fv ov0 (tidy b) z = _
      rw [ha, hb]
  | .mul a b => by
    have ha := fv_tidy z a
    have hb := fv_tidy z b
    show _ = fv ov0 a z * fv ov0 b z
    unfold tidy
    split_ifs with h1 h2
    · rw [← hb, h1, fv_cst_one, mul_one, ha]
    · rw [← ha, h2, fv_cst_one, one_mul, hb]
    · show fv ov0 (tidy a) z * fv ov0 (tidy b) z = _
      rw [ha, hb]
  | .neg a => by
    show -fv ov0 (tidy a) z = -fv ov0 a z
    rw [fv_tidy z a]
  | .inv a => by
    show (fv ov0 (tidy a) z)⁻¹ = (fv ov0 a z)⁻¹
    rw [fv_tidy z a]
  | .x => rfl
  | .cst _ => rfl
  | .root _ _ => rfl
  | .exp _ => rfl
  | .log _ => rfl
  | .atan _ => rfl

/-! ### The steps -/

/-- The function of `a` is analytic at the rational point `t` with a real value there: `gk`
returns an enclosure. -/
def realChk (t : ℚ) (a : UE) : Bool :=
  match gk [] t a with
  | some (some _) => true
  | _ => false

theorem realChk_spec {t : ℚ} {a : UE} (h : realChk t a = true) :
    ContinuousAt (fv ov0 a) (t : ℂ) ∧ (fv ov0 a (t : ℂ)).im = 0 := by
  unfold realChk at h
  split at h
  · next r hgk =>
    obtain ⟨lo, hi⟩ := r
    obtain ⟨-, han, v, hv, -, -⟩ :=
      gk_good (ov := ov0) (ovs := []) (t := t) (fun _ _ h ↦ by cases h) a _ hgk
    exact ⟨han.continuousAt, by rw [hv, Complex.ofReal_im]⟩
  · cases h

/-- A rewriting step of a dependent node. -/
inductive Step
  /-- `exp(a) ↦ ∏ exp(b)^n ∏ v^m ∏ root(d, w)^k`, for
  `a = ∑ n b + ∑ m log(v) + ∑ (k/d) log(w)`. -/
  | expP (a : UE) (le ll : List (UE × ℤ)) (lr : List (UE × ℕ × ℤ))
  /-- `log(v) ↦ (∑ n b + ∑ m log(w))/d`, for `vᵈ = ∏ exp(b)^n ∏ w^m`. -/
  | logS (v : UE) (d : ℕ) (le ll : List (UE × ℤ))
  deriving Repr

/-- The subterm replaced. -/
def Step.old : Step → UE
  | .expP a _ _ _ => .exp a
  | .logS v _ _ _ => .log v

/-- The subterm put in its place. -/
def Step.new : Step → UE
  | .expP _ le ll lr => tidy (.mul (prodB le) (.mul (prodL ll) (prodR lr)))
  | .logS _ d le ll => tidy (.mul (.cst (1 / (d : ℚ))) (.add (sumB le) (sumL ll)))

/-- **The check of a step at the rational point `t`.** -/
def Step.ok (t : ℚ) : Step → Bool
  | .expP a le ll lr => req t a (.add (sumB le) (.add (sumL ll) (sumR lr))) &&
      (ll.all fun vn ↦ nzChk t vn.1) && lr.all fun vr ↦ nzChk t vr.1 && decide (vr.2.1 ≠ 0)
  | .logS v d le ll => decide (d ≠ 0) && rposChk t v && (ll.all fun vn ↦ rposChk t vn.1) &&
      (le.all fun bn ↦ realChk t bn.1) && req t (powU v d) (.mul (prodB le) (prodL ll))

lemma all_nz {t : ℚ} : ∀ ll : List (UE × ℤ), (ll.all fun vn ↦ nzChk t vn.1) = true →
    ∀ᶠ z in 𝓝 (t : ℂ), ∀ ak ∈ ll, fv ov0 ak.1 z ≠ 0
  | [], _ => Eventually.of_forall fun z ak hak ↦ by cases hak
  | vn :: r, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    filter_upwards [nzChk_spec h.1, all_nz r h.2] with z h1 h2 ak hak
    rcases List.mem_cons.mp hak with rfl | hr
    · exact h1
    · exact h2 _ hr

lemma all_nzR {t : ℚ} : ∀ lr : List (UE × ℕ × ℤ),
    (lr.all fun vr ↦ nzChk t vr.1 && decide (vr.2.1 ≠ 0)) = true →
    ∀ᶠ z in 𝓝 (t : ℂ), ∀ vr ∈ lr, fv ov0 vr.1 z ≠ 0 ∧ vr.2.1 ≠ 0
  | [], _ => Eventually.of_forall fun z ak hak ↦ by cases hak
  | vr :: r, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    filter_upwards [nzChk_spec h.1.1, all_nzR r (by simpa using h.2)] with z h1 h2 ak hak
    rcases List.mem_cons.mp hak with rfl | hr
    · exact ⟨h1, h.1.2⟩
    · exact h2 _ hr

/-- `∑ nᵢ bᵢ` is continuous with a real value at a point where the `bᵢ` are. -/
lemma sumB_real {t : ℚ} : ∀ le : List (UE × ℤ), (le.all fun bn ↦ realChk t bn.1) = true →
    ContinuousAt (fv ov0 (sumB le)) (t : ℂ) ∧ (fv ov0 (sumB le) (t : ℂ)).im = 0
  | [], _ => by
    refine ⟨?_, ?_⟩
    · show ContinuousAt (fun _ ↦ ((0 : ℚ) : ℂ)) (t : ℂ)
      exact continuousAt_const
    · rw [sumB, fv_cst_zero, Complex.zero_im]
  | bn :: r, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hc, hi⟩ := realChk_spec h.1
    obtain ⟨ihc, ihi⟩ := sumB_real r h.2
    refine ⟨?_, ?_⟩
    · show ContinuousAt (fun z ↦ ((bn.2 : ℚ) : ℂ) * fv ov0 bn.1 z + fv ov0 (sumB r) z) (t : ℂ)
      exact (continuousAt_const.mul hc).add ihc
    · show (((bn.2 : ℚ) : ℂ) * fv ov0 bn.1 (t : ℂ) + fv ov0 (sumB r) (t : ℂ)).im = 0
      rw [Complex.add_im, ihi, add_zero, Complex.mul_im, hi, mul_zero, zero_add]
      have : (((bn.2 : ℚ) : ℂ)).im = 0 := by
        rw [show ((bn.2 : ℚ) : ℂ) = (((bn.2 : ℚ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]
      rw [this, zero_mul]

lemma all_rpos {t : ℚ} (ll : List (UE × ℤ)) (h : (ll.all fun vn ↦ rposChk t vn.1) = true) :
    ∀ ak ∈ ll, RPos (t : ℂ) ak.1 := fun ak hak ↦
  rposChk_spec (List.all_eq_true.mp h ak hak)

/-- **The logarithm of a root of a product of powers and exponentials**, near a point where the
bases are positive reals and the exponents real. -/
theorem log_step {t : ℚ} {v : UE} {d : ℕ} {le ll : List (UE × ℤ)} (hd : d ≠ 0)
    (hv : RPos (t : ℂ) v) (hll : ∀ ak ∈ ll, RPos (t : ℂ) ak.1)
    (hle : ContinuousAt (fv ov0 (sumB le)) (t : ℂ) ∧ (fv ov0 (sumB le) (t : ℂ)).im = 0)
    (hp : ∀ᶠ z in 𝓝 (t : ℂ), fv ov0 (powU v d) z = fv ov0 (.mul (prodB le) (prodL ll)) z) :
    ∀ᶠ z in 𝓝 (t : ℂ), Complex.log (fv ov0 v z) =
      ((1 / (d : ℚ) : ℚ) : ℂ) * (fv ov0 (sumB le) z + fv ov0 (sumL ll) z) := by
  have hv1 : ∀ ak ∈ [(v, (d : ℤ))], RPos (t : ℂ) ak.1 := fun ak hak ↦ by
    rcases List.mem_cons.mp hak with rfl | hr
    · exact hv
    · cases hr
  obtain ⟨hc1, hi1, hn1⟩ := lsum_aux [(v, (d : ℤ))] hv1
  obtain ⟨hc2, hi2, hn2⟩ := lsum_aux ll hll
  set G : ℂ → ℂ := fun z ↦ lsum [(v, (d : ℤ))] z - (fv ov0 (sumB le) z + lsum ll z) with hG
  have hGc : ContinuousAt G (t : ℂ) := hc1.sub (hle.1.add hc2)
  have hGi : (G (t : ℂ)).im = 0 := by
    simp only [hG, Complex.sub_im, Complex.add_im, hi1, hi2, hle.2, add_zero, sub_zero]
  have hci : ContinuousAt (fun z ↦ (G z).im) (t : ℂ) :=
    Complex.continuous_im.continuousAt.comp hGc
  have hmem : Set.Ioo (-(2 * Real.pi)) (2 * Real.pi) ∈ 𝓝 ((G (t : ℂ)).im) := by
    rw [hGi]
    exact Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  filter_upwards [hp, hn1, hn2, hci.preimage_mem_nhds hmem] with z hz h1 h2 h3
  have hvz : fv ov0 v z ≠ 0 := h1 (v, (d : ℤ)) (List.mem_cons_self ..)
  have e1 : lsum [(v, (d : ℤ))] z = (d : ℂ) * Complex.log (fv ov0 v z) := by
    simp [lsum]
  have hexp : Complex.exp (lsum [(v, (d : ℤ))] z) =
      Complex.exp (fv ov0 (sumB le) z + lsum ll z) := by
    rw [e1, Complex.exp_add, ← fv_prodB, ← lprod_exp z ll h2, ← fv_prodL,
      show (d : ℂ) * Complex.log (fv ov0 v z) = ((d : ℕ) : ℂ) * Complex.log (fv ov0 v z) from rfl,
      Complex.exp_nat_mul, Complex.exp_log hvz, ← fv_powU, hz]
    rfl
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hGz : G z = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    simp only [hG]
    rw [hk]
    ring
  have him : (G z).im = (k : ℝ) * (2 * Real.pi) := by
    rw [hGz]
    simp
  have hk0 : k = 0 := by
    have h3' : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) ∧ (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
      rw [← him]; exact h3
    have hpi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
    have hlt : (k : ℝ) < 1 := by
      by_contra hge
      push Not at hge
      nlinarith [h3'.2]
    have hgt : (-1 : ℝ) < k := by
      by_contra hge
      push Not at hge
      nlinarith [h3'.1]
    have h1' : k < 1 := by exact_mod_cast hlt
    have h2' : -1 < k := by exact_mod_cast hgt
    omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero, e1] at hk
  rw [fv_sumL, ← hk]
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  push_cast
  field_simp

/-- **A checked step is an identity of the functions near `t`.** -/
theorem Step.ok_spec {t : ℚ} : ∀ s : Step, s.ok t = true →
    fv ov0 s.old =ᶠ[𝓝 (t : ℂ)] fv ov0 s.new
  | .expP a le ll lr, h => by
    simp only [Step.ok, Bool.and_eq_true] at h
    filter_upwards [req_spec h.1.1, all_nz ll h.1.2, all_nzR lr h.2] with z hz hnz hnr
    show Complex.exp (fv ov0 a z) =
      fv ov0 (tidy (.mul (prodB le) (.mul (prodL ll) (prodR lr)))) z
    rw [fv_tidy, hz]
    show Complex.exp (fv ov0 (sumB le) z + (fv ov0 (sumL ll) z + fv ov0 (sumR lr) z)) =
      fv ov0 (prodB le) z * (fv ov0 (prodL ll) z * fv ov0 (prodR lr) z)
    rw [Complex.exp_add, Complex.exp_add, fv_prodB, fv_prodL, lprod_exp z ll hnz, fv_sumL,
      fv_prodR z lr hnr]
  | .logS v d le ll, h => by
    simp only [Step.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hd, hv⟩, hll⟩, hle⟩, hp⟩ := h
    filter_upwards [log_step hd (rposChk_spec hv) (all_rpos ll hll) (sumB_real le hle)
      (req_spec hp)] with z hz
    show Complex.log (fv ov0 v z) =
      fv ov0 (tidy (.mul (.cst (1 / (d : ℚ))) (.add (sumB le) (sumL ll)))) z
    rw [fv_tidy, hz]
    rfl

/-! ### Plans -/

/-- **A plan applied and checked** at the rational point `t`: each step checked (`Step.ok`),
the expression good at `t` after it (`Uni.RM.goodChk`). -/
def runPlan (t : ℚ) : List Step → UE → Option UE
  | [], e => some e
  | s :: r, e =>
    if s.ok t && goodChk [] t (replU s.old s.new e) then runPlan t r (replU s.old s.new e)
    else none

/-- **The input and the rewritten expression have an elementary integral together**, each over
the differential field generated over `ℂ` by the germs at `t` of `x` and of its own node
functions: the rewriting is an identity of the functions near `t`. -/
theorem hei_runPlan {t : ℚ} : ∀ (pl : List Step) (e e' : UE), runPlan t pl e = some e' →
    Good (t : ℂ) ov0 e →
    Good (t : ℂ) ov0 e' ∧ (HasElementaryIntegral (gR (t : ℂ) ov0 e) ↔
      HasElementaryIntegral (gR (t : ℂ) ov0 e'))
  | [], e, e', h, hg => by
    obtain rfl : e = e' := Option.some.inj h
    exact ⟨hg, Iff.rfl⟩
  | s :: r, e, e', h, hg => by
    unfold runPlan at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    have hg1 : Good (t : ℂ) ov0 (replU s.old s.new e) :=
      goodChk_spec (fun _ _ h ↦ by cases h) hc.2
    obtain ⟨hg', hiff⟩ := hei_runPlan r _ e' h hg1
    exact ⟨hg', (hei_replU hg hg1 (Step.ok_spec s hc.1)).trans hiff⟩

/-- The function of the rewritten expression is the function of the input near `t`. -/
theorem fv_runPlan {t : ℚ} : ∀ (pl : List Step) (e e' : UE), runPlan t pl e = some e' →
    fv ov0 e =ᶠ[𝓝 (t : ℂ)] fv ov0 e'
  | [], e, e', h => by
    obtain rfl : e = e' := Option.some.inj h
    exact EventuallyEq.rfl
  | s :: r, e, e', h => by
    unfold runPlan at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    have h1 : fv ov0 e =ᶠ[𝓝 (t : ℂ)] fv ov0 (replU s.old s.new e) := by
      filter_upwards [Step.ok_spec s hc.1] with z hz
      exact (fv_replU s.old s.new z hz e).symm
    exact h1.trans (fv_runPlan r _ e' h)

/-! ### A canonical form for the printed reading -/

/-- A product from its constant and its other factors, associated to the left. -/
def mkP (p : ℚ × List UE) : UE :=
  match p.2 with
  | [] => .cst p.1
  | a :: r => if p.1 = 1 then r.foldl .mul a else (a :: r).foldl .mul (.cst p.1)

/-- **The constant and the other factors of a product**, the signs and the inverses of constants
in the constant, the arguments of sums, inverses and nodes in the same form. -/
def cf : UE → ℚ × List UE
  | .mul a b => ((cf a).1 * (cf b).1, (cf a).2 ++ (cf b).2)
  | .cst c => (c, [])
  | .neg a => (-(cf a).1, (cf a).2)
  | .inv a => if (cf a).2 = [] then ((cf a).1⁻¹, []) else (1, [.inv (mkP (cf a))])
  | .add a b => (1, [.add (mkP (cf a)) (mkP (cf b))])
  | .x => (1, [.x])
  | .root n a => (1, [.root n (mkP (cf a))])
  | .exp a => (1, [.exp (mkP (cf a))])
  | .log a => (1, [.log (mkP (cf a))])
  | .atan a => (1, [.atan (mkP (cf a))])

/-- **The canonical form**: the same function everywhere (`fv_canon`); two expressions that
differ by the association of the products, factors `1`, the place of the signs and the writing
of the rational constants have the same canonical form. -/
def canon (e : UE) : UE := mkP (cf e)

/-- The value of a constant and a list of factors. -/
noncomputable def fvp (z : ℂ) (p : ℚ × List UE) : ℂ := (p.1 : ℂ) * (p.2.map fun a ↦ fv ov0 a z).prod

lemma fv_foldl_mul (z : ℂ) : ∀ (l : List UE) (a : UE),
    fv ov0 (l.foldl .mul a) z = fv ov0 a z * (l.map fun a ↦ fv ov0 a z).prod
  | [], a => by simp
  | b :: l, a => by
    rw [List.foldl_cons, fv_foldl_mul z l (.mul a b), List.map_cons, List.prod_cons, ← mul_assoc]
    rfl

lemma fv_mkP (z : ℂ) (p : ℚ × List UE) : fv ov0 (mkP p) z = fvp z p := by
  obtain ⟨c, l⟩ := p
  cases l with
  | nil => simp [mkP, fvp, fv]
  | cons a r =>
    unfold mkP fvp
    simp only
    split_ifs with h1
    · rw [fv_foldl_mul, h1, List.map_cons, List.prod_cons]
      push_cast
      ring
    · rw [fv_foldl_mul]
      rfl

theorem cf_spec (z : ℂ) : ∀ e : UE, fvp z (cf e) = fv ov0 e z
  | .mul a b => by
    have ha := cf_spec z a
    have hb := cf_spec z b
    unfold fvp at ha hb ⊢
    show _ = fv ov0 a z * fv ov0 b z
    rw [← ha, ← hb, cf, List.map_append, List.prod_append]
    push_cast
    ring
  | .cst c => by simp [cf, fvp, fv]
  | .neg a => by
    have ha := cf_spec z a
    unfold fvp at ha ⊢
    show _ = -fv ov0 a z
    rw [← ha, cf]
    push_cast
    ring
  | .inv a => by
    have ha := cf_spec z a
    show _ = (fv ov0 a z)⁻¹
    unfold cf
    split_ifs with h
    · unfold fvp at ha ⊢
      rw [h] at ha
      rw [← ha]
      simp
    · unfold fvp
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      show ((1 : ℚ) : ℂ) * (fv ov0 (mkP (cf a)) z)⁻¹ = _
      rw [fv_mkP, ha]
      simp
  | .add a b => by
    have ha := cf_spec z a
    have hb := cf_spec z b
    unfold cf fvp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    show ((1 : ℚ) : ℂ) * (fv ov0 (mkP (cf a)) z + fv ov0 (mkP (cf b)) z) = fv ov0 a z + fv ov0 b z
    rw [fv_mkP, fv_mkP, ha, hb]
    simp
  | .x => by simp [cf, fvp]
  | .root n a => by
    have ha := cf_spec z a
    unfold cf fvp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    show ((1 : ℚ) : ℂ) * (fv ov0 (mkP (cf a)) z ^ ((n : ℂ)⁻¹)) = fv ov0 a z ^ ((n : ℂ)⁻¹)
    rw [fv_mkP, ha]
    simp
  | .exp a => by
    have ha := cf_spec z a
    unfold cf fvp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    show ((1 : ℚ) : ℂ) * Complex.exp (fv ov0 (mkP (cf a)) z) = Complex.exp (fv ov0 a z)
    rw [fv_mkP, ha]
    simp
  | .log a => by
    have ha := cf_spec z a
    unfold cf fvp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    show ((1 : ℚ) : ℂ) * Complex.log (fv ov0 (mkP (cf a)) z) = Complex.log (fv ov0 a z)
    rw [fv_mkP, ha]
    simp
  | .atan a => by
    have ha := cf_spec z a
    unfold cf fvp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    show ((1 : ℚ) : ℂ) * Complex.arctan (fv ov0 (mkP (cf a)) z) = Complex.arctan (fv ov0 a z)
    rw [fv_mkP, ha]
    simp

/-- **The canonical form has the same function**, everywhere. -/
theorem fv_canon (z : ℂ) (e : UE) : fv ov0 (canon e) z = fv ov0 e z := by
  rw [canon, fv_mkP, cf_spec]

/-- **Two expressions with one canonical form have an elementary integral together** at a point
good for both. -/
theorem hei_canon {z₀ : ℂ} {a b : UE} (h : canon a = canon b) (hga : Good z₀ ov0 a)
    (hgb : Good z₀ ov0 b) :
    HasElementaryIntegral (gR z₀ ov0 a) ↔ HasElementaryIntegral (gR z₀ ov0 b) :=
  hei_germ_eq' hga hgb (Eventually.of_forall fun z ↦ by rw [← fv_canon z a, h, fv_canon])

end Uni.DR
