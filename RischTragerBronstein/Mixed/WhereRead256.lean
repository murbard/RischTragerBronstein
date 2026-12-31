import RischTragerBronstein.Mixed.WhereCurve183
import RischTragerBronstein.Mixed.ExpCurve215

/-!
# `where` curves read as radicals: the node hypotheses checked, and the two roots of a quadratic (a256)

a179's and a215's readings of `g(x, y) where yⁿ = a`, `y² + b y + c₀ = 0`, `c y² + c₁ y + c₀ = 0`
substitute a radical for `y`. `Uni.WC.whereRad_spec` (a183) says that the answer of a correct
decider on the read expression is the decision for **every** root `y` of the curve, under node
hypotheses (`hne`, `hwe`, `hre`, `haw`, `hnr`: the radical is a node of the read expression and
is not a node of the tower) that the command line never tested: with `hnr` false (`… sqrt(x) …
where y² = x`) the read expression identifies `y` with the radical typed in the integrand, and
the answer is for that root alone.

* `radChk n a e`: a Boolean test of the node hypotheses for the radical `root(a, n)` and the
  read expression `e`, the tower being `tower (root n a) a e` (the sum of the nodes of `e` other
  than the radical, and `a`); **`whereRad_chk`**: `whereRad_spec` with its five node hypotheses
  replaced by `radChk n a e = true`. `whereSq_chk`, `whereSqNM_chk`: the same for the two
  quadratic readings.
* **The two roots of a quadratic**: in a field where the node `root(a, 2)` has a value `r`
  (`r² = a`), every root `y` of the curve is the value of one of two expressions
  (`rad2_two`: `y = r` or `y = −r`; `sq_two`: `y = r − b/2` or `y = −r − b/2`, the values of
  `WC.sqY` and `sqYm`; `sqNM_two`: `y = (r − c₁/2)/c` or `y = (−r − c₁/2)/c`). No hypothesis on
  the nodes of the integrand: the command line decides the integrand with each of the two
  expressions, also when the radical is a node of the integrand as typed or the curve is
  reducible (`y² = x²`).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Differential

namespace Uni

namespace WR256

/-- A node of an expression is one of its own nodes. -/
lemma self_mem : ∀ (e s : UE), s ∈ e.nodes → s ∈ s.nodes
  | .x, s, h => by cases h
  | .cst _, s, h => by cases h
  | .add a b, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact self_mem a s h
    · exact self_mem b s h
  | .mul a b, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact self_mem a s h
    · exact self_mem b s h
  | .neg a, s, h => self_mem a s h
  | .inv a, s, h => self_mem a s h
  | .root n a, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact self_mem a s h
    · rw [List.mem_singleton.mp h]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  | .exp a, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact self_mem a s h
    · rw [List.mem_singleton.mp h]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  | .log a, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact self_mem a s h
    · rw [List.mem_singleton.mp h]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  | .atan a, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact self_mem a s h
    · rw [List.mem_singleton.mp h]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- The sum of the expressions of a list and of `a`. -/
def sumL (L : List UE) (a : UE) : UE := L.foldr UE.add a

lemma mem_sumL (a : UE) (t : UE) : ∀ L : List UE,
    t ∈ (sumL L a).nodes ↔ (∃ s ∈ L, t ∈ s.nodes) ∨ t ∈ a.nodes
  | [] => by simp [sumL]
  | s :: L => by
    have ih := mem_sumL a t L
    simp only [sumL, List.foldr_cons, UE.nodes, List.mem_append] at ih ⊢
    rw [ih]
    constructor
    · rintro (h | ⟨s', hs', ht⟩ | h)
      · exact Or.inl ⟨s, List.mem_cons_self, h⟩
      · exact Or.inl ⟨s', List.mem_cons_of_mem _ hs', ht⟩
      · exact Or.inr h
    · rintro (⟨s', hs', ht⟩ | h)
      · rcases List.mem_cons.mp hs' with rfl | hs'
        · exact Or.inl ht
        · exact Or.inr (Or.inl ⟨s', hs', ht⟩)
      · exact Or.inr (Or.inr h)

/-- **The tower of a read expression**: the sum of the nodes of `e` other than the radical `r`,
and the radicand `a`. -/
def tower (r a e : UE) : UE := sumL (e.nodes.filter fun s ↦ decide (s ≠ r)) a

/-- **The node hypotheses of `whereRad_spec`, as a test**: the radical `root(a, n)` is a node of
the read expression `e` and is not a node of the tower (no other node of `e` contains it, and
the radicand does not). -/
def radChkR (r a e : UE) : Bool :=
  decide (r ∈ e.nodes) && decide (r ∉ (tower r a e).nodes)

/-- The test for the radical `root(a, n)`. -/
def radChk (n : ℕ) (a e : UE) : Bool := radChkR (.root n a) a e

lemma tower_hne (r a e : UE) : ∀ s ∈ e.nodes, s ∈ (tower r a e).nodes ∨ s = r := fun s hs ↦ by
  by_cases h : s = r
  · exact Or.inr h
  · refine Or.inl ((mem_sumL a s _).mpr (Or.inl ⟨s, ?_, self_mem e s hs⟩))
    exact List.mem_filter.mpr ⟨hs, by simpa using h⟩

lemma tower_haw (r a e : UE) : ∀ s ∈ a.nodes, s ∈ (tower r a e).nodes := fun s hs ↦
  (mem_sumL a s _).mpr (Or.inr hs)

section

variable {K' F' : Type} [Field K'] [Field F'] [Algebra K' F'] [Differential K']
  [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']

/-- **A radical curve over a tower, every root, the node hypotheses checked** (`radChk`): `e`
the read expression, with the node `root(a, n)`; for every realization `ρ` of its tower and
every `y` with `yⁿ = a`, in a field generated by `x`, the tower and `y`, the answer of a correct
decider `D` on `e` is the decision for the value of `e` with the radical read as `y`. -/
theorem whereRad_chk {D : UE → Option Bool} (hD : UOK D) (n : ℕ) (a e : UE) (ans : Bool)
    (h : D e = some ans) (hchk : radChk n a e = true)
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (y : F') (hx : x′ = 1)
    (hR : UE.Realizes x ρ (tower (.root n a) a e))
    (hy : y ^ n = UE.val x ρ a)
    (hG : ∀ z : F', z ∈ IntermediateField.adjoin K'
      (insert y (insert x (ρ '' {t | t ∈ (tower (.root n a) a e).nodes})))) :
    ans = true ↔ HasElementaryIntegral (UE.val x (Function.update ρ (.root n a) y) e) := by
  simp only [radChk, radChkR, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hre, hnr⟩ := hchk
  refine WC.whereRad_spec hD n a (tower (.root n a) a e) e ans h (tower_hne _ a e) ?_ hre
    (tower_haw _ a e) hnr hC hconst x ρ y hx hR hy hG
  intro t ht
  rcases (mem_sumL a t _).mp ht with ⟨s, hs, hts⟩ | hta
  · exact nodes_sub e s (List.mem_filter.mp hs).1 t hts
  · exact nodes_sub e _ hre t (List.mem_append_left _ hta)

/-- **A quadratic curve over a tower, every root, the node hypotheses checked**: `whereSq_spec`
with `radChk 2 (sqRad b c₀) e`. -/
theorem whereSq_chk {D : UE → Option Bool} (hD : UOK D) (b c₀ e : UE) (ans : Bool)
    (h : D e = some ans) (hchk : radChk 2 (WC.sqRad b c₀) e = true)
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (y : F') (hx : x′ = 1)
    (hR : UE.Realizes x ρ (tower (.root 2 (WC.sqRad b c₀)) (WC.sqRad b c₀) e))
    (hy : y ^ 2 + UE.val x ρ b * y + UE.val x ρ c₀ = 0)
    (hG : ∀ z : F', z ∈ IntermediateField.adjoin K' (insert y (insert x
      (ρ '' {t | t ∈ (tower (.root 2 (WC.sqRad b c₀)) (WC.sqRad b c₀) e).nodes})))) :
    ans = true ↔ HasElementaryIntegral
      (UE.val x (Function.update ρ (.root 2 (WC.sqRad b c₀)) (y + UE.val x ρ b / 2)) e) := by
  simp only [radChk, radChkR, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hre, hnr⟩ := hchk
  refine WC.whereSq_spec hD b c₀ (tower (.root 2 (WC.sqRad b c₀)) (WC.sqRad b c₀) e) e ans h
    (tower_hne _ _ e) ?_ hre (tower_haw _ _ e) hnr hC hconst x ρ y hx hR hy hG
  intro t ht
  rcases (mem_sumL _ t _).mp ht with ⟨s, hs, hts⟩ | hta
  · exact nodes_sub e s (List.mem_filter.mp hs).1 t hts
  · exact nodes_sub e _ hre t (List.mem_append_left _ hta)

/-- **A quadratic curve with a nonconstant leading coefficient, every root, the node hypotheses
checked**: `EC215.whereSqNM_spec` with `radChk 2 (sqRadNM c c₁ c₀) e`. -/
theorem whereSqNM_chk {D : UE → Option Bool} (hD : UOK D) (c c₁ c₀ e : UE) (ans : Bool)
    (h : D e = some ans) (hchk : radChk 2 (EC215.sqRadNM c c₁ c₀) e = true)
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (y : F') (hx : x′ = 1)
    (hR : UE.Realizes x ρ (tower (.root 2 (EC215.sqRadNM c c₁ c₀)) (EC215.sqRadNM c c₁ c₀) e))
    (hc0 : UE.val x ρ c ≠ 0)
    (hy : UE.val x ρ c * y ^ 2 + UE.val x ρ c₁ * y + UE.val x ρ c₀ = 0)
    (hG : ∀ z : F', z ∈ IntermediateField.adjoin K' (insert y (insert x (ρ '' {t | t ∈
      (tower (.root 2 (EC215.sqRadNM c c₁ c₀)) (EC215.sqRadNM c c₁ c₀) e).nodes})))) :
    ans = true ↔ HasElementaryIntegral (UE.val x (Function.update ρ
      (.root 2 (EC215.sqRadNM c c₁ c₀)) (UE.val x ρ c * y + UE.val x ρ c₁ / 2)) e) := by
  simp only [radChk, radChkR, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hre, hnr⟩ := hchk
  refine EC215.whereSqNM_spec hD c c₁ c₀
    (tower (.root 2 (EC215.sqRadNM c c₁ c₀)) (EC215.sqRadNM c c₁ c₀) e) e ans h
    (tower_hne _ _ e) ?_ hre (tower_haw _ _ e) hnr hC hconst x ρ y hx hR hc0 hy hG
  intro t ht
  rcases (mem_sumL _ t _).mp ht with ⟨s, hs, hts⟩ | hta
  · exact nodes_sub e s (List.mem_filter.mp hs).1 t hts
  · exact nodes_sub e _ hre t (List.mem_append_left _ hta)

end

/-! ### The two roots of a quadratic -/

/-- Two square roots of one element differ by a sign. -/
theorem rad2_pm {E : Type*} [Field E] (y r a : E) (hy : y ^ 2 = a) (hr : r ^ 2 = a) :
    y = r ∨ y = -r := by
  have h : (y - r) * (y + r) = 0 := by linear_combination hy - hr
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h)

/-- The roots of `y² + b y + c₀ = 0`, `r` a square root of `b²/4 − c₀`. -/
theorem sq_pm {E : Type*} [Field E] [CharZero E] (y b c₀ r : E)
    (h : y ^ 2 + b * y + c₀ = 0) (hr : r ^ 2 = b ^ 2 / 4 - c₀) :
    y = r - b / 2 ∨ y = -r - b / 2 := by
  rcases rad2_pm (y + b / 2) r _ (CR179.sqCurve_root y b c₀ h) hr with h1 | h1
  · exact Or.inl (by linear_combination h1)
  · exact Or.inr (by linear_combination h1)

/-- The roots of `c y² + c₁ y + c₀ = 0`, `c ≠ 0`, `r` a square root of `c₁²/4 − c c₀`. -/
theorem sqNM_pm {E : Type*} [Field E] [CharZero E] (c c₁ c₀ y r : E) (hc : c ≠ 0)
    (h : c * y ^ 2 + c₁ * y + c₀ = 0) (hr : r ^ 2 = c₁ ^ 2 / 4 - c * c₀) :
    y = (r - c₁ / 2) / c ∨ y = (-r - c₁ / 2) / c := by
  rcases rad2_pm (c * y + c₁ / 2) r _ (EC215.sqNM_root c c₁ c₀ y h) hr with h1 | h1
  · exact Or.inl ((eq_div_iff hc).mpr (by linear_combination h1))
  · exact Or.inr ((eq_div_iff hc).mpr (by linear_combination h1))

/-- The other root of the completed square, as an expression: `−root(b²/4 − c₀, 2) − b/2`. -/
def sqYm (b c₀ : UE) : UE :=
  .add (.neg (.root 2 (WC.sqRad b c₀))) (.neg (.mul (.cst (1 / 2)) b))

/-- The two roots for a leading coefficient `c`: `(±root(c₁²/4 − c c₀, 2) − c₁/2)/c`. -/
def sqNMY (c c₁ c₀ : UE) : UE :=
  .mul (.add (.root 2 (EC215.sqRadNM c c₁ c₀)) (.neg (.mul (.cst (1 / 2)) c₁))) (.inv c)

/-- The other root for a leading coefficient `c`. -/
def sqNMYm (c c₁ c₀ : UE) : UE :=
  .mul (.add (.neg (.root 2 (EC215.sqRadNM c c₁ c₀))) (.neg (.mul (.cst (1 / 2)) c₁))) (.inv c)

section

variable {F' : Type} [Field F'] [CharZero F']

/-- **The two roots of `y² = a`**: where the node `root(a, 2)` has a value (a square root of
the value of `a`), every `y` with `y² = a` is the value of `root(a, 2)` or of `−root(a, 2)`. -/
theorem rad2_two (x : F') (ρ : UE → F') (a : UE) (y : F')
    (hρ : ρ (.root 2 a) ^ 2 = UE.val x ρ a) (hy : y ^ 2 = UE.val x ρ a) :
    y = UE.val x ρ (.root 2 a) ∨ y = UE.val x ρ (.neg (.root 2 a)) := by
  simp only [UE.val]
  exact rad2_pm y _ _ hy hρ

/-- **The two roots of `y² + b y + c₀ = 0`**: where the node `root(b²/4 − c₀, 2)` has a value,
every root `y` of the curve is the value of `root(b²/4 − c₀, 2) − b/2` (`WC.sqY`) or of
`−root(b²/4 − c₀, 2) − b/2` (`sqYm`). -/
theorem sq_two (x : F') (ρ : UE → F') (b c₀ : UE) (y : F')
    (hρ : ρ (.root 2 (WC.sqRad b c₀)) ^ 2 = UE.val x ρ (WC.sqRad b c₀))
    (hy : y ^ 2 + UE.val x ρ b * y + UE.val x ρ c₀ = 0) :
    y = UE.val x ρ (WC.sqY b c₀) ∨ y = UE.val x ρ (sqYm b c₀) := by
  have hv : UE.val x ρ (WC.sqRad b c₀) = UE.val x ρ b ^ 2 / 4 - UE.val x ρ c₀ := by
    simp only [WC.sqRad, UE.val]
    push_cast
    ring
  rw [hv] at hρ
  rcases sq_pm y _ _ _ hy hρ with h | h
  · refine Or.inl ?_
    rw [h]
    simp only [WC.sqY, UE.val]
    push_cast
    ring
  · refine Or.inr ?_
    rw [h]
    simp only [sqYm, UE.val]
    push_cast
    ring

/-- **The two roots of `c y² + c₁ y + c₀ = 0`, `c ≠ 0`**: where the node
`root(c₁²/4 − c c₀, 2)` has a value, every root `y` of the curve is the value of `sqNMY` or of
`sqNMYm`. -/
theorem sqNM_two (x : F') (ρ : UE → F') (c c₁ c₀ : UE) (y : F')
    (hρ : ρ (.root 2 (EC215.sqRadNM c c₁ c₀)) ^ 2 = UE.val x ρ (EC215.sqRadNM c c₁ c₀))
    (hc0 : UE.val x ρ c ≠ 0)
    (hy : UE.val x ρ c * y ^ 2 + UE.val x ρ c₁ * y + UE.val x ρ c₀ = 0) :
    y = UE.val x ρ (sqNMY c c₁ c₀) ∨ y = UE.val x ρ (sqNMYm c c₁ c₀) := by
  have hv : UE.val x ρ (EC215.sqRadNM c c₁ c₀) =
      UE.val x ρ c₁ ^ 2 / 4 - UE.val x ρ c * UE.val x ρ c₀ := by
    simp only [EC215.sqRadNM, UE.val]
    push_cast
    ring
  rw [hv] at hρ
  rcases sqNM_pm _ _ _ y _ hc0 hy hρ with h | h
  · refine Or.inl ?_
    rw [h]
    simp only [sqNMY, UE.val]
    push_cast
    ring
  · refine Or.inr ?_
    rw [h]
    simp only [sqNMYm, UE.val]
    push_cast
    ring

end

end WR256

end Uni
