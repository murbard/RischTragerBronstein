import RischTragerBronstein.Mixed.FrontSem
import RischTragerBronstein.Mixed.GermEq183

/-!
# The rewriting of dependent exponentials, for the functions (a277)

`integrateS_none` / `integrateS_some` (`Mixed/FrontSem.lean`) transfer the answer of the total
integrator on `e.normalizeS` to `e` for an abstract structure `ExpLog L` with an additive `exp`
(`hadd`). No such structure exists on a field of meromorphic germs with `x′ = 1` (a total
exponential map has no value at a germ with a pole), so these theorems say nothing about the
functions. Here the transfer is proved for the functions themselves:

* `cXL`: `ℂ` with the zero derivation, `Complex.exp`, `Complex.log` **is** an `ExpLog` with an
  additive `exp`; the value `evF cXL [0, -1] z e` is the value at the point `z` of the function
  of `e` (`evF_fv`);
* **`fv_normalizeS`**: the function of `e.normalizeS` is the function of `e` at every point
  (`evF_normalizeS` read in `cXL`: the rewriting uses only `exp(a + b) = exp a · exp b`);
* `line_real`: the total integrator `integrateTF` on a tree `t` passing the node check
  `UE.lineOK` decides the function of `t` near every point good for it (the node functions
  satisfy the equations of the nodes, `Uni.GE.real4_R`, and generate the field, `gen4_R`;
  `integrateTF_none_nat`, `integrateTF_some_nat`);
* **`lineS_real`**: the answer of `integrateTF` on `e.normalizeS` is the truth about the
  elementary integrability of the function of `e` near every point good for `e` and for
  `e.normalizeS` (`Uni.GE.hei_germ_eq'`: the same germ, the same decision);
* `lineSPt`, `lineSPt_spec`: the search for such a point (`Uni.RM.goodChk`).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound` (in particular not
`RTB.Schanuel.schanuel`: the transcendence clause of `UE.Realizes` is not used).
-/

open Filter Topology Set Polynomial Differential IntermediateField
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.style.longLine false

noncomputable section

namespace Uni.FSR

open Uni.RM Uni.GE UE Curves Curves.LT Curves.MT Curves.MT.Front

/-! ### The rewriting preserves the function -/

/-- `ℂ` with the zero derivation, the complex exponential and the principal logarithm. -/
def cXL : @ExpLog ℂ _ cDiff :=
  letI := cDiff
  { exp := Complex.exp
    log := Complex.log
    exp_ne := Complex.exp_ne_zero
    exp_deriv := fun a ↦ by
      show (0 : Derivation ℤ ℂ ℂ) _ = (0 : Derivation ℤ ℂ ℂ) a * _
      simp
    log_deriv := fun a ↦ by
      show (0 : Derivation ℤ ℂ ℂ) _ = (0 : Derivation ℤ ℂ ℂ) a / _
      simp }

/-- **The value in `cXL` at `z` is the value of the function at the point `z`.** -/
theorem evF_fv (z : ℂ) :
    ∀ e : EE, @evF ℂ _ cDiff _ cXL [0, -1] z e = fv ov0 (ofEE e) z
  | EE.x => rfl
  | EE.y => by simp [evF, ofEE, fv, CPoly.toPoly]
  | EE.cst c => rfl
  | EE.add a b => by
    show @evF ℂ _ cDiff _ cXL [0, -1] z a + @evF ℂ _ cDiff _ cXL [0, -1] z b =
      fv ov0 (ofEE a) z + fv ov0 (ofEE b) z
    rw [evF_fv z a, evF_fv z b]
  | EE.mul a b => by
    show @evF ℂ _ cDiff _ cXL [0, -1] z a * @evF ℂ _ cDiff _ cXL [0, -1] z b =
      fv ov0 (ofEE a) z * fv ov0 (ofEE b) z
    rw [evF_fv z a, evF_fv z b]
  | EE.neg a => by
    show -@evF ℂ _ cDiff _ cXL [0, -1] z a = -fv ov0 (ofEE a) z
    rw [evF_fv z a]
  | EE.inv a => by
    show (@evF ℂ _ cDiff _ cXL [0, -1] z a)⁻¹ = (fv ov0 (ofEE a) z)⁻¹
    rw [evF_fv z a]
  | EE.exp a => by
    show Complex.exp (@evF ℂ _ cDiff _ cXL [0, -1] z a) = Complex.exp (fv ov0 (ofEE a) z)
    rw [evF_fv z a]
  | EE.log a => by
    show Complex.log (@evF ℂ _ cDiff _ cXL [0, -1] z a) = Complex.log (fv ov0 (ofEE a) z)
    rw [evF_fv z a]

/-- **The rewriting of dependent exponentials preserves the function**, at every point:
`exp(a + b) = exp a · exp b` for the complex exponential. -/
theorem fv_normalizeS (e : EE) (z : ℂ) :
    fv ov0 (ofEE e.normalizeS) z = fv ov0 (ofEE e) z := by
  rw [← evF_fv, ← evF_fv]
  exact @evF_normalizeS ℂ _ cDiff _ cXL [0, -1] z Complex.exp_add e

/-! ### The total integrator decides the functions -/

section Abs

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero E]

/-- The natural data of the tree `t`, from the four equations of the nodes of `ofEE t`
(`Uni.line_nat` without the transcendence clause of `Realizes`). -/
theorem line_nat4 (t : EE) (hok : lineOK (ofEE t) t = true)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hR : Real4 x ρ (ofEE t))
    (hG : Gen Kc x ρ (ofEE t)) :
    ∃ ts : ℕ → E, evN [0, -1] x ts t.nodesOf t = val x ρ (ofEE t) ∧
      (∀ i a, t.nodesOf[i]? = some (EE.exp a) →
        (ts i)′ = (evN [0, -1] x ts t.nodesOf a)′ * ts i ∧ ts i ≠ 0) ∧
      (∀ i a, t.nodesOf[i]? = some (EE.log a) →
        (ts i)′ = (evN [0, -1] x ts t.nodesOf a)′ / evN [0, -1] x ts t.nodesOf a) ∧
      ∀ z : E, z ∈ IntermediateField.adjoin (constants E)
        (insert x (ts '' Set.Iio t.nodesOf.length)) := by
  simp only [lineOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hno, hsub1⟩, hsub2⟩ := hok
  obtain ⟨ts, htsdef⟩ :
      ∃ ts : ℕ → E, ts = fun i ↦ (t.nodesOf[i]?.map fun nd ↦ ρ (ofEE nd)).getD 0 := ⟨_, rfl⟩
  have hts : ∀ i nd, t.nodesOf[i]? = some nd → ts i = ρ (ofEE nd) := fun i nd hi ↦ by
    rw [htsdef]
    simp only [hi, Option.map_some, Option.getD_some]
  simp only [nodesOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hno
  obtain ⟨hbe, hall⟩ := hno
  refine ⟨ts, ?_, ?_, ?_, ?_⟩
  · rw [evN_eq_val x ρ t.nodesOf ts hts _ t hbe]
  · intro i a hi
    have hlt : i < t.nodesOf.length := (List.getElem?_eq_some_iff.mp hi).1
    have hna : nodeArg t.nodesOf i = some (true, a) := by simp only [nodeArg, hi]
    have h1 := hall i hlt
    rw [hna] at h1
    simp only [Bool.and_eq_true] at h1
    rw [evN_eq_val x ρ t.nodesOf ts hts i a h1.2, hts i _ hi]
    exact hR.2.1 (ofEE a) (hsub1 (EE.exp a) (List.mem_of_getElem? hi))
  · intro i a hi
    have hlt : i < t.nodesOf.length := (List.getElem?_eq_some_iff.mp hi).1
    have hna : nodeArg t.nodesOf i = some (false, a) := by simp only [nodeArg, hi]
    have h1 := hall i hlt
    rw [hna] at h1
    simp only [Bool.and_eq_true] at h1
    rw [evN_eq_val x ρ t.nodesOf ts hts i a h1.2, hts i _ hi]
    exact (hR.2.2.1 (ofEE a) (hsub1 (EE.log a) (List.mem_of_getElem? hi))).1
  · intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ (ofEE t).nodes})) := hG z
    have hz' : z ∈ Subfield.closure (Set.range (algebraMap (constants E) E) ∪
        insert x (ts '' Set.Iio t.nodesOf.length)) := by
      refine Subfield.closure_le.mpr ?_ hz
      rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
      · refine Subfield.subset_closure (Or.inl ⟨⟨algebraMap Kc E k, ?_⟩, rfl⟩)
        rw [mem_constants, DifferentialAlgebra.deriv_algebraMap, hC, map_zero]
      · exact Subfield.subset_closure (Or.inr (Or.inl rfl))
      · obtain ⟨nd, hnd, rfl⟩ := List.mem_map.mp (hsub2 s hs)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnd
        refine Subfield.subset_closure (Or.inr (Or.inr ⟨i, hi, ?_⟩))
        exact hts i _ (List.getElem?_eq_getElem hi)
    exact hz'

end Abs

variable {z₀ : ℂ}

/-- **The total integrator decides the function of its tree**: for a tree `t` passing the node
check, at every point `z₀` good for `ofEE t`, `integrateTF` answers `some` exactly when the
function of `t` (its germ at `z₀`) has an elementary integral over the differential field
generated over `ℂ` by the germs of `z` and of the node functions. No transcendence axiom. -/
theorem line_real (t : EE) (hF : frontOK [0, -1] t = true)
    (hok : lineOK (ofEE t) t = true) (hg : Good z₀ ov0 (ofEE t)) :
    (integrateTF [0, -1] t hF).isSome = true ↔
      HasElementaryIntegral (gR z₀ ov0 (ofEE t)) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov0 (ofEE t))
  obtain ⟨ts, hval, hexp, hlog, hgen⟩ :=
    line_nat4 (Kc := ℂ) t hok (fun _ ↦ rfl) (xR z₀ ov0 (ofEE t)) (ρR z₀ ov0 (ofEE t))
      (real4_R _ hg) (gen4_R _ hg)
  have hno : nodesOK [0, -1] t = true := by
    simp only [lineOK, Bool.and_eq_true] at hok
    exact hok.1.1
  have hx := xR_deriv (z₀ := z₀) (ov := ov0) (ofEE t)
  have hgR : gR z₀ ov0 (ofEE t) = evN [0, -1] (xR z₀ ov0 (ofEE t)) ts t.nodesOf t := hval.symm
  rw [hgR]
  cases hw : integrateTF [0, -1] t hF with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact integrateTF_none_nat [0, -1] t _ ts hx hF hno hexp hlog hgen hw
  | some w =>
    simp only [Option.isSome_some, true_iff]
    exact (integrateTF_some_nat [0, -1] t _ ts hx hF hno hexp hlog hgen w hw).1

/-- **Dependent exponentials, for the functions**: the answer of the total integrator on the
rewritten tree `e.normalizeS` is the truth about the elementary integrability of the function
of `e` itself near `z₀`, at every point good for `e` and for `e.normalizeS` (the two trees have
the same function, `fv_normalizeS`; the same germ, the same decision, `Uni.GE.hei_germ_eq'`).
No hypothesis on an abstract exponential, no transcendence axiom. -/
theorem lineS_real (e : EE) (hF : frontOK [0, -1] e.normalizeS = true)
    (hok : lineOK (ofEE e.normalizeS) e.normalizeS = true) (hg : Good z₀ ov0 (ofEE e))
    (hg' : Good z₀ ov0 (ofEE e.normalizeS)) :
    (integrateTF [0, -1] e.normalizeS hF).isSome = true ↔
      HasElementaryIntegral (gR z₀ ov0 (ofEE e)) :=
  (line_real e.normalizeS hF hok hg').trans
    (hei_germ_eq' hg' hg (Eventually.of_forall fun z ↦ fv_normalizeS e z))

/-! ### The point -/

/-- The depth of nested exponentials (the gate of the point checks; the tool's cost, no part of
a theorem). -/
def expDepth : UE → ℕ
  | .x | .cst _ => 0
  | .add a b | .mul a b => max (expDepth a) (expDepth b)
  | .neg a | .inv a | .root _ a | .log a | .atan a => expDepth a
  | .exp a => expDepth a + 1

/-- The candidate points. -/
def linePts : List ℚ :=
  [1 / 2, 1 / 3, 2, 3 / 2, 1 / 5, 3, -1 / 2, 1 / 10, 5, -2, -1 / 3, 10, -3, 9 / 10, -5, 1 / 100,
    4, 5 / 2, 7 / 2, -1, 1]

/-- **The search for a point** good for the input `e` and for the rewritten tree, the rewritten
tree passing the node check. -/
def lineSPt (e : EE) : Option ℚ :=
  if lineOK (ofEE e.normalizeS) e.normalizeS && decide (expDepth (ofEE e) ≤ 1) &&
      decide (expDepth (ofEE e.normalizeS) ≤ 1) then
    linePts.find? fun t ↦ goodChk [] t (ofEE e) && goodChk [] t (ofEE e.normalizeS)
  else none

/-- **At the point found, the total integrator on the rewritten tree decides the input
function.** -/
theorem lineSPt_spec {e : EE} {t : ℚ} (h : lineSPt e = some t)
    (hF : frontOK [0, -1] e.normalizeS = true) :
    (integrateTF [0, -1] e.normalizeS hF).isSome = true ↔
      HasElementaryIntegral (gR (t : ℂ) ov0 (ofEE e)) := by
  unfold lineSPt at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true] at hc
  have h' := List.find?_some h
  simp only [Bool.and_eq_true] at h'
  exact lineS_real e hF hc.1.1
    (goodChk_spec (ov := ov0) (fun _ _ h ↦ by cases h) h'.1)
    (goodChk_spec (ov := ov0) (fun _ _ h ↦ by cases h) h'.2)

end Uni.FSR
