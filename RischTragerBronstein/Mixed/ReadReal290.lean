import RischTragerBronstein.Mixed.PowReadT242
import RischTragerBronstein.Mixed.RealModel
import RischTragerBronstein.Mixed.ExpNegField

/-!
# (a290, round 15) A decision on the reading through Euler's formulas is the decision for the
function typed

Several routes of the tool read the sines and cosines of the input as exponentials
(`sin a = (t − 1/t)/(2i)`, `cos a = (t + 1/t)/2`, `t = exp(i a)`, at every depth; `exp(k b)` as a
power of `exp(b)`; `exp(−b)` as `1/exp(b)`), by unverified code, and run on the result a decider
proved correct in every realization (`Uni.UOK`). The tags said "on the read expression" and the
link to the input was the tool's.

Here the link is a theorem, for the complex functions near a rational point:

* `Uni.R290.rd t a b` — a checker: `a` and `b` have the same constructor with checked arguments
  (sums and products also with the two arguments exchanged), or `exp(u)` against `1/exp(v)` with
  `u` checked against `−v`, or `Uni.HR.feq t a b` (a228: `exp(u)` against a product of powers by
  a polynomial identity of the formal logarithms, roots against products of roots);
  **`rd_spec`**: then `fv a = fv b` on a neighbourhood of `t`.
* `noCLog e` — no node of `e` is the logarithm of a rational constant other than `1`;
  **`realizes_R_noCLog`**: then `UE.Realizes` holds in the field of the germs of the functions of
  `e` by `Uni.GE.real4_R` alone: its last clause (the transcendence of `log c`, for which
  `Uni.RM.realizes_R` uses Schanuel's theorem) is empty. **`uok_real_noCLog`**: a decider proved
  `UOK` decides the function of such an `e`, with the three standard axioms only.
* **`read_real`**: for a typed expression `a : Uni.RM.UET` (the mirror of the parser's tree, with
  `sin` and `cos`; its function `UET.fv a` is built from `Complex.exp`, `Complex.log`,
  `Complex.sin`, `Complex.cos`, `Complex.arctan` and the principal powers), a reading `b`, a
  decider `D` proved `UOK` with `D b = some ans`, `rd t a.toUE b`, both good at `t`, `noCLog b`:
  `ans = true` iff the germ at `t` of the function typed has an elementary integral over the
  differential field generated over `ℂ` by the germs of `x` and of the nodes of `a.toUE` (the
  input read through Euler's formulas, the same function at every point: `UET.fv_toUE`).
  **`gR_typed`**: that germ is the germ of `UET.fv a`.

The statement is local (near the rational point, principal branches) and says nothing where the
point checks fail. `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Filter Topology Set Polynomial Differential
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false

noncomputable section

namespace Uni.R290

open Uni Uni.RM Uni.GE Uni.HR

/-! ### No logarithm of a constant: `Realizes` without a transcendence statement -/

/-- No node of `e` is the logarithm of a rational constant other than `1`. -/
def noCLog (e : UE) : Bool :=
  e.nodes.all fun s ↦
    match s with
    | .log (.cst c) => decide (c = 1)
    | _ => true

/-- **`Realizes` in the field of the functions, without Schanuel's theorem**, for an expression
without the logarithm of a constant: the four equations are `Uni.GE.real4_R`, the clause on the
transcendence of `log c` is empty. -/
theorem realizes_R_noCLog {z₀ : ℂ} {ov : UE → Option ℂ} (e : UE) (hg : Good z₀ ov e)
    (hn : noCLog e = true) : UE.Realizes (xR z₀ ov e) (ρR z₀ ov e) e := by
  obtain ⟨h1, h2, h3, h4, -⟩ := real4_R e hg
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro c hc hc1
  have h := List.all_eq_true.mp hn _ hc
  simp only [decide_eq_true_eq] at h
  exact absurd h hc1

/-- **A decider proved `UOK` decides the function of an expression without the logarithm of a
constant** (`Uni.RM.uok_real` without the axiom). -/
theorem uok_real_noCLog {D : UE → Option Bool} (hD : UOK D) {e : UE} {ans : Bool}
    (h : D e = some ans) (z₀ : ℂ) (ov : UE → Option ℂ) (hg : Good z₀ ov e)
    (hn : noCLog e = true) : ans = true ↔ HasElementaryIntegral (gR z₀ ov e) := by
  let _ := cDiff
  have := DF_diffAlg (Uni.RM.T z₀ ov e)
  exact hD e ans h ℂ (Uni.RM.RF z₀ ov e) (fun _ ↦ rfl) (DF_const _) (xR z₀ ov e) (ρR z₀ ov e)
    (xR_deriv e) (realizes_R_noCLog e hg hn) (gen4_R e hg)

/-! ### The checker of a reading -/

/-- **The checker**: `feq`, or the same constructor with checked arguments (sums and products up
to the order of the two arguments), or `exp(u)` against `1/exp(v)` with `u` checked against
`−v`. -/
def rd (t : ℚ) : UE → UE → Bool
  | .add a₁ a₂, b => feq t (.add a₁ a₂) b ||
    (match b with
      | .add b₁ b₂ => (rd t a₁ b₁ && rd t a₂ b₂) || (rd t a₁ b₂ && rd t a₂ b₁)
      | _ => false)
  | .mul a₁ a₂, b => feq t (.mul a₁ a₂) b ||
    (match b with
      | .mul b₁ b₂ => (rd t a₁ b₁ && rd t a₂ b₂) || (rd t a₁ b₂ && rd t a₂ b₁)
      | _ => false)
  | .neg a₁, b => feq t (.neg a₁) b ||
    (match b with
      | .neg b₁ => rd t a₁ b₁
      | _ => false)
  | .inv a₁, b => feq t (.inv a₁) b ||
    (match b with
      | .inv b₁ => rd t a₁ b₁
      | _ => false)
  | .root n a₁, b => feq t (.root n a₁) b ||
    (match b with
      | .root m b₁ => decide (n = m) && rd t a₁ b₁
      | _ => false)
  | .exp a₁, b => feq t (.exp a₁) b ||
    (match b with
      | .exp b₁ => rd t a₁ b₁
      | .inv (.exp b₁) => rd t a₁ (.neg b₁)
      | _ => false)
  | .log a₁, b => feq t (.log a₁) b ||
    (match b with
      | .log b₁ => rd t a₁ b₁
      | _ => false)
  | .atan a₁, b => feq t (.atan a₁) b ||
    (match b with
      | .atan b₁ => rd t a₁ b₁
      | _ => false)
  | .x, b => feq t .x b
  | .cst c, b => feq t (.cst c) b

/-- **`rd` proves the equality of the complex functions near `t`.** -/
theorem rd_spec {t : ℚ} : ∀ a b : UE, rd t a b = true → fv ov0 a =ᶠ[𝓝 (t : ℂ)] fv ov0 b
  | .x, b, h => feq_spec _ _ (by simpa only [rd] using h)
  | .cst c, b, h => feq_spec _ _ (by simpa only [rd] using h)
  | .add a₁ a₂, b, h => by
    simp only [rd, Bool.or_eq_true] at h
    rcases h with h | h
    · exact feq_spec _ _ h
    · cases b with
      | add b₁ b₂ =>
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with h | h
        · filter_upwards [rd_spec a₁ b₁ h.1, rd_spec a₂ b₂ h.2] with z h1 h2
          change fv ov0 a₁ z + fv ov0 a₂ z = fv ov0 b₁ z + fv ov0 b₂ z
          rw [h1, h2]
        · filter_upwards [rd_spec a₁ b₂ h.1, rd_spec a₂ b₁ h.2] with z h1 h2
          change fv ov0 a₁ z + fv ov0 a₂ z = fv ov0 b₁ z + fv ov0 b₂ z
          rw [h1, h2, add_comm]
      | _ => simp at h
  | .mul a₁ a₂, b, h => by
    simp only [rd, Bool.or_eq_true] at h
    rcases h with h | h
    · exact feq_spec _ _ h
    · cases b with
      | mul b₁ b₂ =>
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with h | h
        · filter_upwards [rd_spec a₁ b₁ h.1, rd_spec a₂ b₂ h.2] with z h1 h2
          change fv ov0 a₁ z * fv ov0 a₂ z = fv ov0 b₁ z * fv ov0 b₂ z
          rw [h1, h2]
        · filter_upwards [rd_spec a₁ b₂ h.1, rd_spec a₂ b₁ h.2] with z h1 h2
          change fv ov0 a₁ z * fv ov0 a₂ z = fv ov0 b₁ z * fv ov0 b₂ z
          rw [h1, h2, mul_comm]
      | _ => simp at h
  | .neg a₁, b, h => by
    simp only [rd, Bool.or_eq_true] at h
    rcases h with h | h
    · exact feq_spec _ _ h
    · cases b with
      | neg b₁ =>
        filter_upwards [rd_spec a₁ b₁ h] with z h1
        change -fv ov0 a₁ z = -fv ov0 b₁ z
        rw [h1]
      | _ => simp at h
  | .inv a₁, b, h => by
    simp only [rd, Bool.or_eq_true] at h
    rcases h with h | h
    · exact feq_spec _ _ h
    · cases b with
      | inv b₁ =>
        filter_upwards [rd_spec a₁ b₁ h] with z h1
        change (fv ov0 a₁ z)⁻¹ = (fv ov0 b₁ z)⁻¹
        rw [h1]
      | _ => simp at h
  | .root n a₁, b, h => by
    simp only [rd, Bool.or_eq_true] at h
    rcases h with h | h
    · exact feq_spec _ _ h
    · cases b with
      | root m b₁ =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        filter_upwards [rd_spec a₁ b₁ h] with z h1
        change fv ov0 a₁ z ^ ((n : ℂ)⁻¹) = fv ov0 b₁ z ^ ((n : ℂ)⁻¹)
        rw [h1]
      | _ => simp at h
  | .exp a₁, b, h => by
    simp only [rd, Bool.or_eq_true] at h
    rcases h with h | h
    · exact feq_spec _ _ h
    · cases b with
      | exp b₁ =>
        filter_upwards [rd_spec a₁ b₁ h] with z h1
        change Complex.exp (fv ov0 a₁ z) = Complex.exp (fv ov0 b₁ z)
        rw [h1]
      | inv b' =>
        cases b' with
        | exp b₁ =>
          filter_upwards [rd_spec a₁ (.neg b₁) h] with z h1
          change Complex.exp (fv ov0 a₁ z) = (Complex.exp (fv ov0 b₁ z))⁻¹
          rw [h1]
          change Complex.exp (-fv ov0 b₁ z) = (Complex.exp (fv ov0 b₁ z))⁻¹
          exact Complex.exp_neg _
        | _ => simp at h
      | _ => simp at h
  | .log a₁, b, h => by
    simp only [rd, Bool.or_eq_true] at h
    rcases h with h | h
    · exact feq_spec _ _ h
    · cases b with
      | log b₁ =>
        filter_upwards [rd_spec a₁ b₁ h] with z h1
        change Complex.log (fv ov0 a₁ z) = Complex.log (fv ov0 b₁ z)
        rw [h1]
      | _ => simp at h
  | .atan a₁, b, h => by
    simp only [rd, Bool.or_eq_true] at h
    rcases h with h | h
    · exact feq_spec _ _ h
    · cases b with
      | atan b₁ =>
        filter_upwards [rd_spec a₁ b₁ h] with z h1
        change Complex.arctan (fv ov0 a₁ z) = Complex.arctan (fv ov0 b₁ z)
        rw [h1]
      | _ => simp at h

/-! ### The decision for the function typed -/

/-- **The germ of the input read through Euler's formulas is the germ of the function typed.** -/
theorem gR_typed (a : UET) {z₀ : ℂ} (hg : Good z₀ ov0 a.toUE) :
    ∃ hm : MeromorphicAt a.fv z₀, (gR z₀ ov0 a.toUE : Mer z₀) = mk a.fv hm := by
  have hf : fv ov0 a.toUE = a.fv := funext (UET.fv_toUE a)
  refine ⟨hf ▸ mer a.toUE hg, ?_⟩
  rw [gR_coe a.toUE hg, mk_eq_mk]
  exact Eventually.of_forall (UET.fv_toUE a)

/-- **A decision on a checked reading is the decision for the function typed**: `a` the typed
expression (with `sin`, `cos`), `b` its reading, `D` a decider proved `UOK`. No transcendence
hypothesis and no axiom beyond the three standard ones: `b` has no logarithm of a constant. -/
theorem read_real {D : UE → Option Bool} (hD : UOK D) {a : UET} {b : UE} {ans : Bool} {t : ℚ}
    (h : D b = some ans) (hr : rd t a.toUE b = true) (hga : Good (t : ℂ) ov0 a.toUE)
    (hgb : Good (t : ℂ) ov0 b) (hn : noCLog b = true) :
    (ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 a.toUE)) ∧
      a.fv =ᶠ[𝓝 (t : ℂ)] fv ov0 b := by
  refine ⟨(uok_real_noCLog hD h _ _ hgb hn).trans
    (hei_germ_eq' hga hgb (rd_spec _ _ hr)).symm, ?_⟩
  filter_upwards [rd_spec _ _ hr] with z hz
  rw [← UET.fv_toUE a z, hz]

end Uni.R290
