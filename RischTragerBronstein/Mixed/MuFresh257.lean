/-
(a257) **The placeholder `μ` of the readings with a constant offset is fresh, and the reading
is proved for the functions.**

a144's reading (`PE.expMuUE` in the command-line tool) writes `exp(k β x + n η) = μⁿ vᵏ` with
`v = exp(β x)` and the node `μ = US.mu 1 = exp(i·1)` standing for the constant `exp(η)`: the
theorem of the answer line (`Uni.RM.uoks_real_expRat`) is about the function of the read
expression in which the node `μ` is overridden by the value `exp(η)`. An input that itself
contains the node `exp(i·1)` (`cos(1)`, `sin(1)`, read through Euler's formulas) was overridden
too: `sin(exp(x + 1))·(cos(1) − (e + 1/e)/2)` was answered "elementary" with a certificate.

Here:

* `ov1 μ c` — the override of the one node `μ` by the constant `c`;
* **`fv_ov1`** — the function of `e` under that override is the function, in the canonical
  model, of `e` with the node `μ` replaced by any expression `ν` of constant value `c`
  (`Uni.CR179.replU`);
* **`hei_ov1`** — an input `u0` in which `μ` does not occur (`replU μ ν u0 = u0`: fresh) and a
  reading `ue` with `Uni.HR.feq t u0 (replU μ ν ue)` (the checker of a228) have an elementary
  integral together, both good at `t` (`Uni.RM.goodChk`);
* `muChkG`, `muChk`, **`input_of_muChkG`** — the check run by the tool and its meaning: the
  input and the reading have an elementary integral together, the reading is good at `t`, and
  the function of the input under the override is its function in the canonical model (`μ`
  fresh: the override changes nothing in `u0`);
* `nuExp`, `nuSqrt`, `fv_nuExp`, `fv_nuSqrt` — the expressions `exp(h₀)` and
  `exp(i (a + b √m))` whose values the placeholder stands for.

The decisions for the input (`uoks_expRat_input`, `uoks_sqrt_input`, with Hermite–Lindemann)
are in `Mixed/MuFreshReal257.lean`. No axiom here beyond `propext`, `Classical.choice`,
`Quot.sound`.
-/
import RischTragerBronstein.Mixed.PowRead228

open Filter Topology Differential

namespace Uni.MF257

open Uni.RM Uni.GE Uni.HR Uni.CR179

/-- The override of the one node `μ` by the constant `c`. -/
noncomputable def ov1 (μ : UE) (c : ℂ) : UE → Option ℂ := fun s ↦ if s = μ then some c else none

lemma ov1_self (μ : UE) (c : ℂ) : ov1 μ c μ = some c := by simp [ov1]

lemma ov1_ne {μ s : UE} (c : ℂ) (h : s ≠ μ) : ov1 μ c s = none := by simp [ov1, h]

/-- **The override of a node is a substitution**: with `ν` of value `c` at `z`, the function of
`e` under the override of `μ = exp(m)` by `c` is the function of `e` with `μ` replaced by `ν`. -/
theorem fv_ov1 (m ν : UE) (c z : ℂ) (hν : fv ov0 ν z = c) :
    ∀ e : UE, fv (ov1 (.exp m) c) e z = fv ov0 (replU (.exp m) ν e) z
  | .x => by
    unfold replU; split
    · next he => cases he
    · rfl
  | .cst q => by
    unfold replU; split
    · next he => cases he
    · rfl
  | .add a b => by
    unfold replU; split
    · next he => cases he
    · show fv (ov1 (.exp m) c) a z + fv (ov1 (.exp m) c) b z =
        fv ov0 (replU (.exp m) ν a) z + fv ov0 (replU (.exp m) ν b) z
      rw [fv_ov1 m ν c z hν a, fv_ov1 m ν c z hν b]
  | .mul a b => by
    unfold replU; split
    · next he => cases he
    · show fv (ov1 (.exp m) c) a z * fv (ov1 (.exp m) c) b z =
        fv ov0 (replU (.exp m) ν a) z * fv ov0 (replU (.exp m) ν b) z
      rw [fv_ov1 m ν c z hν a, fv_ov1 m ν c z hν b]
  | .neg a => by
    unfold replU; split
    · next he => cases he
    · show -fv (ov1 (.exp m) c) a z = -fv ov0 (replU (.exp m) ν a) z
      rw [fv_ov1 m ν c z hν a]
  | .inv a => by
    unfold replU; split
    · next he => cases he
    · show (fv (ov1 (.exp m) c) a z)⁻¹ = (fv ov0 (replU (.exp m) ν a) z)⁻¹
      rw [fv_ov1 m ν c z hν a]
  | .root k a => by
    unfold replU; split
    · next he => cases he
    · show fv (ov1 (.exp m) c) a z ^ ((k : ℂ)⁻¹) = fv ov0 (replU (.exp m) ν a) z ^ ((k : ℂ)⁻¹)
      rw [fv_ov1 m ν c z hν a]
  | .exp a => by
    unfold replU; split
    · next he =>
      rw [hν]
      show (ov1 (.exp m) c (.exp a)).getD (Complex.exp (fv (ov1 (.exp m) c) a z)) = c
      rw [he, ov1_self]
      rfl
    · next he =>
      show (ov1 (.exp m) c (.exp a)).getD (Complex.exp (fv (ov1 (.exp m) c) a z)) =
        Complex.exp (fv ov0 (replU (.exp m) ν a) z)
      rw [ov1_ne c he, fv_ov1 m ν c z hν a]
      rfl
  | .log a => by
    unfold replU; split
    · next he => cases he
    · show Complex.log (fv (ov1 (.exp m) c) a z) = Complex.log (fv ov0 (replU (.exp m) ν a) z)
      rw [fv_ov1 m ν c z hν a]
  | .atan a => by
    unfold replU; split
    · next he => cases he
    · show Complex.arctan (fv (ov1 (.exp m) c) a z) =
        Complex.arctan (fv ov0 (replU (.exp m) ν a) z)
      rw [fv_ov1 m ν c z hν a]

/-- **A fresh node**: the override changes nothing in an expression without the node. -/
theorem fv_fresh {m ν u0 : UE} {c : ℂ} (hν : ∀ z, fv ov0 ν z = c)
    (hfr : replU (.exp m) ν u0 = u0) : fv (ov1 (.exp m) c) u0 = fv ov0 u0 := by
  funext z
  rw [fv_ov1 m ν c z (hν z) u0, hfr]

lemma ov1_hov (m : UE) {c : ℂ} (hc : c ≠ 0) :
    ∀ s c', ov1 (.exp m) c s = some c' → s ∈ [UE.exp m] ∧ c' ≠ 0 := by
  intro s c' h
  unfold ov1 at h
  split_ifs at h with hs
  obtain rfl := Option.some.inj h
  exact ⟨by simp [hs], hc⟩

/-- **The input and its reading with a placeholder node**: `μ = exp(m)` overridden by the
constant `c ≠ 0`, `ν` an expression of value `c`; the node `μ` does not occur in the input `u0`,
and `u0` is, by the checker `feq` at `t`, the reading `ue` with `μ` replaced by `ν`. Then `u0`
and `ue` have an elementary integral together. -/
theorem hei_ov1 {m ν u0 ue : UE} {c : ℂ} (hc : c ≠ 0) (hν : ∀ z, fv ov0 ν z = c) {t : ℚ}
    (hg : goodChk [.exp m] t ue = true) (hg0 : goodChk [.exp m] t u0 = true)
    (hfr : replU (.exp m) ν u0 = u0) (hfeq : feq t u0 (replU (.exp m) ν ue) = true) :
    HasElementaryIntegral (gR (t : ℂ) (ov1 (.exp m) c) u0) ↔
      HasElementaryIntegral (gR (t : ℂ) (ov1 (.exp m) c) ue) := by
  refine hei_germ_eq' (goodChk_spec (ov1_hov m hc) hg0) (goodChk_spec (ov1_hov m hc) hg) ?_
  filter_upwards [feq_spec _ _ hfeq] with z hz
  rw [fv_ov1 m ν c z (hν z) u0, hfr, hz, fv_ov1 m ν c z (hν z) ue]

/-- **The check of a reading with the placeholder `μ = US.mu η` for the constant expression
`ν`**: the reading `ue` and the input `u0` good at `t`, `μ` fresh in `u0`, and `u0` equal by
`feq` to `ue` with `μ` replaced by `ν`. -/
def muChkG (η : ℚ) (ν : UE) (t : ℚ) (u0 ue : UE) : Bool :=
  goodChk [US.mu η] t ue && goodChk [US.mu η] t u0 &&
    decide (replU (US.mu η) ν u0 = u0) && feq t u0 (replU (US.mu η) ν ue)

/-- **A checked reading**: the input and the reading have an elementary integral together, the
reading is good at `t`, and the function of the input under the override is its function in
the canonical model. -/
theorem input_of_muChkG {η : ℚ} {ν u0 ue : UE} {c : ℂ} {t : ℚ} (hc : c ≠ 0)
    (hν : ∀ z, fv ov0 ν z = c) (hchk : muChkG η ν t u0 ue = true) :
    (HasElementaryIntegral (gR (t : ℂ) (ov1 (US.mu η) c) u0) ↔
        HasElementaryIntegral (gR (t : ℂ) (ov1 (US.mu η) c) ue)) ∧
      Good (t : ℂ) (ov1 (US.mu η) c) ue ∧ fv (ov1 (US.mu η) c) u0 = fv ov0 u0 := by
  simp only [muChkG, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hg, hg0⟩, hfr⟩, hfeq⟩ := hchk
  exact ⟨hei_ov1 (m := .mul UT.kap (.cst η)) hc hν hg hg0 hfr hfeq,
    goodChk_spec (ov1_hov (.mul UT.kap (.cst η)) hc) hg,
    fv_fresh (m := .mul UT.kap (.cst η)) hν hfr⟩

/-- The expression `exp(h₀)` whose value the placeholder stands for. -/
def nuExp (h₀ : ℚ) : UE := .exp (.cst h₀)

lemma fv_nuExp (h₀ : ℚ) (z : ℂ) : fv ov0 (nuExp h₀) z = Complex.exp (h₀ : ℂ) := rfl

/-- The check for `μ` standing for `exp(h₀)`. -/
def muChk (η h₀ t : ℚ) (u0 ue : UE) : Bool := muChkG η (nuExp h₀) t u0 ue

/-! ### Offsets `a + b √m` under `i` -/

lemma fv_kap' (z : ℂ) : fv ov0 UT.kap z = Complex.I := by
  simp only [UT.kap, fv]
  push_cast
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
    show (Real.pi : ℂ) * Complex.I * (2 : ℂ)⁻¹ = ((Real.pi : ℂ) / 2) * Complex.I by ring,
    Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

lemma sqrt_cpow {m : ℚ} (hm : 0 ≤ m) :
    ((m : ℚ) : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹) = (Real.sqrt m : ℂ) := by
  have h0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow h0]
  push_cast
  congr 1
  norm_num

/-- The expression `exp(i (a + b √m))` whose value the placeholder stands for. -/
def nuSqrt (a b m : ℚ) : UE :=
  .exp (.mul UT.kap (.add (.cst a) (.mul (.cst b) (.root 2 (.cst m)))))

lemma fv_nuSqrt (a b : ℚ) {m : ℚ} (hm : 0 ≤ m) (z : ℂ) :
    fv ov0 (nuSqrt a b m) z =
      Complex.exp (Complex.I * ((a : ℂ) + (b : ℂ) * (Real.sqrt m : ℂ))) := by
  show Complex.exp (fv ov0 UT.kap z * ((a : ℂ) + (b : ℂ) * ((m : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹)))) = _
  rw [fv_kap', sqrt_cpow hm]

end Uni.MF257
