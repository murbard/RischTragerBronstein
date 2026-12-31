/-
(a257) **Two placeholder constants**: the transfer of `Mixed/MuFresh257.lean` for the readings
with two placeholder nodes `μ₁ = US.mu η₁`, `μ₂ = US.mu η₂` (`a144Mu2Text` of the command-line
tool: `exp(i(k b + n₁ h₁ + n₂ h₂)) = μ₁^n₁ μ₂^n₂ exp(i b)^k`).

* `ov2` — the override of two nodes by two constants; `repl2` — both nodes replaced at once;
* **`fv_ov2`** — the function of `e` under the override is the canonical function of `e` with
  the nodes replaced by expressions `ν₁`, `ν₂` of those values;
* `muChk2`, **`input_of_muChk2`** — the input `u0` (both nodes fresh in it: `repl2 … u0 = u0`)
  and the reading `ue` with `Uni.HR.feq t u0 (repl2 … ue)`, both good at `t`, have an elementary
  integral together, and the function of `u0` under the override is its canonical function;
* `nuI`, `fv_nuI` — the expression `exp(i c √a)` (`exp(i c)` for `a = 1`).

Library only: the tool does not call `muChk2` yet (its route has the freshness test
`a257Fresh`). The decision for the input (`uoks2_sqrt_input`) is in
`Mixed/MuFreshReal257.lean`. No axiom here beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import RischTragerBronstein.Mixed.MuFresh257

open Filter Topology Differential

namespace Uni.MF257

open Uni.RM Uni.GE Uni.HR Uni.CR179

/-- The override of the two nodes `μ₁`, `μ₂` by the constants `c₁`, `c₂`. -/
noncomputable def ov2 (μ₁ : UE) (c₁ : ℂ) (μ₂ : UE) (c₂ : ℂ) : UE → Option ℂ :=
  fun s ↦ if s = μ₁ then some c₁ else if s = μ₂ then some c₂ else none

/-- Two subterms replaced at once (every occurrence, outermost first). -/
def repl2 (o₁ n₁ o₂ n₂ : UE) : UE → UE
  | .x => if UE.x = o₁ then n₁ else if UE.x = o₂ then n₂ else .x
  | .cst q => if UE.cst q = o₁ then n₁ else if UE.cst q = o₂ then n₂ else .cst q
  | .add a b => if UE.add a b = o₁ then n₁ else if UE.add a b = o₂ then n₂
      else .add (repl2 o₁ n₁ o₂ n₂ a) (repl2 o₁ n₁ o₂ n₂ b)
  | .mul a b => if UE.mul a b = o₁ then n₁ else if UE.mul a b = o₂ then n₂
      else .mul (repl2 o₁ n₁ o₂ n₂ a) (repl2 o₁ n₁ o₂ n₂ b)
  | .neg a => if UE.neg a = o₁ then n₁ else if UE.neg a = o₂ then n₂
      else .neg (repl2 o₁ n₁ o₂ n₂ a)
  | .inv a => if UE.inv a = o₁ then n₁ else if UE.inv a = o₂ then n₂
      else .inv (repl2 o₁ n₁ o₂ n₂ a)
  | .root k a => if UE.root k a = o₁ then n₁ else if UE.root k a = o₂ then n₂
      else .root k (repl2 o₁ n₁ o₂ n₂ a)
  | .exp a => if UE.exp a = o₁ then n₁ else if UE.exp a = o₂ then n₂
      else .exp (repl2 o₁ n₁ o₂ n₂ a)
  | .log a => if UE.log a = o₁ then n₁ else if UE.log a = o₂ then n₂
      else .log (repl2 o₁ n₁ o₂ n₂ a)
  | .atan a => if UE.atan a = o₁ then n₁ else if UE.atan a = o₂ then n₂
      else .atan (repl2 o₁ n₁ o₂ n₂ a)

/-- **The override of two nodes is a substitution.** -/
theorem fv_ov2 (m₁ ν₁ m₂ ν₂ : UE) (c₁ c₂ z : ℂ) (hν₁ : fv ov0 ν₁ z = c₁)
    (hν₂ : fv ov0 ν₂ z = c₂) :
    ∀ e : UE, fv (ov2 (.exp m₁) c₁ (.exp m₂) c₂) e z =
      fv ov0 (repl2 (.exp m₁) ν₁ (.exp m₂) ν₂ e) z
  | .x => by
    unfold repl2; split
    · next he => cases he
    · split
      · next he => cases he
      · rfl
  | .cst q => by
    unfold repl2; split
    · next he => cases he
    · split
      · next he => cases he
      · rfl
  | .add a b => by
    unfold repl2; split
    · next he => cases he
    · split
      · next he => cases he
      · show fv (ov2 (.exp m₁) c₁ (.exp m₂) c₂) a z + fv (ov2 (.exp m₁) c₁ (.exp m₂) c₂) b z =
          fv ov0 (repl2 (.exp m₁) ν₁ (.exp m₂) ν₂ a) z + fv ov0 (repl2 (.exp m₁) ν₁ (.exp m₂) ν₂ b) z
        rw [fv_ov2 m₁ ν₁ m₂ ν₂ c₁ c₂ z hν₁ hν₂ a, fv_ov2 m₁ ν₁ m₂ ν₂ c₁ c₂ z hν₁ hν₂ b]
  | .mul a b => by
    unfold repl2; split
    · next he => cases he
    · split
      · next he => cases he
      · show fv (ov2 (.exp m₁) c₁ (.exp m₂) c₂) a z * fv (ov2 (.exp m₁) c₁ (.exp m₂) c₂) b z =
          fv ov0 (repl2 (.exp m₁) ν₁ (.exp m₂) ν₂ a) z * fv ov0 (repl2 (.exp m₁) ν₁ (.exp m₂) ν₂ b) z
        rw [fv_ov2 m₁ ν₁ m₂ ν₂ c₁ c₂ z hν₁ hν₂ a, fv_ov2 m₁ ν₁ m₂ ν₂ c₁ c₂ z hν₁ hν₂ b]
  | .neg a => by
    unfold repl2; split
    · next he => cases he
    · split
      · next he => cases he
      · show -fv (ov2 (.exp m₁) c₁ (.exp m₂) c₂) a z = -fv ov0 (repl2 (.exp m₁) ν₁ (.exp m₂) ν₂ a) z
        rw [fv_ov2 m₁ ν₁ m₂ ν₂ c₁ c₂ z hν₁ hν₂ a]
  | .inv a => by
    unfold repl2; split
    · next he => cases he
    · split
      · next he => cases he
      · show (fv (ov2 (.exp m₁) c₁ (.exp m₂) c₂) a z)⁻¹ = (fv ov0 (repl2 (.exp m₁) ν₁ (.exp m₂) ν₂ a) z)⁻¹
        rw [fv_ov2 m₁ ν₁ m₂ ν₂ c₁ c₂ z hν₁ hν₂ a]
  | .root k a => by
    unfold repl2; split
    · next he => cases he
    · split
      · next he => cases he
      · show fv (ov2 (.exp m₁) c₁ (.exp m₂) c₂) a z ^ ((k : ℂ)⁻¹) =
          fv ov0 (repl2 (.exp m₁) ν₁ (.exp m₂) ν₂ a) z ^ ((k : ℂ)⁻¹)
        rw [fv_ov2 m₁ ν₁ m₂ ν₂ c₁ c₂ z hν₁ hν₂ a]
  | .exp a => by
    unfold repl2; split
    · next he =>
      rw [hν₁]
      show ((ov2 (.exp m₁) c₁ (.exp m₂) c₂) (.exp a)).getD (Complex.exp (fv (ov2 (.exp m₁) c₁ (.exp m₂) c₂) a z)) = c₁
      have : (ov2 (.exp m₁) c₁ (.exp m₂) c₂) (.exp a) = some c₁ := by
        unfold ov2; split_ifs; rfl
      rw [this]
      rfl
    · next he =>
      split
      · next he' =>
        rw [hν₂]
        show ((ov2 (.exp m₁) c₁ (.exp m₂) c₂) (.exp a)).getD (Complex.exp (fv (ov2 (.exp m₁) c₁ (.exp m₂) c₂) a z)) = c₂
        have : (ov2 (.exp m₁) c₁ (.exp m₂) c₂) (.exp a) = some c₂ := by
          unfold ov2; split_ifs; rfl
        rw [this]
        rfl
      · next he' =>
        show ((ov2 (.exp m₁) c₁ (.exp m₂) c₂) (.exp a)).getD (Complex.exp (fv (ov2 (.exp m₁) c₁ (.exp m₂) c₂) a z)) =
          Complex.exp (fv ov0 (repl2 (.exp m₁) ν₁ (.exp m₂) ν₂ a) z)
        have : (ov2 (.exp m₁) c₁ (.exp m₂) c₂) (.exp a) = none := by
          unfold ov2; split_ifs; rfl
        rw [this, fv_ov2 m₁ ν₁ m₂ ν₂ c₁ c₂ z hν₁ hν₂ a]
        rfl
  | .log a => by
    unfold repl2; split
    · next he => cases he
    · split
      · next he => cases he
      · show Complex.log (fv (ov2 (.exp m₁) c₁ (.exp m₂) c₂) a z) = Complex.log (fv ov0 (repl2 (.exp m₁) ν₁ (.exp m₂) ν₂ a) z)
        rw [fv_ov2 m₁ ν₁ m₂ ν₂ c₁ c₂ z hν₁ hν₂ a]
  | .atan a => by
    unfold repl2; split
    · next he => cases he
    · split
      · next he => cases he
      · show Complex.arctan (fv (ov2 (.exp m₁) c₁ (.exp m₂) c₂) a z) =
          Complex.arctan (fv ov0 (repl2 (.exp m₁) ν₁ (.exp m₂) ν₂ a) z)
        rw [fv_ov2 m₁ ν₁ m₂ ν₂ c₁ c₂ z hν₁ hν₂ a]

lemma ov2_hov (m₁ m₂ : UE) {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    ∀ s c', ov2 (.exp m₁) c₁ (.exp m₂) c₂ s = some c' → s ∈ [UE.exp m₁, UE.exp m₂] ∧ c' ≠ 0 := by
  intro s c' h
  unfold ov2 at h
  split_ifs at h with hs hs'
  · obtain rfl := Option.some.inj h
    exact ⟨by simp [hs], hc₁⟩
  · obtain rfl := Option.some.inj h
    exact ⟨by simp [hs'], hc₂⟩

/-- **The check of a reading with two placeholders** `US.mu η₁`, `US.mu η₂` for the constant
expressions `ν₁`, `ν₂`. -/
def muChk2 (η₁ η₂ : ℚ) (ν₁ ν₂ : UE) (t : ℚ) (u0 ue : UE) : Bool :=
  goodChk [US.mu η₁, US.mu η₂] t ue && goodChk [US.mu η₁, US.mu η₂] t u0 &&
    decide (repl2 (US.mu η₁) ν₁ (US.mu η₂) ν₂ u0 = u0) &&
    feq t u0 (repl2 (US.mu η₁) ν₁ (US.mu η₂) ν₂ ue)

/-- **A checked reading with two placeholders**: the input and the reading have an elementary
integral together, the reading is good at `t`, and the function of the input under the
override is its function in the canonical model. -/
theorem input_of_muChk2 {η₁ η₂ : ℚ} {ν₁ ν₂ u0 ue : UE} {c₁ c₂ : ℂ} {t : ℚ} (hc₁ : c₁ ≠ 0)
    (hc₂ : c₂ ≠ 0) (hν₁ : ∀ z, fv ov0 ν₁ z = c₁) (hν₂ : ∀ z, fv ov0 ν₂ z = c₂)
    (hchk : muChk2 η₁ η₂ ν₁ ν₂ t u0 ue = true) :
    (HasElementaryIntegral (gR (t : ℂ) (ov2 (US.mu η₁) c₁ (US.mu η₂) c₂) u0) ↔
        HasElementaryIntegral (gR (t : ℂ) (ov2 (US.mu η₁) c₁ (US.mu η₂) c₂) ue)) ∧
      Good (t : ℂ) (ov2 (US.mu η₁) c₁ (US.mu η₂) c₂) ue ∧
      fv (ov2 (US.mu η₁) c₁ (US.mu η₂) c₂) u0 = fv ov0 u0 := by
  simp only [muChk2, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hg, hg0⟩, hfr⟩, hfeq⟩ := hchk
  have hov := ov2_hov (.mul UT.kap (.cst η₁)) (.mul UT.kap (.cst η₂)) hc₁ hc₂
  have hsub : ∀ (e : UE) (z : ℂ), fv (ov2 (US.mu η₁) c₁ (US.mu η₂) c₂) e z =
      fv ov0 (repl2 (US.mu η₁) ν₁ (US.mu η₂) ν₂ e) z := fun e z ↦
    fv_ov2 (.mul UT.kap (.cst η₁)) ν₁ (.mul UT.kap (.cst η₂)) ν₂ c₁ c₂ z (hν₁ z) (hν₂ z) e
  refine ⟨hei_germ_eq' (goodChk_spec hov hg0) (goodChk_spec hov hg) ?_, goodChk_spec hov hg, ?_⟩
  · filter_upwards [feq_spec _ _ hfeq] with z hz
    rw [hsub u0 z, hfr, hz, hsub ue z]
  · funext z
    rw [hsub u0 z, hfr]

/-- The expression `exp(i c √a)` (`exp(i c)` for `a = 1`). -/
def nuI (c : ℚ) (a : ℕ) : UE :=
  if a = 1 then .exp (.mul UT.kap (.cst c))
  else .exp (.mul UT.kap (.mul (.cst c) (.root 2 (.cst (a : ℚ)))))

lemma fv_nuI (c : ℚ) (a : ℕ) (z : ℂ) :
    fv ov0 (nuI c a) z = Complex.exp (Complex.I * ((c : ℂ) * (Real.sqrt a : ℂ))) := by
  unfold nuI
  split
  · next h =>
    subst h
    show Complex.exp (fv ov0 UT.kap z * (c : ℂ)) = _
    rw [fv_kap']
    simp
  · show Complex.exp (fv ov0 UT.kap z * ((c : ℂ) * ((((a : ℚ)) : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹)))) = _
    rw [fv_kap', sqrt_cpow (by positivity)]
    push_cast
    rfl

end Uni.MF257
