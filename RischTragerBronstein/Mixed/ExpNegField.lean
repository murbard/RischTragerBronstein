import RischTragerBronstein.Mixed.GermSteps
import RischTragerBronstein.Mixed.ShiftRead
import RischTragerBronstein.Mixed.SplitRead
import RischTragerBronstein.Mixed.BranchRead
import RischTragerBronstein.Mixed.ExpNegRead
import RischTragerBronstein.Mixed.LWCheckDep

/-!
# Proved germ-field readings for exponentials, radical-exponential factors, and `exp(asinh L)` (a172)

Turns the real-value / sample-point readings of `a169ExpNegText`, `a169RootExpText`,
`a162ExpAsinhText`, `a162ExpConstText`, and `acsch(exp u)` / `asech(exp u)` into proved
`HasElementaryIntegral` equivalences in the germ model `Uni.RM`:

1. **`expNegU` and `UET.expNeg`** (`exp(-u) = 1/exp(u)`, also beside sines and cosines):
   * `fv_expNegU`, `hei_expNegU`: unconditional at every `z₀ : ℂ` (`ρM (.exp (.neg a)) =
     (ρM (.exp (expNegU a)))⁻¹`, `DS_eq_of_mem`, `hei_congr_DS`);
   * `UET` (expressions with `.sin` and `.cos`), `UET.toUE`, `UET.fv_toUE`, `UET.rv_expNeg`,
     `UET.toUE_expNeg`, `hei_expNeg_uet`: `e.expNeg.toUE = expNegU e.toUE`, so the reading
     preserves `HasElementaryIntegral` in the germ field at every `z₀ : ℂ`.
2. **`rootExpU`** (`a169RootExpText`: `root(n, ∑ cᵢ exp(kᵢ x + dᵢ)) =
   exp((k x + d)/n) root(n, ∑ cᵢ exp((kᵢ - k) x + dᵢ - d))`):
   * `cpow_exp_mul_near`: `(exp(B z) * A z)^{1/n} =ᶠ[𝓝 z₀] exp(B z / n) * (A z)^{1/n}` near any
     `z₀` where `B z₀ ∈ ℝ` and `A z₀` is real and in `Complex.slitPlane` (`> 0`), by continuity of
     `Im(B z + log(A z))` at `0 ∈ (-π, π)` and `Complex.log_exp`;
   * `fv_rootExpU_nhds`, `hei_rootExpU`: transfers `HasElementaryIntegral` between `gR (t₀ : ℂ) ov0 e`
     and `gR (t₀ : ℂ) ov0 (rootExpU e)` via `hei_DS_of_expPolySteps`.
3. **`expAsinhU`** (`a162ExpAsinhText`: `exp(k asinh L) = (L + √(1 + L²))^k`):
   * `add_sqrt_one_add_sq_ne_zero`: `w + (1 + w²)^{1/2} ≠ 0` at every `w : ℂ`;
   * `fv_expAsinhU`, `hei_expAsinhU`: `DS (T z₀ ov0 e) = DS (T z₀ ov0 (expAsinhU L R e))` at every
     `z₀` where `Good z₀ ov0 (expAsinhU L R e)` holds and `asinh L` remains a node of the reading.
4. **`expAffU`** (`a162ExpConstText`: `exp(k x + c) = exp(c) exp(x/m)^{k m}`):
   * `fv_expAffU`, `hei_expAffU`: transfers `HasElementaryIntegral` at every `z₀` with
     `Good z₀ ov0 q` via `hei_DS_of_expPolySteps` (the single base `exp(z/m)`).
5. **`hei_rootDenExp`** (`acsch(exp u)`, `asech(exp u)` after `expNegU`:
   `root(n, P(e^u)/(e^u)^{n m}) = root(n, P(e^u))/(e^u)^m`):
   * `denExpOK`, `replRootU`, `hei_rootDenExp`: `DS (T (t₀ : ℂ) ov0 e₁) = DS (T (t₀ : ℂ) ov0 e₂)`
     and equal germs at any real `t₀` with `Good (t₀ : ℂ) ov0 e₂`.

No Schanuel axiom: `#print axioms` uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

open Filter Topology Set Polynomial Differential IntermediateField
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.style.longLine false
set_option linter.flexible false

noncomputable section

namespace Uni.RM

open CPoly Biquad

/-! ### Germ helpers (`ρM` congruences and principal roots of exponential products) -/

lemma DS_mono {z₀ : ℂ} {S₁ S₂ : Set (Mer z₀)} (h : S₁ ⊆ S₂) : DS S₁ ≤ DS S₂ :=
  DS_le_of_mem fun t ht ↦ subset_DS S₂ (h ht)

lemma T_mono_nodes {z₀ : ℂ} {ov : UE → Option ℂ} {e₁ e₂ : UE}
    (h : ∀ s ∈ e₁.nodes, s ∈ e₂.nodes) : T z₀ ov e₁ ⊆ T z₀ ov e₂ := by
  rintro t (rfl | ⟨s, hs, rfl⟩)
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨s, h s hs, rfl⟩

lemma good_exp_cst (z₀ : ℂ) (d : ℚ) : Good z₀ ov0 (.exp (.cst d)) :=
  ⟨trivial, fun _ hc ↦ absurd hc (by simp [ov0]), fun _ ↦ analyticAt_const⟩

lemma ρM_congr_nhds {z₀ : ℂ} {s t : UE} (h : fv ov0 s =ᶠ[𝓝 z₀] fv ov0 t) :
    ρM z₀ ov0 s = ρM z₀ ov0 t := by
  have hne : fv ov0 s =ᶠ[𝓝[≠] z₀] fv ov0 t := h.filter_mono nhdsWithin_le_nhds
  by_cases ht : MeromorphicAt (fv ov0 t) z₀
  · have hs : MeromorphicAt (fv ov0 s) z₀ := ht.congr hne.symm
    rw [ρM_eq hs, ρM_eq ht, mk_eq_mk]
    exact hne
  · have hs : ¬ MeromorphicAt (fv ov0 s) z₀ := fun hs ↦ ht (hs.congr hne)
    unfold ρM
    simp [hs, ht]

lemma ρM_congr_fun {z₀ : ℂ} {s t : UE} (h : ∀ z, fv ov0 s z = fv ov0 t z) :
    ρM z₀ ov0 s = ρM z₀ ov0 t :=
  ρM_congr_nhds (Eventually.of_forall h)

lemma ρM_inv_fun {z₀ : ℂ} {s t : UE} (h : ∀ z, fv ov0 s z = (fv ov0 t z)⁻¹) :
    ρM z₀ ov0 s = (ρM z₀ ov0 t)⁻¹ := by
  have hf : fv ov0 s = (fv ov0 t)⁻¹ := funext h
  by_cases ht : MeromorphicAt (fv ov0 t) z₀
  · have hs : MeromorphicAt (fv ov0 s) z₀ := by rw [hf]; exact ht.inv
    rw [ρM_eq hs, ρM_eq ht, mk_inv, mk_eq_mk]
    exact Eventually.of_forall h
  · have hs : ¬ MeromorphicAt (fv ov0 s) z₀ := by
      intro hs
      apply ht
      have hinv : fv ov0 t = (fv ov0 s)⁻¹ := by funext z; simp [h z]
      rw [hinv]; exact hs.inv
    unfold ρM
    simp [hs, ht]

/-- Near a point `z₀` where `B z₀` is real and `A z₀` is in `Complex.slitPlane` with
`(A z₀).im = 0` (so `A z₀` is a positive real), `(exp(B z) * A z)^{1/n} =
exp(B z / n) * (A z)^{1/n}` on a neighborhood of `z₀`. -/
lemma cpow_exp_mul_near {z₀ : ℂ} {B A : ℂ → ℂ} (n : ℕ) (hn : n ≠ 0)
    (hBc : AnalyticAt ℂ B z₀) (hBim : (B z₀).im = 0)
    (hAa : AnalyticAt ℂ A z₀) (hAs : A z₀ ∈ Complex.slitPlane) (hAim : (A z₀).im = 0) :
    (fun z ↦ (Complex.exp (B z) * A z) ^ ((n : ℂ)⁻¹)) =ᶠ[𝓝 z₀]
      fun z ↦ Complex.exp (B z * (n : ℂ)⁻¹) * A z ^ ((n : ℂ)⁻¹) := by
  have hAre : 0 < (A z₀).re := by
    rcases Complex.mem_slitPlane_iff.mp hAs with h | h
    · exact h
    · exact absurd hAim h
  have hlog_im0 : (Complex.log (A z₀)).im = 0 := by
    rw [Complex.log_im]
    have hAeq : A z₀ = ((A z₀).re : ℂ) := Complex.ext rfl (by simp [hAim])
    rw [hAeq, Complex.arg_ofReal_of_nonneg hAre.le]
  have him0 : (B z₀ + Complex.log (A z₀)).im = 0 := by
    simp [Complex.add_im, hBim, hlog_im0]
  have hcont_im : ContinuousAt (fun z ↦ (B z + Complex.log (A z)).im) z₀ :=
    Complex.continuous_im.continuousAt.comp (hBc.continuousAt.add (hAa.clog hAs).continuousAt)
  have hIoo : Ioo (-Real.pi) Real.pi ∈ 𝓝 ((B z₀ + Complex.log (A z₀)).im) := by
    rw [him0]
    exact Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos
  have hU₁ : ∀ᶠ z in 𝓝 z₀, (B z + Complex.log (A z)).im ∈ Ioo (-Real.pi) Real.pi :=
    hcont_im.eventually hIoo
  have hU₂ : ∀ᶠ z in 𝓝 z₀, A z ∈ Complex.slitPlane :=
    hAa.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hAs)
  filter_upwards [hU₁, hU₂] with z hz₁ hz₂
  have hAnz : A z ≠ 0 := Complex.slitPlane_ne_zero hz₂
  have hexp : Complex.exp (B z + Complex.log (A z)) = Complex.exp (B z) * A z := by
    rw [Complex.exp_add, Complex.exp_log hAnz]
  have hprod_nz : Complex.exp (B z) * A z ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hAnz
  rw [Complex.cpow_def_of_ne_zero hprod_nz, ← hexp,
    Complex.log_exp hz₁.1 hz₁.2.le, add_mul, Complex.exp_add,
    Complex.cpow_def_of_ne_zero hAnz]

/-! ### 1. `expNegU` and `UET.expNeg` (`a169ExpNegText`: `exp(-u) = 1/exp(u)`) -/

/-- `exp(-a)` written `1/exp(a)` throughout a `UE` expression (the mirror of `PE.a169ExpNeg`). -/
def expNegU : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (expNegU a) (expNegU b)
  | .mul a b => .mul (expNegU a) (expNegU b)
  | .neg a => .neg (expNegU a)
  | .inv a => .inv (expNegU a)
  | .exp (.neg a) => .inv (.exp (expNegU a))
  | .exp a => .exp (expNegU a)
  | .log a => .log (expNegU a)
  | .root n a => .root n (expNegU a)
  | .atan a => .atan (expNegU a)

lemma expNegU_exp_not_neg {a : UE} (h : ∀ b, a ≠ .neg b) :
    expNegU (.exp a) = .exp (expNegU a) := by
  cases a <;> simp [expNegU] at h ⊢

theorem fv_expNegU : ∀ (e : UE) (z : ℂ), fv ov0 (expNegU e) z = fv ov0 e z
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, z => by simp only [expNegU, fv, Pi.add_apply, fv_expNegU a z, fv_expNegU b z]
  | .mul a b, z => by simp only [expNegU, fv, Pi.mul_apply, fv_expNegU a z, fv_expNegU b z]
  | .neg a, z => by simp only [expNegU, fv, Pi.neg_apply, fv_expNegU a z]
  | .inv a, z => by simp only [expNegU, fv, Pi.inv_apply, fv_expNegU a z]
  | .exp (.neg a), z => by
    simp only [expNegU, fv, Pi.inv_apply, Pi.neg_apply, Option.getD_none, fv_expNegU a z,
      Complex.exp_neg]
  | .exp .x, _ => rfl
  | .exp (.cst _), _ => rfl
  | .exp (.add a b), z => by
    change Complex.exp (fv ov0 (expNegU (.add a b)) z) = Complex.exp (fv ov0 (.add a b) z)
    rw [fv_expNegU (.add a b) z]
  | .exp (.mul a b), z => by
    change Complex.exp (fv ov0 (expNegU (.mul a b)) z) = Complex.exp (fv ov0 (.mul a b) z)
    rw [fv_expNegU (.mul a b) z]
  | .exp (.inv a), z => by
    change Complex.exp (fv ov0 (expNegU (.inv a)) z) = Complex.exp (fv ov0 (.inv a) z)
    rw [fv_expNegU (.inv a) z]
  | .exp (.exp a), z => by
    change Complex.exp (fv ov0 (expNegU (.exp a)) z) = Complex.exp (fv ov0 (.exp a) z)
    rw [fv_expNegU (.exp a) z]
  | .exp (.log a), z => by
    change Complex.exp (fv ov0 (expNegU (.log a)) z) = Complex.exp (fv ov0 (.log a) z)
    rw [fv_expNegU (.log a) z]
  | .exp (.root n a), z => by
    change Complex.exp (fv ov0 (expNegU (.root n a)) z) = Complex.exp (fv ov0 (.root n a) z)
    rw [fv_expNegU (.root n a) z]
  | .exp (.atan a), z => by
    change Complex.exp (fv ov0 (expNegU (.atan a)) z) = Complex.exp (fv ov0 (.atan a) z)
    rw [fv_expNegU (.atan a) z]
  | .log a, z => by simp only [expNegU, fv, fv_expNegU a z]
  | .root n a, z => by simp only [expNegU, fv, fv_expNegU a z]
  | .atan a, z => by simp only [expNegU, fv, fv_expNegU a z]

lemma ρM_exp_neg (z₀ : ℂ) (a : UE) :
    ρM z₀ ov0 (.exp (.neg a)) = (ρM z₀ ov0 (.exp (expNegU a)))⁻¹ :=
  ρM_inv_fun fun z ↦ by
    simp only [fv, Pi.neg_apply, Option.getD_none, fv_expNegU a z, Complex.exp_neg]

theorem val_expNegU (z₀ : ℂ) :
    ∀ e : UE, UE.val (xM z₀) (ρM z₀ ov0) (expNegU e) = UE.val (xM z₀) (ρM z₀ ov0) e
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by simp only [expNegU, UE.val, val_expNegU z₀ a, val_expNegU z₀ b]
  | .mul a b => by simp only [expNegU, UE.val, val_expNegU z₀ a, val_expNegU z₀ b]
  | .neg a => by simp only [expNegU, UE.val, val_expNegU z₀ a]
  | .inv a => by simp only [expNegU, UE.val, val_expNegU z₀ a]
  | .exp (.neg a) => by
    change (ρM z₀ ov0 (.exp (expNegU a)))⁻¹ = ρM z₀ ov0 (.exp (.neg a))
    exact (ρM_exp_neg z₀ a).symm
  | .exp .x => rfl
  | .exp (.cst _) => rfl
  | .exp (.add a b) => ρM_congr_fun (fv_expNegU (.exp (.add a b)))
  | .exp (.mul a b) => ρM_congr_fun (fv_expNegU (.exp (.mul a b)))
  | .exp (.inv a) => ρM_congr_fun (fv_expNegU (.exp (.inv a)))
  | .exp (.exp a) => ρM_congr_fun (fv_expNegU (.exp (.exp a)))
  | .exp (.log a) => ρM_congr_fun (fv_expNegU (.exp (.log a)))
  | .exp (.root n a) => ρM_congr_fun (fv_expNegU (.exp (.root n a)))
  | .exp (.atan a) => ρM_congr_fun (fv_expNegU (.exp (.atan a)))
  | .log a => ρM_congr_fun (fv_expNegU (.log a))
  | .root n a => ρM_congr_fun (fv_expNegU (.root n a))
  | .atan a => ρM_congr_fun (fv_expNegU (.atan a))

private lemma nodes_to_expNegU (z₀ : ℂ) :
    ∀ (e : UE), ∀ s ∈ e.nodes, ρM z₀ ov0 s ∈ DS (T z₀ ov0 (expNegU e))
  | .x, _, hs => by simp [UE.nodes] at hs
  | .cst _, _, hs => by simp [UE.nodes] at hs
  | .add a b, s, hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact DS_mono (T_mono_nodes fun u hu ↦ List.mem_append_left _ hu)
        (nodes_to_expNegU z₀ a s hs)
    · exact DS_mono (T_mono_nodes fun u hu ↦ List.mem_append_right _ hu)
        (nodes_to_expNegU z₀ b s hs)
  | .mul a b, s, hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact DS_mono (T_mono_nodes fun u hu ↦ List.mem_append_left _ hu)
        (nodes_to_expNegU z₀ a s hs)
    · exact DS_mono (T_mono_nodes fun u hu ↦ List.mem_append_right _ hu)
        (nodes_to_expNegU z₀ b s hs)
  | .neg a, s, hs => nodes_to_expNegU z₀ a s hs
  | .inv a, s, hs => nodes_to_expNegU z₀ a s hs
  | .log a, s, hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact DS_mono (T_mono_nodes fun u hu ↦ List.mem_append_left _ hu)
        (nodes_to_expNegU z₀ a s hs)
    · rw [List.mem_singleton.mp hs, ← ρM_congr_fun (fv_expNegU (.log a))]
      exact subset_DS _ (Set.mem_insert_of_mem _
        ⟨.log (expNegU a), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
  | .root n a, s, hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact DS_mono (T_mono_nodes fun u hu ↦ List.mem_append_left _ hu)
        (nodes_to_expNegU z₀ a s hs)
    · rw [List.mem_singleton.mp hs, ← ρM_congr_fun (fv_expNegU (.root n a))]
      exact subset_DS _ (Set.mem_insert_of_mem _
        ⟨.root n (expNegU a), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
  | .atan a, s, hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact DS_mono (T_mono_nodes fun u hu ↦ List.mem_append_left _ hu)
        (nodes_to_expNegU z₀ a s hs)
    · rw [List.mem_singleton.mp hs, ← ρM_congr_fun (fv_expNegU (.atan a))]
      exact subset_DS _ (Set.mem_insert_of_mem _
        ⟨.atan (expNegU a), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
  | .exp a, s, hs => by
    by_cases hneg : ∃ b, a = .neg b
    · obtain ⟨b, rfl⟩ := hneg
      rcases List.mem_append.mp hs with hs | hs
      · exact DS_mono (T_mono_nodes fun u hu ↦ List.mem_append_left _ hu)
          (nodes_to_expNegU z₀ b s hs)
      · rw [List.mem_singleton.mp hs, ρM_exp_neg z₀ b]
        refine (DS _).inv_mem (subset_DS _ (Set.mem_insert_of_mem _ ⟨.exp (expNegU b), ?_, rfl⟩))
        simp [expNegU, UE.nodes]
    · have hexp := expNegU_exp_not_neg fun b hb ↦ hneg ⟨b, hb⟩
      rcases List.mem_append.mp hs with hs | hs
      · have hsub : ∀ u ∈ (expNegU a).nodes, u ∈ (expNegU (.exp a)).nodes := by
          intro u hu; rw [hexp]; exact List.mem_append_left _ hu
        exact DS_mono (T_mono_nodes hsub) (nodes_to_expNegU z₀ a s hs)
      · rw [List.mem_singleton.mp hs, ← ρM_congr_fun (fv_expNegU (.exp a)), hexp]
        exact subset_DS _ (Set.mem_insert_of_mem _
          ⟨.exp (expNegU a), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)

private lemma nodes_from_expNegU (z₀ : ℂ) :
    ∀ (e : UE), ∀ u ∈ (expNegU e).nodes, ρM z₀ ov0 u ∈ DS (T z₀ ov0 e)
  | .x, _, hu => by simp [expNegU, UE.nodes] at hu
  | .cst _, _, hu => by simp [expNegU, UE.nodes] at hu
  | .add a b, u, hu => by
    rcases List.mem_append.mp hu with hu | hu
    · exact DS_mono (T_mono_nodes fun s hs ↦ List.mem_append_left _ hs)
        (nodes_from_expNegU z₀ a u hu)
    · exact DS_mono (T_mono_nodes fun s hs ↦ List.mem_append_right _ hs)
        (nodes_from_expNegU z₀ b u hu)
  | .mul a b, u, hu => by
    rcases List.mem_append.mp hu with hu | hu
    · exact DS_mono (T_mono_nodes fun s hs ↦ List.mem_append_left _ hs)
        (nodes_from_expNegU z₀ a u hu)
    · exact DS_mono (T_mono_nodes fun s hs ↦ List.mem_append_right _ hs)
        (nodes_from_expNegU z₀ b u hu)
  | .neg a, u, hu => nodes_from_expNegU z₀ a u hu
  | .inv a, u, hu => nodes_from_expNegU z₀ a u hu
  | .log a, u, hu => by
    rcases List.mem_append.mp hu with hu | hu
    · exact DS_mono (T_mono_nodes fun s hs ↦ List.mem_append_left _ hs)
        (nodes_from_expNegU z₀ a u hu)
    · rw [List.mem_singleton.mp hu]
      change ρM z₀ ov0 (expNegU (.log a)) ∈ _
      rw [ρM_congr_fun (fv_expNegU (.log a))]
      exact subset_DS _ (Set.mem_insert_of_mem _
        ⟨.log a, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
  | .root n a, u, hu => by
    rcases List.mem_append.mp hu with hu | hu
    · exact DS_mono (T_mono_nodes fun s hs ↦ List.mem_append_left _ hs)
        (nodes_from_expNegU z₀ a u hu)
    · rw [List.mem_singleton.mp hu]
      change ρM z₀ ov0 (expNegU (.root n a)) ∈ _
      rw [ρM_congr_fun (fv_expNegU (.root n a))]
      exact subset_DS _ (Set.mem_insert_of_mem _
        ⟨.root n a, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
  | .atan a, u, hu => by
    rcases List.mem_append.mp hu with hu | hu
    · exact DS_mono (T_mono_nodes fun s hs ↦ List.mem_append_left _ hs)
        (nodes_from_expNegU z₀ a u hu)
    · rw [List.mem_singleton.mp hu]
      change ρM z₀ ov0 (expNegU (.atan a)) ∈ _
      rw [ρM_congr_fun (fv_expNegU (.atan a))]
      exact subset_DS _ (Set.mem_insert_of_mem _
        ⟨.atan a, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
  | .exp a, u, hu => by
    by_cases hneg : ∃ b, a = .neg b
    · obtain ⟨b, rfl⟩ := hneg
      simp only [expNegU, UE.nodes, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact DS_mono (T_mono_nodes fun s hs ↦ List.mem_append_left _ hs)
          (nodes_from_expNegU z₀ b u hu)
      · have hinv : ρM z₀ ov0 (.exp (expNegU b)) = (ρM z₀ ov0 (.exp (.neg b)))⁻¹ := by
          rw [ρM_exp_neg z₀ b, inv_inv]
        rw [hinv]
        exact (DS _).inv_mem (subset_DS _ (Set.mem_insert_of_mem _
          ⟨.exp (.neg b), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩))
    · have hexp := expNegU_exp_not_neg fun b hb ↦ hneg ⟨b, hb⟩
      rw [hexp] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact DS_mono (T_mono_nodes fun s hs ↦ List.mem_append_left _ hs)
          (nodes_from_expNegU z₀ a u hu)
      · rw [List.mem_singleton.mp hu, ← hexp, ρM_congr_fun (fv_expNegU (.exp a))]
        exact subset_DS _ (Set.mem_insert_of_mem _
          ⟨.exp a, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)

theorem DS_expNegU (z₀ : ℂ) (e : UE) :
    DS (T z₀ ov0 e) = DS (T z₀ ov0 (expNegU e)) := by
  refine DS_eq_of_mem ?_ ?_
  · rintro t (rfl | ⟨s, hs, rfl⟩)
    · exact subset_DS _ (Set.mem_insert _ _)
    · exact nodes_to_expNegU z₀ e s hs
  · rintro t (rfl | ⟨u, hu, rfl⟩)
    · exact subset_DS _ (Set.mem_insert _ _)
    · exact nodes_from_expNegU z₀ e u hu

/-- **`exp(-u) = 1/exp(u)` preserves the germ field and elementary integrability at every
`z₀ : ℂ` (no condition `Good` required).** -/
theorem hei_expNegU (e : UE) (z₀ : ℂ) :
    HasElementaryIntegral (gR z₀ ov0 e) ↔ HasElementaryIntegral (gR z₀ ov0 (expNegU e)) := by
  refine hei_congr_DS (DS_expNegU z₀ e) _ _ ?_
  change (gR z₀ ov0 e : Mer z₀) = (gR z₀ ov0 (expNegU e) : Mer z₀)
  rw [gR, val_R_coe _ _ (fun _ h ↦ h), gR, val_R_coe _ _ (fun _ h ↦ h)]
  exact (val_expNegU z₀ e).symm

/-- Expressions with `.sin` and `.cos` (the mirror of the CLI's `PE`), for `a169ExpNegText`. -/
inductive UET where
  | x : UET
  | cst : ℚ → UET
  | add : UET → UET → UET
  | mul : UET → UET → UET
  | neg : UET → UET
  | inv : UET → UET
  | exp : UET → UET
  | log : UET → UET
  | root : ℕ → UET → UET
  | sin : UET → UET
  | cos : UET → UET
  | atan : UET → UET
  deriving DecidableEq, Repr

namespace UET

/-- Complex function value of a `UET` expression (`Complex.sin`, `Complex.cos`). -/
def fv : UET → ℂ → ℂ
  | .x => id
  | .cst q => fun _ ↦ (q : ℂ)
  | .add a b => fv a + fv b
  | .mul a b => fv a * fv b
  | .neg a => -fv a
  | .inv a => (fv a)⁻¹
  | .exp a => fun z ↦ Complex.exp (fv a z)
  | .log a => fun z ↦ Complex.log (fv a z)
  | .root n a => fun z ↦ fv a z ^ ((n : ℂ)⁻¹)
  | .sin a => fun z ↦ Complex.sin (fv a z)
  | .cos a => fun z ↦ Complex.cos (fv a z)
  | .atan a => fun z ↦ Complex.arctan (fv a z)

/-- Real function value of a `UET` expression (`Real.sin`, `Real.cos`). -/
def rv : UET → ℝ → ℝ
  | .x => id
  | .cst q => fun _ ↦ (q : ℝ)
  | .add a b => rv a + rv b
  | .mul a b => rv a * rv b
  | .neg a => -rv a
  | .inv a => (rv a)⁻¹
  | .exp a => fun t ↦ Real.exp (rv a t)
  | .log a => fun t ↦ Real.log |rv a t|
  | .root n a => fun t ↦ rv a t ^ ((n : ℝ)⁻¹)
  | .sin a => fun t ↦ Real.sin (rv a t)
  | .cos a => fun t ↦ Real.cos (rv a t)
  | .atan a => fun t ↦ Real.arctan (rv a t)

/-- `exp(-a)` written `1/exp(a)` throughout a `UET` expression (the mirror of `PE.a169ExpNeg`). -/
def expNeg : UET → UET
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add a.expNeg b.expNeg
  | .mul a b => .mul a.expNeg b.expNeg
  | .neg a => .neg a.expNeg
  | .inv a => .inv a.expNeg
  | .exp (.neg a) => .inv (.exp a.expNeg)
  | .exp a => .exp a.expNeg
  | .log a => .log a.expNeg
  | .root n a => .root n a.expNeg
  | .sin a => .sin a.expNeg
  | .cos a => .cos a.expNeg
  | .atan a => .atan a.expNeg

/-- Euler's exponential reading into `UE`: `sin a = (e^{ia} - e^{-ia})/(2i)`,
`cos a = (e^{ia} + e^{-ia})/2` (`e^{ia} = UT.tau a.toUE`). -/
def toUE : UET → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add a.toUE b.toUE
  | .mul a b => .mul a.toUE b.toUE
  | .neg a => .neg a.toUE
  | .inv a => .inv a.toUE
  | .exp a => .exp a.toUE
  | .log a => .log a.toUE
  | .root n a => .root n a.toUE
  | .sin a =>
    let t := UT.tau a.toUE
    .mul (.inv (.mul (.cst 2) UT.kap)) (.add t (.neg (.inv t)))
  | .cos a =>
    let t := UT.tau a.toUE
    .mul (.cst (1 / 2)) (.add t (.inv t))
  | .atan a => .atan a.toUE

theorem rv_expNeg : ∀ (e : UET) (t : ℝ), e.expNeg.rv t = e.rv t
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, t => by simp only [expNeg, rv, Pi.add_apply, rv_expNeg a t, rv_expNeg b t]
  | .mul a b, t => by simp only [expNeg, rv, Pi.mul_apply, rv_expNeg a t, rv_expNeg b t]
  | .neg a, t => by simp only [expNeg, rv, Pi.neg_apply, rv_expNeg a t]
  | .inv a, t => by simp only [expNeg, rv, Pi.inv_apply, rv_expNeg a t]
  | .exp (.neg a), t => by
    simp only [expNeg, rv, Pi.inv_apply, Pi.neg_apply, rv_expNeg a t, Real.exp_neg]
  | .exp .x, _ => rfl
  | .exp (.cst _), _ => rfl
  | .exp (.add a b), t => by
    change Real.exp ((UET.add a b).expNeg.rv t) = Real.exp ((UET.add a b).rv t)
    rw [rv_expNeg (.add a b) t]
  | .exp (.mul a b), t => by
    change Real.exp ((UET.mul a b).expNeg.rv t) = Real.exp ((UET.mul a b).rv t)
    rw [rv_expNeg (.mul a b) t]
  | .exp (.inv a), t => by
    change Real.exp ((UET.inv a).expNeg.rv t) = Real.exp ((UET.inv a).rv t)
    rw [rv_expNeg (.inv a) t]
  | .exp (.exp a), t => by
    change Real.exp ((UET.exp a).expNeg.rv t) = Real.exp ((UET.exp a).rv t)
    rw [rv_expNeg (.exp a) t]
  | .exp (.log a), t => by
    change Real.exp ((UET.log a).expNeg.rv t) = Real.exp ((UET.log a).rv t)
    rw [rv_expNeg (.log a) t]
  | .exp (.root n a), t => by
    change Real.exp ((UET.root n a).expNeg.rv t) = Real.exp ((UET.root n a).rv t)
    rw [rv_expNeg (.root n a) t]
  | .exp (.sin a), t => by
    change Real.exp ((UET.sin a).expNeg.rv t) = Real.exp ((UET.sin a).rv t)
    rw [rv_expNeg (.sin a) t]
  | .exp (.cos a), t => by
    change Real.exp ((UET.cos a).expNeg.rv t) = Real.exp ((UET.cos a).rv t)
    rw [rv_expNeg (.cos a) t]
  | .exp (.atan a), t => by
    change Real.exp ((UET.atan a).expNeg.rv t) = Real.exp ((UET.atan a).rv t)
    rw [rv_expNeg (.atan a) t]
  | .log a, t => by simp only [expNeg, rv, rv_expNeg a t]
  | .root n a, t => by simp only [expNeg, rv, rv_expNeg a t]
  | .sin a, t => by simp only [expNeg, rv, rv_expNeg a t]
  | .cos a, t => by simp only [expNeg, rv, rv_expNeg a t]
  | .atan a, t => by simp only [expNeg, rv, rv_expNeg a t]

private lemma sin_euler (w : ℂ) :
    (2 * Complex.I)⁻¹ * (Complex.exp (Complex.I * w) + -(Complex.exp (Complex.I * w))⁻¹) =
      Complex.sin w := by
  rw [← sub_eq_add_neg, ← Complex.exp_neg, Complex.sin]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  apply mul_left_cancel₀ h2I
  rw [← mul_assoc, mul_inv_cancel₀ h2I, one_mul, mul_comm w Complex.I,
    show -w * Complex.I = -(Complex.I * w) by ring]
  linear_combination (Complex.exp (Complex.I * w) - Complex.exp (-(Complex.I * w))) *
    Complex.I_mul_I

private lemma cos_euler (w : ℂ) :
    (1 / 2 : ℂ) * (Complex.exp (Complex.I * w) + (Complex.exp (Complex.I * w))⁻¹) =
      Complex.cos w := by
  rw [← Complex.exp_neg, Complex.cos, mul_comm w Complex.I,
    show -w * Complex.I = -(Complex.I * w) by ring]
  ring

theorem fv_toUE : ∀ (e : UET) (z : ℂ), RM.fv ov0 e.toUE z = e.fv z
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, z => by simp only [toUE, RM.fv, fv, Pi.add_apply, fv_toUE a z, fv_toUE b z]
  | .mul a b, z => by simp only [toUE, RM.fv, fv, Pi.mul_apply, fv_toUE a z, fv_toUE b z]
  | .neg a, z => by simp only [toUE, RM.fv, fv, Pi.neg_apply, fv_toUE a z]
  | .inv a, z => by simp only [toUE, RM.fv, fv, Pi.inv_apply, fv_toUE a z]
  | .exp a, z => by simp only [toUE, RM.fv, fv, Option.getD_none, fv_toUE a z]
  | .log a, z => by simp only [toUE, RM.fv, fv, fv_toUE a z]
  | .root n a, z => by simp only [toUE, RM.fv, fv, fv_toUE a z]
  | .sin a, z => by
    simp only [toUE, UT.tau, RM.fv, fv, Pi.mul_apply, Pi.inv_apply, Pi.add_apply, Pi.neg_apply,
      Option.getD_none, LW.fv_kap, fv_toUE a z, Rat.cast_ofNat]
    exact sin_euler (a.fv z)
  | .cos a, z => by
    simp only [toUE, UT.tau, RM.fv, fv, Pi.mul_apply, Pi.inv_apply, Pi.add_apply,
      Option.getD_none, LW.fv_kap, fv_toUE a z]
    push_cast
    exact cos_euler (a.fv z)
  | .atan a, z => by simp only [toUE, RM.fv, fv, fv_toUE a z]

private lemma toUE_ne_neg {a : UET} (h : ∀ b, a ≠ .neg b) : ∀ u, a.toUE ≠ .neg u := by
  cases a <;> simp [toUE] at h ⊢

theorem toUE_expNeg : ∀ e : UET, e.expNeg.toUE = expNegU e.toUE
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by simp only [expNeg, toUE, expNegU, toUE_expNeg a, toUE_expNeg b]
  | .mul a b => by simp only [expNeg, toUE, expNegU, toUE_expNeg a, toUE_expNeg b]
  | .neg a => by simp only [expNeg, toUE, expNegU, toUE_expNeg a]
  | .inv a => by simp only [expNeg, toUE, expNegU, toUE_expNeg a]
  | .exp a => by
    by_cases hneg : ∃ b, a = .neg b
    · obtain ⟨b, rfl⟩ := hneg
      simp only [expNeg, toUE, expNegU, toUE_expNeg b]
    · have hnot : ∀ b, a ≠ .neg b := fun b hb ↦ hneg ⟨b, hb⟩
      have ha_exp : (UET.exp a).expNeg = .exp a.expNeg := by
        cases a <;> simp [expNeg] at hnot ⊢
      rw [ha_exp, toUE, toUE, expNegU_exp_not_neg (toUE_ne_neg hnot), toUE_expNeg a]
  | .log a => by simp only [expNeg, toUE, expNegU, toUE_expNeg a]
  | .root n a => by simp only [expNeg, toUE, expNegU, toUE_expNeg a]
  | .sin a => by
    simp only [expNeg, toUE, UT.tau, UT.kap, expNegU, toUE_expNeg a]
  | .cos a => by
    simp only [expNeg, toUE, UT.tau, UT.kap, expNegU, toUE_expNeg a]
  | .atan a => by simp only [expNeg, toUE, expNegU, toUE_expNeg a]

end UET

/-- **`a169ExpNegText`, proved in the germ model**: `exp(-u) = 1/exp(u)` beside sines and cosines
preserves the germ field and `HasElementaryIntegral` at every `z₀ : ℂ`. -/
theorem hei_expNeg_uet (e : UET) (z₀ : ℂ) :
    HasElementaryIntegral (gR z₀ ov0 e.toUE) ↔
      HasElementaryIntegral (gR z₀ ov0 e.expNeg.toUE) := by
  rw [e.toUE_expNeg]
  exact hei_expNegU e.toUE z₀

/-! ### 2. `rootExpU` (`a169RootExpText`: exponential factor taken out of a radicand) -/

lemma polyQ_nodes : ∀ (a : UE) (p : CPoly ℚ), LW.polyQ a = some p → a.nodes = []
  | .x, _, _ => rfl
  | .cst _, _, _ => rfl
  | .add a b, _, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, _⟩ := Option.map_eq_some_iff.mp h
    simp [UE.nodes, polyQ_nodes a p₁ h₁, polyQ_nodes b p₂ h₂]
  | .mul a b, _, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, _⟩ := Option.map_eq_some_iff.mp h
    simp [UE.nodes, polyQ_nodes a p₁ h₁, polyQ_nodes b p₂ h₂]
  | .neg a, _, h => by
    obtain ⟨p₁, h₁, _⟩ := Option.map_eq_some_iff.mp h
    exact polyQ_nodes a p₁ h₁
  | .inv a, _, h => by
    obtain ⟨p₁, h₁, _⟩ := Option.bind_eq_some_iff.mp h
    exact polyQ_nodes a p₁ h₁
  | .root _ _, _, h => by simp [LW.polyQ] at h
  | .exp _, _, h => by simp [LW.polyQ] at h
  | .log _, _, h => by simp [LW.polyQ] at h
  | .atan _, _, h => by simp [LW.polyQ] at h

/-- An affine polynomial `(d, k)` (`d + k x`) read from `UE` via `LW.polyQ` (matches `a.polyC?`
with `q.length ≤ 2`). -/
def affQ (a : UE) : Option (ℚ × ℚ) := do
  let p ← LW.polyQ a
  let q := CPoly.trim p
  if q.length > 2 then none
  else pure (q.getD 0 0, q.getD 1 0)

lemma affQ_spec {a : UE} {d k : ℚ} (h : affQ a = some (d, k)) :
    a.nodes = [] ∧ ∀ z : ℂ, fv ov0 a z = (d : ℂ) + (k : ℂ) * z := by
  unfold affQ at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with hlen
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hd, hk⟩ := h
  subst d k
  refine ⟨polyQ_nodes a p hp, fun z ↦ ?_⟩
  rw [LW.fv_poly ov0 a p hp z, ← P_trim' z p]
  rcases hq : CPoly.trim p with _ | ⟨c₀, _ | ⟨c₁, _ | ⟨_, _⟩⟩⟩
  · simp [P]
  · simp [P, CPoly.toPoly_cons]
  · simp [P, CPoly.toPoly_cons]
  · rw [hq] at hlen; simp at hlen

private lemma mem_nodes_iff_facU :
    ∀ (e : UE) (s : UE), s ∈ e.nodes ↔ ∃ f ∈ (facU e).2.1 ++ (facU e).2.2, s ∈ f.nodes
  | .mul u v, s => by
    simp only [UE.nodes, facU, List.mem_append]
    rw [mem_nodes_iff_facU u s, mem_nodes_iff_facU v s]
    constructor
    · rintro (⟨f, hf, hsf⟩ | ⟨f, hf, hsf⟩)
      · exact ⟨f, by rcases List.mem_append.mp hf with h | h <;> simp [h], hsf⟩
      · exact ⟨f, by rcases List.mem_append.mp hf with h | h <;> simp [h], hsf⟩
    · rintro ⟨f, (hf | hf) | (hf | hf), hsf⟩
      · exact Or.inl ⟨f, List.mem_append_left _ hf, hsf⟩
      · exact Or.inr ⟨f, List.mem_append_left _ hf, hsf⟩
      · exact Or.inl ⟨f, List.mem_append_right _ hf, hsf⟩
      · exact Or.inr ⟨f, List.mem_append_right _ hf, hsf⟩
  | .neg u, s => by simp only [UE.nodes, facU, mem_nodes_iff_facU u s]
  | .cst _, s => by simp [UE.nodes, facU]
  | .inv u, s => by
    simp only [UE.nodes, facU, mem_nodes_iff_facU u s, List.mem_append]
    exact ⟨fun ⟨f, hf, hsf⟩ ↦ ⟨f, hf.symm, hsf⟩, fun ⟨f, hf, hsf⟩ ↦ ⟨f, hf.symm, hsf⟩⟩
  | .x, s => by simp [facU]
  | .add _ _, s => by simp [facU]
  | .root _ _, s => by simp [facU]
  | .exp _, s => by simp [facU]
  | .log _, s => by simp [facU]
  | .atan _, s => by simp [facU]

/-- A term `c · exp(k x + d)` of a radicand, as `(c, d, k)` (the mirror of `PE.a169ExpTerm`). -/
def expTermU (t : UE) : Option (ℚ × ℚ × ℚ) :=
  let (c, nf, df) := facU t
  if !df.isEmpty then none
  else match nf with
    | [.exp a] => (affQ a).map fun (d, k) ↦ (c, d, k)
    | _ => none

private lemma expTermU_spec {t : UE} {c d k : ℚ} (h : expTermU t = some (c, d, k)) :
    (∃ a, (∀ s ∈ t.nodes, s = .exp a) ∧ .exp a ∈ t.nodes ∧ affQ a = some (d, k)) ∧
    (∀ z₀ : ℂ, Good z₀ ov0 t) ∧
    ∀ z : ℂ, fv ov0 t z = (c : ℂ) * Complex.exp ((d : ℂ) + (k : ℂ) * z) := by
  unfold expTermU at h
  cases hfac : facU t with
  | mk c₀ nd =>
    cases nd with
    | mk nf df =>
      rw [hfac] at h
      dsimp only at h
      cases df with
      | cons _ _ => simp at h
      | nil =>
        dsimp only [List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases nf with
        | nil => simp at h
        | cons f rest =>
          cases rest with
          | cons _ _ => simp at h
          | nil =>
            cases f with
            | exp a =>
              obtain ⟨⟨d', k'⟩, haff, hEq⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at hEq
              obtain ⟨hc, hd, hk⟩ := hEq
              subst c₀ d' k'
              obtain ⟨han, hfv_a⟩ := affQ_spec haff
              have hgood_exp : ∀ z₀ : ℂ, Good z₀ ov0 (.exp a) := fun z₀ ↦ by
                refine ⟨LW.good_of_nodes a (by simp [han]), fun _ hc ↦ absurd hc (by simp),
                  fun _ ↦ ?_⟩
                have hf : fv ov0 a = fun z ↦ (d : ℂ) + (k : ℂ) * z := funext hfv_a
                rw [hf]
                exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)
              have hmem_iff : ∀ s, s ∈ t.nodes ↔ s = .exp a := fun s ↦ by
                rw [mem_nodes_iff_facU t s, hfac]
                simp [UE.nodes, han]
              refine ⟨⟨a, fun s hs ↦ (hmem_iff s).mp hs, (hmem_iff (.exp a)).mpr rfl, haff⟩,
                fun z₀ ↦ LW.good_of_nodes t fun s hs ↦ by
                  rw [(hmem_iff s).mp hs]; exact hgood_exp z₀,
                fun z ↦ ?_⟩
              rw [LW.fv_eq_val ov0 z t, facU_val z (fun s ↦ fv ov0 s z) t, hfac]
              simp [prV, UE.val, fv, Option.getD_none, hfv_a z]
            | x | cst _ | add _ _ | mul _ _ | neg _ | inv _ | root _ _ | log _ | atan _ =>
              simp at h

/-- `exp(k x + d)` (`1` for `k = d = 0`; the mirror of `a169MkExp`). -/
def mkExpU (d k : ℚ) : UE :=
  let kx : UE := if k = 1 then .x else .mul (.cst k) .x
  if k = 0 then (if d = 0 then .cst 1 else .exp (.cst d))
  else if d = 0 then .exp kx else .exp (.add kx (.cst d))

/-- A term `c · mkExpU d k` inside the reduced radicand of `a169RootExp`. -/
def mkExpTermU (c d k : ℚ) : UE :=
  let e := mkExpU d k
  if e == .cst 1 then .cst c else if c = 1 then e else .mul (.cst c) e

/-- Data when a radical `root(n, s)` is rewritten by `rootExpU`: `(l, km, d0)`. -/
def rootExpMatch (n : ℕ) (s : UE) : Option (List (ℚ × ℚ × ℚ) × ℚ × ℚ) := do
  let l ← (termsU s).mapM expTermU
  let km := l.foldl (fun (acc : ℚ) (u : ℚ × ℚ × ℚ) ↦ min acc u.2.2) ((l.headD (0, 0, 0)).2.2)
  if n = 0 || l.length < 2 || l.all (fun (u : ℚ × ℚ × ℚ) ↦ u.2.2 == km) then none
  else
    let d0 := ((l.find? fun (u : ℚ × ℚ × ℚ) ↦ u.2.2 == km).getD (0, 0, 0)).2.1
    pure (l, km, d0)

/-- **a169's root-exponential reading** on `UE` (the mirror of `PE.a169RootExp`). -/
def rootExpU : UE → UE
  | .root n s =>
    match rootExpMatch n s with
    | some (l, km, d0) =>
      let tm : ℚ × ℚ × ℚ → UE := fun u ↦ mkExpTermU u.1 (u.2.1 - d0) (u.2.2 - km)
      .mul (mkExpU (d0 / n) (km / n)) (.root n (sumU (l.map tm)))
    | none => .root n (rootExpU s)
  | .add a b => .add (rootExpU a) (rootExpU b)
  | .mul a b => .mul (rootExpU a) (rootExpU b)
  | .neg a => .neg (rootExpU a)
  | .inv a => .inv (rootExpU a)
  | .exp a => .exp (rootExpU a)
  | .log a => .log (rootExpU a)
  | .atan a => .atan (rootExpU a)
  | e => e

/-- Exponential polynomials `C (d0 / n) + C (km / n) * X` adjoined by `rootExpU`. -/
def rootExpPolys : UE → List ℂ[X]
  | .root n s =>
    match rootExpMatch n s with
    | some (_, km, d0) => [C ((d0 / (n : ℚ) : ℚ) : ℂ) + C ((km / (n : ℚ) : ℚ) : ℂ) * X]
    | none => rootExpPolys s
  | .add a b | .mul a b => rootExpPolys a ++ rootExpPolys b
  | .neg a | .inv a | .exp a | .log a | .atan a => rootExpPolys a
  | .x | .cst _ => []

private lemma rootExpU_eq_cst : ∀ {e : UE} {c : ℚ}, rootExpU e = .cst c → e = .cst c
  | .x, _, h => by simp [rootExpU] at h
  | .cst _, _, h => by simpa [rootExpU] using h
  | .add _ _, _, h => by simp [rootExpU] at h
  | .mul _ _, _, h => by simp [rootExpU] at h
  | .neg _, _, h => by simp [rootExpU] at h
  | .inv _, _, h => by simp [rootExpU] at h
  | .exp _, _, h => by simp [rootExpU] at h
  | .log _, _, h => by simp [rootExpU] at h
  | .atan _, _, h => by simp [rootExpU] at h
  | .root n s, _, h => by
    simp only [rootExpU] at h
    split at h <;> simp at h

lemma fv_mkExpU (d k : ℚ) (z : ℂ) :
    fv ov0 (mkExpU d k) z = Complex.exp ((d : ℂ) + (k : ℂ) * z) := by
  unfold mkExpU
  dsimp only
  by_cases hk0 : k = 0
  · rw [if_pos hk0]; subst hk0
    by_cases hd0 : d = 0 <;> simp [fv, Option.getD_none, hd0]
  · rw [if_neg hk0]
    by_cases hd0 : d = 0 <;> by_cases hk1 : k = 1 <;>
      simp [fv, Option.getD_none, hd0, hk1, add_comm]

lemma fv_mkExpTermU (c d k : ℚ) (z : ℂ) :
    fv ov0 (mkExpTermU c d k) z = (c : ℂ) * Complex.exp ((d : ℂ) + (k : ℂ) * z) := by
  unfold mkExpTermU
  dsimp only
  split_ifs with he1 hc1
  · have he : mkExpU d k = .cst 1 := by simpa using he1
    have hfv := fv_mkExpU d k z
    rw [he] at hfv
    simp only [fv] at hfv ⊢
    rw [← hfv]; push_cast; ring
  · simp [hc1, fv_mkExpU]
  · simp [fv, fv_mkExpU]

lemma good_mkExpU (z₀ : ℂ) (d k : ℚ) : Good z₀ ov0 (mkExpU d k) := by
  unfold mkExpU
  set kx : UE := if k = 1 then UE.x else .mul (.cst k) .x
  have hkx : AnalyticAt ℂ (fv ov0 kx) z₀ := by
    dsimp only [kx]
    split_ifs <;> simp only [fv]
    · exact analyticAt_id
    · exact analyticAt_const.mul analyticAt_id
  have hgkx : Good z₀ ov0 kx := by
    dsimp only [kx]; split_ifs <;> trivial
  change Good z₀ ov0 (if k = 0 then if d = 0 then .cst 1 else .exp (.cst d)
    else if d = 0 then .exp kx else .exp (.add kx (.cst d)))
  by_cases hk0 : k = 0
  · rw [if_pos hk0]
    by_cases hd0 : d = 0
    · rw [if_pos hd0]; trivial
    · rw [if_neg hd0]; exact good_exp_cst z₀ d
  · rw [if_neg hk0]
    by_cases hd0 : d = 0
    · rw [if_pos hd0]
      exact ⟨hgkx, fun _ hc ↦ absurd hc (by simp [ov0]), fun _ ↦ hkx⟩
    · rw [if_neg hd0]
      exact ⟨⟨hgkx, trivial⟩, fun _ hc ↦ absurd hc (by simp [ov0]),
        fun _ ↦ hkx.add analyticAt_const⟩

private lemma nodes_mkExpU (d k : ℚ) :
    (k = 0 ∧ ((mkExpU d k).nodes = [] ∨ (mkExpU d k).nodes = [.exp (.cst d)])) ∨
    (k ≠ 0 ∧ (mkExpU d k).nodes = [mkExpU d k]) := by
  unfold mkExpU
  dsimp only
  by_cases hk : k = 0
  · left
    refine ⟨hk, ?_⟩
    rw [if_pos hk]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · right
    refine ⟨hk, ?_⟩
    rw [if_neg hk]
    have hkx : (if k = 1 then UE.x else .mul (.cst k) .x).nodes = [] := by
      split_ifs <;> rfl
    split_ifs <;> simp [UE.nodes, hkx]

private lemma nodes_mkExpTermU_sub (c d k : ℚ) :
    ∀ u ∈ (mkExpTermU c d k).nodes, u ∈ (mkExpU d k).nodes := by
  unfold mkExpTermU
  dsimp only
  intro u hu
  by_cases h1 : (mkExpU d k == .cst 1) = true
  · rw [if_pos h1] at hu; simp [UE.nodes] at hu
  · rw [if_neg h1] at hu
    by_cases h2 : c = 1
    · rw [if_pos h2] at hu; exact hu
    · rw [if_neg h2] at hu; simpa [UE.nodes] using hu

private lemma fv_sumU (z : ℂ) :
    ∀ ts : List UE, fv ov0 (sumU ts) z = (ts.map fun t ↦ fv ov0 t z).sum
  | [] => by simp [sumU, fv]
  | [t] => by simp [sumU]
  | t₁ :: t₂ :: r => by
    simp only [sumU, fv, Pi.add_apply, fv_sumU z (t₂ :: r), List.map_cons, List.sum_cons]

private lemma nodes_sumU_mem :
    ∀ (ts : List UE) (u : UE), u ∈ (sumU ts).nodes ↔ ∃ t ∈ ts, u ∈ t.nodes
  | [], u => by simp [sumU, UE.nodes]
  | [t], u => by simp [sumU]
  | t₁ :: t₂ :: r, u => by
    simp only [sumU, UE.nodes, List.mem_append, nodes_sumU_mem (t₂ :: r) u, List.mem_cons]
    exact ⟨fun h ↦ by
        rcases h with h | ⟨t, ht, hu⟩
        · exact ⟨t₁, Or.inl rfl, h⟩
        · exact ⟨t, Or.inr ht, hu⟩,
      fun ⟨t, ht, hu⟩ ↦ by
        rcases ht with rfl | ht
        · exact Or.inl hu
        · exact Or.inr ⟨t, ht, hu⟩⟩

private lemma list_sum_map_neg {α : Type*} (f : α → ℂ) :
    ∀ l : List α, (l.map fun x ↦ -f x).sum = -(l.map f).sum
  | [] => by simp
  | x :: xs => by simp only [List.map_cons, List.sum_cons, list_sum_map_neg f xs]; ring

private lemma fv_termsU (z : ℂ) :
    ∀ s : UE, (termsU s |>.map fun t ↦ fv ov0 t z).sum = fv ov0 s z
  | .add a b => by
    simp only [termsU, List.map_append, List.sum_append, fv_termsU z a, fv_termsU z b,
      fv, Pi.add_apply]
  | .neg a => by
    have hmap : List.map (fun t ↦ fv ov0 t z) ((termsU a).map UE.neg) =
        List.map (fun t ↦ -(fv ov0 t z)) (termsU a) := by
      rw [List.map_map]; rfl
    rw [termsU, hmap, list_sum_map_neg (fun t ↦ fv ov0 t z), fv_termsU z a]; rfl
  | .x | .cst _ | .mul _ _ | .inv _ | .root _ _ | .exp _ | .log _ | .atan _ => by
    simp [termsU]

private lemma nodes_termsU :
    ∀ (s : UE) (u : UE), u ∈ s.nodes ↔ ∃ t ∈ termsU s, u ∈ t.nodes
  | .add a b, u => by
    simp only [UE.nodes, termsU, List.mem_append, nodes_termsU a u, nodes_termsU b u]
    exact ⟨fun h ↦ h.elim (fun ⟨t, ht, hu⟩ ↦ ⟨t, Or.inl ht, hu⟩)
        (fun ⟨t, ht, hu⟩ ↦ ⟨t, Or.inr ht, hu⟩),
      fun ⟨t, ht, hu⟩ ↦ ht.elim (fun ht ↦ Or.inl ⟨t, ht, hu⟩) (fun ht ↦ Or.inr ⟨t, ht, hu⟩)⟩
  | .neg a, u => by
    simp only [UE.nodes, termsU, List.mem_map, nodes_termsU a u]
    exact ⟨fun ⟨t, ht, hu⟩ ↦ ⟨.neg t, ⟨t, ht, rfl⟩, hu⟩,
      fun ⟨_, ⟨t, ht, rfl⟩, hu⟩ ↦ ⟨t, ht, hu⟩⟩
  | .x, _ | .cst _, _ | .mul _ _, _ | .inv _, _ | .root _ _, _ | .exp _, _ | .log _, _
  | .atan _, _ => by simp [termsU]

private lemma mapM_forall₂ {α β : Type*} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → List.Forall₂ (fun x y ↦ f x = some y) xs ys
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst ys; exact List.Forall₂.nil
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys', hys', h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact List.Forall₂.cons hy (mapM_forall₂ hys')

private lemma forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {x}, x ∈ xs → ∃ y ∈ ys, R x y
  | _, _, .nil, _, hx => by cases hx
  | _, _, .cons hxy hrest, _, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨y, hy, hry⟩ := forall₂_mem_left hrest hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hry⟩

private lemma forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {y}, y ∈ ys → ∃ x ∈ xs, R x y
  | _, _, .nil, _, hy => by cases hy
  | _, _, .cons hxy hrest, _, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨x, hx, hrx⟩ := forall₂_mem_right hrest hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩

private lemma rootExpMatch_spec {n : ℕ} {s : UE} {l : List (ℚ × ℚ × ℚ)} {km d0 : ℚ}
    (h : rootExpMatch n s = some (l, km, d0)) :
    n ≠ 0 ∧ 2 ≤ l.length ∧ List.Forall₂ (fun t u ↦ expTermU t = some u) (termsU s) l ∧
    (∀ z₀ : ℂ, Good z₀ ov0 s) ∧ (∀ z₀ : ℂ, AnalyticAt ℂ (fv ov0 s) z₀) ∧
    (∀ z : ℂ, fv ov0 s z = Complex.exp ((d0 : ℂ) + (km : ℂ) * z) *
      fv ov0 (sumU (l.map fun u ↦ mkExpTermU u.1 (u.2.1 - d0) (u.2.2 - km))) z) := by
  unfold rootExpMatch at h
  obtain ⟨l', hl, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with hbad
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad
  have hf2 := mapM_forall₂ hl
  have hnodes_good : ∀ z₀ : ℂ, ∀ u ∈ s.nodes, Good z₀ ov0 u := by
    intro z₀ u hu
    obtain ⟨t, ht, hut⟩ := (nodes_termsU s u).mp hu
    obtain ⟨v, _, htv⟩ := forall₂_mem_left hf2 ht
    exact good_of_node t ((expTermU_spec htv).2.1 z₀) u hut
  have hgood_s : ∀ z₀ : ℂ, Good z₀ ov0 s := fun z₀ ↦ LW.good_of_nodes s (hnodes_good z₀)
  set d₀ := ((l'.find? fun (u : ℚ × ℚ × ℚ) ↦ u.2.2 ==
    l'.foldl (fun (acc : ℚ) (u : ℚ × ℚ × ℚ) ↦ min acc u.2.2)
      ((l'.headD (0, 0, 0)).2.2)).getD (0, 0, 0)).2.1
  set km₀ := l'.foldl (fun (acc : ℚ) (u : ℚ × ℚ × ℚ) ↦ min acc u.2.2) ((l'.headD (0, 0, 0)).2.2)
  have hsum_gen : ∀ {ts : List UE} {us : List (ℚ × ℚ × ℚ)},
      List.Forall₂ (fun t u ↦ expTermU t = some u) ts us →
      ∀ z : ℂ, (ts.map fun t ↦ fv ov0 t z).sum =
        Complex.exp ((d₀ : ℂ) + (km₀ : ℂ) * z) *
          ((us.map fun u ↦ mkExpTermU u.1 (u.2.1 - d₀) (u.2.2 - km₀)).map
            fun t ↦ fv ov0 t z).sum := by
    intro ts us htu_list z
    induction htu_list with
    | nil => simp
    | @cons t u ts us htu _ ih =>
      simp only [List.map_cons, List.sum_cons, (expTermU_spec htu).2.2 z,
        fv_mkExpTermU u.1 (u.2.1 - d₀) (u.2.2 - km₀) z, ih, mul_add]
      congr 1
      rw [show (u.1 : ℂ) * Complex.exp (((u.2.1 - d₀ : ℚ) : ℂ) + ((u.2.2 - km₀ : ℚ) : ℂ) * z) =
          (u.1 : ℂ) * Complex.exp (((u.2.1 : ℂ) - (d₀ : ℂ)) + ((u.2.2 : ℂ) - (km₀ : ℂ)) * z)
        by push_cast; rfl]
      rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
      congr 2; ring
  have hfv_eq : ∀ z : ℂ, fv ov0 s z = Complex.exp ((d₀ : ℂ) + (km₀ : ℂ) * z) *
      fv ov0 (sumU (l'.map fun u ↦ mkExpTermU u.1 (u.2.1 - d₀) (u.2.2 - km₀))) z := by
    intro z
    rw [← fv_termsU z s, fv_sumU z, hsum_gen hf2 z]
  have han_list : ∀ (us : List (ℚ × ℚ × ℚ)) (dv kv : ℚ) (z₀ : ℂ),
      AnalyticAt ℂ (fun z ↦ (us.map fun u ↦ (u.1 : ℂ) *
        Complex.exp (((u.2.1 - dv : ℚ) : ℂ) + ((u.2.2 - kv : ℚ) : ℂ) * z)).sum) z₀ := by
    intro us dv kv z₀
    induction us with
    | nil => simp; exact analyticAt_const
    | cons u rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (analyticAt_const.mul
        (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).cexp').add ih
  have han_A : ∀ z₀ : ℂ, AnalyticAt ℂ
      (fv ov0 (sumU (l'.map fun u ↦ mkExpTermU u.1 (u.2.1 - d₀) (u.2.2 - km₀)))) z₀ := by
    intro z₀
    have hfn : fv ov0 (sumU (l'.map fun u ↦ mkExpTermU u.1 (u.2.1 - d₀) (u.2.2 - km₀))) =
        fun z ↦ (l'.map fun u ↦ (u.1 : ℂ) *
          Complex.exp (((u.2.1 - d₀ : ℚ) : ℂ) + ((u.2.2 - km₀ : ℚ) : ℂ) * z)).sum := by
      funext z
      rw [fv_sumU, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun u _ ↦ fv_mkExpTermU _ _ _ z)
    rw [hfn]
    exact han_list l' d₀ km₀ z₀
  have han_s : ∀ z₀ : ℂ, AnalyticAt ℂ (fv ov0 s) z₀ := by
    intro z₀
    rw [funext hfv_eq]
    exact ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).cexp').mul (han_A z₀)
  exact ⟨hbad.1.1, hbad.1.2, hf2, hgood_s, han_s, hfv_eq⟩

private lemma sumU_ne_cst_of_two :
    ∀ {ts : List UE}, 2 ≤ ts.length → ∀ c : ℚ, sumU ts ≠ .cst c
  | [], h, _ => by simp at h
  | [_], h, _ => by simp at h
  | _ :: _ :: _, _, _ => by simp [sumU]

private lemma sumU_im_real (t₀ : ℝ) (l : List (ℚ × ℚ × ℚ)) (d0 km : ℚ) :
    (fv ov0 (sumU (l.map fun u ↦ mkExpTermU u.1 (u.2.1 - d0) (u.2.2 - km))) (t₀ : ℂ)).im = 0 := by
  rw [fv_sumU]
  induction l with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons, Complex.add_im, ih, add_zero, fv_mkExpTermU]
    have hexp_real : ((u.1 : ℂ) *
        Complex.exp (((u.2.1 - d0 : ℚ) : ℂ) + ((u.2.2 - km : ℚ) : ℂ) * (t₀ : ℂ))) =
        (((u.1 : ℝ) * Real.exp (((u.2.1 - d0 : ℚ) : ℝ) + ((u.2.2 - km : ℚ) : ℝ) * t₀) : ℝ) : ℂ) := by
      simp [Complex.ofReal_exp]
    rw [hexp_real, Complex.ofReal_im]

/-- At any real good point `t₀` of `rootExpU e`, `Good (t₀ : ℂ) ov0 e` holds and
`fv ov0 (rootExpU e) =ᶠ[𝓝 (t₀ : ℂ)] fv ov0 e`. -/
theorem fv_rootExpU_nhds (t₀ : ℝ) :
    ∀ e : UE, Good (t₀ : ℂ) ov0 (rootExpU e) →
      Good (t₀ : ℂ) ov0 e ∧ fv ov0 (rootExpU e) =ᶠ[𝓝 (t₀ : ℂ)] fv ov0 e
  | .x, _ => ⟨trivial, EventuallyEq.rfl⟩
  | .cst _, _ => ⟨trivial, EventuallyEq.rfl⟩
  | .add a b, hg => by
    obtain ⟨ga, fa⟩ := fv_rootExpU_nhds t₀ a hg.1
    obtain ⟨gb, fb⟩ := fv_rootExpU_nhds t₀ b hg.2
    exact ⟨⟨ga, gb⟩, fa.add fb⟩
  | .mul a b, hg => by
    obtain ⟨ga, fa⟩ := fv_rootExpU_nhds t₀ a hg.1
    obtain ⟨gb, fb⟩ := fv_rootExpU_nhds t₀ b hg.2
    exact ⟨⟨ga, gb⟩, fa.mul fb⟩
  | .neg a, hg => by
    obtain ⟨ga, fa⟩ := fv_rootExpU_nhds t₀ a hg
    exact ⟨ga, fa.neg⟩
  | .inv a, hg => by
    obtain ⟨ga, fa⟩ := fv_rootExpU_nhds t₀ a hg
    exact ⟨ga, fa.inv⟩
  | .exp a, hg => by
    obtain ⟨ga, fa⟩ := fv_rootExpU_nhds t₀ a hg.1
    refine ⟨⟨ga, fun _ hc ↦ absurd hc (by simp), fun _ ↦ (hg.2.2 rfl).congr fa⟩, ?_⟩
    filter_upwards [fa] with z hz
    simp only [rootExpU, fv, Option.getD_none, hz]
  | .log a, hg => by
    obtain ⟨ga, fa⟩ := fv_rootExpU_nhds t₀ a hg.1
    have h0 := fa.eq_of_nhds
    refine ⟨⟨ga, ?_⟩, ?_⟩
    · rcases hg.2 with ⟨han, hsl⟩ | ⟨c, hc0, hcst⟩
      · exact Or.inl ⟨han.congr fa, by rwa [← h0]⟩
      · exact Or.inr ⟨c, hc0, rootExpU_eq_cst hcst⟩
    · filter_upwards [fa] with z hz
      simp only [rootExpU, fv, hz]
  | .atan a, hg => by
    obtain ⟨ga, fa⟩ := fv_rootExpU_nhds t₀ a hg.1
    have h0 := fa.eq_of_nhds
    refine ⟨⟨ga, hg.2.1.congr fa, by simpa only [← h0] using hg.2.2⟩, ?_⟩
    filter_upwards [fa] with z hz
    simp only [rootExpU, fv, hz]
  | .root n s, hg => by
    cases hm : rootExpMatch n s with
    | none =>
      simp only [rootExpU, hm] at hg ⊢
      obtain ⟨gs, fs⟩ := fv_rootExpU_nhds t₀ s hg.1
      have h0 := fs.eq_of_nhds
      refine ⟨⟨gs, hg.2.1, ?_⟩, ?_⟩
      · rcases hg.2.2 with ⟨han, hsl⟩ | ⟨c, hcst⟩
        · exact Or.inl ⟨han.congr fs, by rwa [← h0]⟩
        · exact Or.inr ⟨c, rootExpU_eq_cst hcst⟩
      · filter_upwards [fs] with z hz
        simp only [fv, hz]
    | some v =>
      rcases v with ⟨l, km, d0⟩
      simp only [rootExpU, hm] at hg ⊢
      obtain ⟨hn0, hlen2, _, hgs, han_s, hfv_s⟩ := rootExpMatch_spec hm
      set a' := sumU (l.map fun u ↦ mkExpTermU u.1 (u.2.1 - d0) (u.2.2 - km))
      have ha'_ne_cst : ∀ c : ℚ, a' ≠ .cst c :=
        sumU_ne_cst_of_two (by simpa [a'] using hlen2)
      have hroot_good := hg.2
      obtain ⟨han_a', hsl_a'⟩ : AnalyticAt ℂ (fv ov0 a') (t₀ : ℂ) ∧
          fv ov0 a' (t₀ : ℂ) ∈ Complex.slitPlane := by
        rcases hroot_good.2.2 with h | ⟨c, hc⟩
        · exact h
        · exact absurd hc (ha'_ne_cst c)
      have hAim : (fv ov0 a' (t₀ : ℂ)).im = 0 := sumU_im_real t₀ l d0 km
      have hAre : 0 < (fv ov0 a' (t₀ : ℂ)).re := by
        rcases Complex.mem_slitPlane_iff.mp hsl_a' with h | h
        · exact h
        · exact absurd hAim h
      set B : ℂ → ℂ := fun z ↦ (d0 : ℂ) + (km : ℂ) * z
      have hBan : AnalyticAt ℂ B (t₀ : ℂ) :=
        analyticAt_const.add (analyticAt_const.mul analyticAt_id)
      have hBim : (B (t₀ : ℂ)).im = 0 := by
        have hBeq : B (t₀ : ℂ) = (((d0 : ℝ) + (km : ℝ) * t₀ : ℝ) : ℂ) := by push_cast; rfl
        rw [hBeq, Complex.ofReal_im]
      have hs_slit : fv ov0 s (t₀ : ℂ) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; left
        rw [hfv_s (t₀ : ℂ)]
        have hBeq : B (t₀ : ℂ) = (((d0 : ℝ) + (km : ℝ) * t₀ : ℝ) : ℂ) := by push_cast; rfl
        have hAeq : fv ov0 a' (t₀ : ℂ) = ((fv ov0 a' (t₀ : ℂ)).re : ℂ) :=
          Complex.ext rfl (by simp [hAim])
        change 0 < (Complex.exp (B (t₀ : ℂ)) * fv ov0 a' (t₀ : ℂ)).re
        rw [hBeq, ← Complex.ofReal_exp, hAeq, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_pos (Real.exp_pos _) hAre
      have hcpow := cpow_exp_mul_near n hn0 hBan hBim han_a' hsl_a' hAim
      refine ⟨⟨hgs (t₀ : ℂ), hn0, Or.inl ⟨han_s (t₀ : ℂ), hs_slit⟩⟩, ?_⟩
      filter_upwards [hcpow] with z hz
      simp only [fv, Pi.mul_apply, fv_mkExpU] at hz ⊢
      rw [hfv_s z]
      change Complex.exp (((d0 / (n : ℚ) : ℚ) : ℂ) + ((km / (n : ℚ) : ℚ) : ℂ) * z) *
          fv ov0 a' z ^ ((n : ℂ)⁻¹) = (Complex.exp (B z) * fv ov0 a' z) ^ ((n : ℂ)⁻¹)
      rw [hz]
      congr 2
      simp only [B]; push_cast; ring

private lemma ρM_mkExpU_eq_expPolyM (z₀ : ℂ) (d k : ℚ) :
    ρM z₀ ov0 (mkExpU d k) = expPolyM z₀ (C (d : ℂ) + C (k : ℂ) * X) := by
  rw [ρM_eq (mer (mkExpU d k) (good_mkExpU z₀ d k)), expPolyM, mk_eq_mk]
  exact Eventually.of_forall fun z ↦ by simp [fv_mkExpU]

private lemma rootExp_steps (t₀ : ℝ) :
    ∀ (e : UE), Good (t₀ : ℂ) ov0 (rootExpU e) →
      (∀ s ∈ e.nodes, ρM (t₀ : ℂ) ov0 s ∈ DS (T (t₀ : ℂ) ov0 (rootExpU e))) ∧
      (∀ p ∈ rootExpPolys e, expPolyM (t₀ : ℂ) p ∈ DS (T (t₀ : ℂ) ov0 (rootExpU e))) ∧
      (∀ u ∈ (rootExpU e).nodes, ρM (t₀ : ℂ) ov0 u ∈ IntermediateField.adjoin ℂ
        ((DS (T (t₀ : ℂ) ov0 e) : Set (Mer (t₀ : ℂ))) ∪
          {w | ∃ p ∈ rootExpPolys e, w = expPolyM (t₀ : ℂ) p}))
  | .x, _ => ⟨by simp [UE.nodes], by simp [rootExpPolys], by simp [rootExpU, UE.nodes]⟩
  | .cst _, _ => ⟨by simp [UE.nodes], by simp [rootExpPolys], by simp [rootExpU, UE.nodes]⟩
  | .neg a, hg => rootExp_steps t₀ a hg
  | .inv a, hg => rootExp_steps t₀ a hg
  | .add a b, hg => by
    obtain ⟨a1, a2, a3⟩ := rootExp_steps t₀ a hg.1
    obtain ⟨b1, b2, b3⟩ := rootExp_steps t₀ b hg.2
    have hma : DS (T (t₀ : ℂ) ov0 (rootExpU a)) ≤ DS (T (t₀ : ℂ) ov0 (rootExpU (.add a b))) :=
      DS_mono (T_mono_nodes fun _ h ↦ List.mem_append_left _ h)
    have hmb : DS (T (t₀ : ℂ) ov0 (rootExpU b)) ≤ DS (T (t₀ : ℂ) ov0 (rootExpU (.add a b))) :=
      DS_mono (T_mono_nodes fun _ h ↦ List.mem_append_right _ h)
    have hAa : IntermediateField.adjoin ℂ ((DS (T (t₀ : ℂ) ov0 a) : Set _) ∪
          {w | ∃ p ∈ rootExpPolys a, w = expPolyM (t₀ : ℂ) p}) ≤
        IntermediateField.adjoin ℂ ((DS (T (t₀ : ℂ) ov0 (.add a b)) : Set _) ∪
          {w | ∃ p ∈ rootExpPolys (.add a b), w = expPolyM (t₀ : ℂ) p}) := by
      refine IntermediateField.adjoin.mono ℂ _ _ ?_
      rintro w (hw | ⟨p, hp, rfl⟩)
      · exact Or.inl (DS_mono (T_mono_nodes fun _ h ↦ List.mem_append_left _ h) hw)
      · exact Or.inr ⟨p, List.mem_append_left _ hp, rfl⟩
    have hAb : IntermediateField.adjoin ℂ ((DS (T (t₀ : ℂ) ov0 b) : Set _) ∪
          {w | ∃ p ∈ rootExpPolys b, w = expPolyM (t₀ : ℂ) p}) ≤
        IntermediateField.adjoin ℂ ((DS (T (t₀ : ℂ) ov0 (.add a b)) : Set _) ∪
          {w | ∃ p ∈ rootExpPolys (.add a b), w = expPolyM (t₀ : ℂ) p}) := by
      refine IntermediateField.adjoin.mono ℂ _ _ ?_
      rintro w (hw | ⟨p, hp, rfl⟩)
      · exact Or.inl (DS_mono (T_mono_nodes fun _ h ↦ List.mem_append_right _ h) hw)
      · exact Or.inr ⟨p, List.mem_append_right _ hp, rfl⟩
    refine ⟨fun s hs ↦ ?_, fun p hp ↦ ?_, fun u hu ↦ ?_⟩
    · rcases List.mem_append.mp hs with hs | hs
      · exact hma (a1 s hs)
      · exact hmb (b1 s hs)
    · rcases List.mem_append.mp hp with hp | hp
      · exact hma (a2 p hp)
      · exact hmb (b2 p hp)
    · rcases List.mem_append.mp hu with hu | hu
      · exact hAa (a3 u hu)
      · exact hAb (b3 u hu)
  | .mul a b, hg => by
    obtain ⟨a1, a2, a3⟩ := rootExp_steps t₀ a hg.1
    obtain ⟨b1, b2, b3⟩ := rootExp_steps t₀ b hg.2
    have hma : DS (T (t₀ : ℂ) ov0 (rootExpU a)) ≤ DS (T (t₀ : ℂ) ov0 (rootExpU (.mul a b))) :=
      DS_mono (T_mono_nodes fun _ h ↦ List.mem_append_left _ h)
    have hmb : DS (T (t₀ : ℂ) ov0 (rootExpU b)) ≤ DS (T (t₀ : ℂ) ov0 (rootExpU (.mul a b))) :=
      DS_mono (T_mono_nodes fun _ h ↦ List.mem_append_right _ h)
    have hAa : IntermediateField.adjoin ℂ ((DS (T (t₀ : ℂ) ov0 a) : Set _) ∪
          {w | ∃ p ∈ rootExpPolys a, w = expPolyM (t₀ : ℂ) p}) ≤
        IntermediateField.adjoin ℂ ((DS (T (t₀ : ℂ) ov0 (.mul a b)) : Set _) ∪
          {w | ∃ p ∈ rootExpPolys (.mul a b), w = expPolyM (t₀ : ℂ) p}) := by
      refine IntermediateField.adjoin.mono ℂ _ _ ?_
      rintro w (hw | ⟨p, hp, rfl⟩)
      · exact Or.inl (DS_mono (T_mono_nodes fun _ h ↦ List.mem_append_left _ h) hw)
      · exact Or.inr ⟨p, List.mem_append_left _ hp, rfl⟩
    have hAb : IntermediateField.adjoin ℂ ((DS (T (t₀ : ℂ) ov0 b) : Set _) ∪
          {w | ∃ p ∈ rootExpPolys b, w = expPolyM (t₀ : ℂ) p}) ≤
        IntermediateField.adjoin ℂ ((DS (T (t₀ : ℂ) ov0 (.mul a b)) : Set _) ∪
          {w | ∃ p ∈ rootExpPolys (.mul a b), w = expPolyM (t₀ : ℂ) p}) := by
      refine IntermediateField.adjoin.mono ℂ _ _ ?_
      rintro w (hw | ⟨p, hp, rfl⟩)
      · exact Or.inl (DS_mono (T_mono_nodes fun _ h ↦ List.mem_append_right _ h) hw)
      · exact Or.inr ⟨p, List.mem_append_right _ hp, rfl⟩
    refine ⟨fun s hs ↦ ?_, fun p hp ↦ ?_, fun u hu ↦ ?_⟩
    · rcases List.mem_append.mp hs with hs | hs
      · exact hma (a1 s hs)
      · exact hmb (b1 s hs)
    · rcases List.mem_append.mp hp with hp | hp
      · exact hma (a2 p hp)
      · exact hmb (b2 p hp)
    · rcases List.mem_append.mp hu with hu | hu
      · exact hAa (a3 u hu)
      · exact hAb (b3 u hu)
  | .exp a, hg => by
    obtain ⟨a1, a2, a3⟩ := rootExp_steps t₀ a hg.1
    obtain ⟨_, fa⟩ := fv_rootExpU_nhds t₀ a hg.1
    have hfe : fv ov0 (.exp (rootExpU a)) =ᶠ[𝓝 (t₀ : ℂ)] fv ov0 (.exp a) := by
      filter_upwards [fa] with z hz; simp [fv, hz]
    have hma : DS (T (t₀ : ℂ) ov0 (rootExpU a)) ≤ DS (T (t₀ : ℂ) ov0 (rootExpU (.exp a))) :=
      DS_mono (T_mono_nodes fun _ h ↦ List.mem_append_left _ h)
    have hAa : IntermediateField.adjoin ℂ ((DS (T (t₀ : ℂ) ov0 a) : Set _) ∪
          {w | ∃ p ∈ rootExpPolys a, w = expPolyM (t₀ : ℂ) p}) ≤
        IntermediateField.adjoin ℂ ((DS (T (t₀ : ℂ) ov0 (.exp a)) : Set _) ∪
          {w | ∃ p ∈ rootExpPolys (.exp a), w = expPolyM (t₀ : ℂ) p}) := by
      refine IntermediateField.adjoin.mono ℂ _ _ ?_
      rintro w (hw | hp)
      · exact Or.inl (DS_mono (T_mono_nodes fun _ h ↦ List.mem_append_left _ h) hw)
      · exact Or.inr hp
    refine ⟨fun s hs ↦ ?_, fun p hp ↦ hma (a2 p hp), fun u hu ↦ ?_⟩
    · rcases List.mem_append.mp hs with hs | hs
      · exact hma (a1 s hs)
      · rw [List.mem_singleton.mp hs, ← ρM_congr_nhds hfe]
        exact subset_DS _ (Set.mem_insert_of_mem _
          ⟨.exp (rootExpU a), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
    · rcases List.mem_append.mp hu with hu | hu
      · exact hAa (a3 u hu)
      · rw [List.mem_singleton.mp hu, ρM_congr_nhds hfe]
        exact IntermediateField.subset_adjoin ℂ _ (Or.inl (subset_DS _
          (Set.mem_insert_of_mem _ ⟨.exp a, List.mem_append_right _ (List.mem_singleton_self _),
            rfl⟩)))
  | .log a, hg => by
    obtain ⟨a1, a2, a3⟩ := rootExp_steps t₀ a hg.1
    obtain ⟨_, fa⟩ := fv_rootExpU_nhds t₀ a hg.1
    have hfl : fv ov0 (.log (rootExpU a)) =ᶠ[𝓝 (t₀ : ℂ)] fv ov0 (.log a) := by
      filter_upwards [fa] with z hz; simp [fv, hz]
    have hma : DS (T (t₀ : ℂ) ov0 (rootExpU a)) ≤ DS (T (t₀ : ℂ) ov0 (rootExpU (.log a))) :=
      DS_mono (T_mono_nodes fun _ h ↦ List.mem_append_left _ h)
    have hAa : IntermediateField.adjoin ℂ ((DS (T (t₀ : ℂ) ov0 a) : Set _) ∪
          {w | ∃ p ∈ rootExpPolys a, w = expPolyM (t₀ : ℂ) p}) ≤
        IntermediateField.adjoin ℂ ((DS (T (t₀ : ℂ) ov0 (.log a)) : Set _) ∪
          {w | ∃ p ∈ rootExpPolys (.log a), w = expPolyM (t₀ : ℂ) p}) := by
      refine IntermediateField.adjoin.mono ℂ _ _ ?_
      rintro w (hw | hp)
      · exact Or.inl (DS_mono (T_mono_nodes fun _ h ↦ List.mem_append_left _ h) hw)
      · exact Or.inr hp
    refine ⟨fun s hs ↦ ?_, fun p hp ↦ hma (a2 p hp), fun u hu ↦ ?_⟩
    · rcases List.mem_append.mp hs with hs | hs
      · exact hma (a1 s hs)
      · rw [List.mem_singleton.mp hs, ← ρM_congr_nhds hfl]
        exact subset_DS _ (Set.mem_insert_of_mem _
          ⟨.log (rootExpU a), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
    · rcases List.mem_append.mp hu with hu | hu
      · exact hAa (a3 u hu)
      · rw [List.mem_singleton.mp hu, ρM_congr_nhds hfl]
        exact IntermediateField.subset_adjoin ℂ _ (Or.inl (subset_DS _
          (Set.mem_insert_of_mem _ ⟨.log a, List.mem_append_right _ (List.mem_singleton_self _),
            rfl⟩)))
  | .atan a, hg => by
    obtain ⟨a1, a2, a3⟩ := rootExp_steps t₀ a hg.1
    obtain ⟨_, fa⟩ := fv_rootExpU_nhds t₀ a hg.1
    have hfa : fv ov0 (.atan (rootExpU a)) =ᶠ[𝓝 (t₀ : ℂ)] fv ov0 (.atan a) := by
      filter_upwards [fa] with z hz; simp [fv, hz]
    have hma : DS (T (t₀ : ℂ) ov0 (rootExpU a)) ≤ DS (T (t₀ : ℂ) ov0 (rootExpU (.atan a))) :=
      DS_mono (T_mono_nodes fun _ h ↦ List.mem_append_left _ h)
    have hAa : IntermediateField.adjoin ℂ ((DS (T (t₀ : ℂ) ov0 a) : Set _) ∪
          {w | ∃ p ∈ rootExpPolys a, w = expPolyM (t₀ : ℂ) p}) ≤
        IntermediateField.adjoin ℂ ((DS (T (t₀ : ℂ) ov0 (.atan a)) : Set _) ∪
          {w | ∃ p ∈ rootExpPolys (.atan a), w = expPolyM (t₀ : ℂ) p}) := by
      refine IntermediateField.adjoin.mono ℂ _ _ ?_
      rintro w (hw | hp)
      · exact Or.inl (DS_mono (T_mono_nodes fun _ h ↦ List.mem_append_left _ h) hw)
      · exact Or.inr hp
    refine ⟨fun s hs ↦ ?_, fun p hp ↦ hma (a2 p hp), fun u hu ↦ ?_⟩
    · rcases List.mem_append.mp hs with hs | hs
      · exact hma (a1 s hs)
      · rw [List.mem_singleton.mp hs, ← ρM_congr_nhds hfa]
        exact subset_DS _ (Set.mem_insert_of_mem _
          ⟨.atan (rootExpU a), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
    · rcases List.mem_append.mp hu with hu | hu
      · exact hAa (a3 u hu)
      · rw [List.mem_singleton.mp hu, ρM_congr_nhds hfa]
        exact IntermediateField.subset_adjoin ℂ _ (Or.inl (subset_DS _
          (Set.mem_insert_of_mem _ ⟨.atan a, List.mem_append_right _ (List.mem_singleton_self _),
            rfl⟩)))
  | .root n s, hg => by
    cases hm : rootExpMatch n s with
    | none =>
      have hg' : Good (t₀ : ℂ) ov0 (.root n (rootExpU s)) := by simpa [rootExpU, hm] using hg
      obtain ⟨s1, s2, s3⟩ := rootExp_steps t₀ s hg'.1
      obtain ⟨_, fs⟩ := fv_rootExpU_nhds t₀ s hg'.1
      have hfr : fv ov0 (.root n (rootExpU s)) =ᶠ[𝓝 (t₀ : ℂ)] fv ov0 (.root n s) := by
        filter_upwards [fs] with z hz; simp [fv, hz]
      have hms : DS (T (t₀ : ℂ) ov0 (rootExpU s)) ≤ DS (T (t₀ : ℂ) ov0 (rootExpU (.root n s))) := by
        simp only [rootExpU, hm]
        exact DS_mono (T_mono_nodes fun _ h ↦ List.mem_append_left _ h)
      have hAs : IntermediateField.adjoin ℂ ((DS (T (t₀ : ℂ) ov0 s) : Set _) ∪
            {w | ∃ p ∈ rootExpPolys s, w = expPolyM (t₀ : ℂ) p}) ≤
          IntermediateField.adjoin ℂ ((DS (T (t₀ : ℂ) ov0 (.root n s)) : Set _) ∪
            {w | ∃ p ∈ rootExpPolys (.root n s), w = expPolyM (t₀ : ℂ) p}) := by
        simp only [rootExpPolys, hm]
        refine IntermediateField.adjoin.mono ℂ _ _ ?_
        rintro w (hw | hp)
        · exact Or.inl (DS_mono (T_mono_nodes fun _ h ↦ List.mem_append_left _ h) hw)
        · exact Or.inr hp
      refine ⟨fun w hw ↦ ?_, fun p hp ↦ ?_, fun u hu ↦ ?_⟩
      · rcases List.mem_append.mp hw with hw | hw
        · exact hms (s1 w hw)
        · rw [List.mem_singleton.mp hw, ← ρM_congr_nhds hfr]
          simp only [rootExpU, hm]
          exact subset_DS _ (Set.mem_insert_of_mem _
            ⟨.root n (rootExpU s), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
      · simp only [rootExpPolys, hm] at hp
        exact hms (s2 p hp)
      · simp only [rootExpU, hm] at hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hAs (s3 u hu)
        · rw [List.mem_singleton.mp hu, ρM_congr_nhds hfr]
          exact IntermediateField.subset_adjoin ℂ _ (Or.inl (subset_DS _
            (Set.mem_insert_of_mem _ ⟨.root n s, List.mem_append_right _ (List.mem_singleton_self _),
              rfl⟩)))
    | some v =>
      rcases v with ⟨l, km, d0⟩
      set z₀ : ℂ := (t₀ : ℂ)
      obtain ⟨hg_orig, hfv_nhds⟩ := fv_rootExpU_nhds t₀ (.root n s) hg
      obtain ⟨hn0, _, hf2, _, _, _⟩ := rootExpMatch_spec hm
      set tm : ℚ × ℚ × ℚ → UE := fun u ↦ mkExpTermU u.1 (u.2.1 - d0) (u.2.2 - km)
      set E₀ : UE := mkExpU (d0 / n) (km / n)
      set R' : UE := .root n (sumU (l.map tm))
      set p₀ : ℂ[X] := C ((d0 / (n : ℚ) : ℚ) : ℂ) + C ((km / (n : ℚ) : ℚ) : ℂ) * X
      have hre_eq : rootExpU (.root n s) = .mul E₀ R' := by simp [rootExpU, hm, E₀, R', tm]
      have hg_re : Good z₀ ov0 (.mul E₀ R') := by rwa [← hre_eq]
      set S₁ := T z₀ ov0 (.root n s)
      set S₂ := T z₀ ov0 (rootExpU (.root n s))
      -- `expPolyM z₀ p₀ ∈ DS S₂`
      have hp₀_S₂ : expPolyM z₀ p₀ ∈ DS S₂ := by
        rcases nodes_mkExpU (d0 / n) (km / n) with ⟨hkm0, _⟩ | ⟨_, hE₀_nodes⟩
        · have hk0 : km / (n : ℚ) = 0 := hkm0
          have hconst : expPolyM z₀ p₀ =
              algebraMap ℂ (Mer z₀) (Complex.exp ((d0 / (n : ℚ) : ℚ) : ℂ)) := by
            rw [expPolyM, Mer.algebraMap_eq, mk_eq_mk]
            exact Eventually.of_forall fun z ↦ by simp [p₀, hk0]
          rw [hconst]; exact (DS S₂).algebraMap_mem _
        · rw [← ρM_mkExpU_eq_expPolyM z₀ (d0 / n) (km / n)]
          have hmem : E₀ ∈ (rootExpU (.root n s)).nodes := by
            rw [hre_eq]; simp [UE.nodes, E₀, hE₀_nodes]
          exact subset_DS S₂ (Set.mem_insert_of_mem _ ⟨E₀, hmem, rfl⟩)
      -- `(expPolyM z₀ p₀) ^ n = exp(d0 + km * z)`
      have hp₀_pow : (expPolyM z₀ p₀) ^ n =
          expPolyM z₀ (C (d0 : ℂ) + C (km : ℂ) * X) := by
        rw [expPolyM, expPolyM, mk_pow, mk_eq_mk]
        refine Eventually.of_forall fun z ↦ ?_
        simp only [Pi.pow_apply, p₀, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, ← Complex.exp_nat_mul]
        congr 1
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        push_cast; field_simp
      -- Any `mkExpU d k` with `k = 0` has constant germ
      have hmk_k0 : ∀ d : ℚ, ρM z₀ ov0 (mkExpU d 0) =
          algebraMap ℂ (Mer z₀) (Complex.exp (d : ℂ)) := by
        intro d
        rw [ρM_mkExpU_eq_expPolyM z₀ d 0, expPolyM, Mer.algebraMap_eq, mk_eq_mk]
        exact Eventually.of_forall fun z ↦ by simp
      -- 1. `s' ∈ (.root n s).nodes → ρM s' ∈ DS S₂`
      have h₁ : ∀ s' ∈ (UE.root n s).nodes, ρM z₀ ov0 s' ∈ DS S₂ := by
        intro s' hs'
        rcases List.mem_append.mp hs' with hs' | hs'
        · -- `s' ∈ s.nodes`: `s' = .exp a` from one of the terms `t ∈ termsU s`
          obtain ⟨t, ht, hst⟩ := (nodes_termsU s s').mp hs'
          obtain ⟨u, hu_mem, htu⟩ := forall₂_mem_left hf2 ht
          obtain ⟨⟨a, ha_only, _, haff⟩, _, _⟩ := expTermU_spec htu
          have hs'_eq := ha_only s' hst
          subst s'
          obtain ⟨_, hfv_a⟩ := affQ_spec haff
          -- `ρM (.exp a) = ρM (mkExpU (u.2.1 - d0) (u.2.2 - km)) * (expPolyM z₀ p₀) ^ n`
          have hgerm_a : ρM z₀ ov0 (.exp a) =
              ρM z₀ ov0 (mkExpU (u.2.1 - d0) (u.2.2 - km)) * (expPolyM z₀ p₀) ^ n := by
            have hga := good_of_node _ hg_orig (.exp a) (List.mem_append_left _ hs')
            rw [ρM_eq (mer _ hga), ρM_mkExpU_eq_expPolyM, hp₀_pow, expPolyM, expPolyM,
              mk_mul, mk_eq_mk]
            refine Eventually.of_forall fun z ↦ ?_
            simp only [Pi.mul_apply, fv, Option.getD_none, hfv_a z, Polynomial.eval_add,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← Complex.exp_add]
            congr 1; push_cast; ring
          rw [hgerm_a]
          refine (DS S₂).mul_mem ?_ (pow_mem hp₀_S₂ n)
          rcases nodes_mkExpU (u.2.1 - d0) (u.2.2 - km) with ⟨hk0, _⟩ | ⟨hk_ne, hmk_n⟩
          · rw [hk0, hmk_k0]; exact (DS S₂).algebraMap_mem _
          · -- `mkExpU (u.2.1 - d0) (u.2.2 - km)` is a node of `tm u` inside `R'`
            have hne1 : (mkExpU (u.2.1 - d0) (u.2.2 - km) == .cst 1) = false := by
              rw [beq_eq_false_iff_ne]
              intro h1
              rw [h1] at hmk_n; simp [UE.nodes] at hmk_n
            have hmem_tm : mkExpU (u.2.1 - d0) (u.2.2 - km) ∈ (tm u).nodes := by
              change mkExpU (u.2.1 - d0) (u.2.2 - km) ∈
                (mkExpTermU u.1 (u.2.1 - d0) (u.2.2 - km)).nodes
              unfold mkExpTermU
              dsimp only
              have hnot1 : ¬ (mkExpU (u.2.1 - d0) (u.2.2 - km) == .cst 1) = true := by
                rw [hne1]; decide
              rw [if_neg hnot1]
              by_cases hc1 : u.1 = 1
              · rw [if_pos hc1, hmk_n]; exact List.mem_singleton_self _
              · rw [if_neg hc1]; simp [UE.nodes, hmk_n]
            have hmem_sum : mkExpU (u.2.1 - d0) (u.2.2 - km) ∈ (sumU (l.map tm)).nodes :=
              (nodes_sumU_mem _ _).mpr ⟨tm u, List.mem_map_of_mem hu_mem, hmem_tm⟩
            have hmem_S₂ : mkExpU (u.2.1 - d0) (u.2.2 - km) ∈ (rootExpU (.root n s)).nodes := by
              rw [hre_eq]; simp [UE.nodes, R', hmem_sum]
            exact subset_DS S₂ (Set.mem_insert_of_mem _ ⟨_, hmem_S₂, rfl⟩)
        · -- `s' = .root n s`
          rw [List.mem_singleton.mp hs']
          have hroot_eq : ρM z₀ ov0 (.root n s) = ρM z₀ ov0 E₀ * ρM z₀ ov0 R' := by
            rw [ρM_eq (mer _ hg_orig), ρM_mkExpU_eq_expPolyM, expPolyM,
              ρM_eq (mer _ hg_re.2), mk_mul, mk_eq_mk]
            filter_upwards [hfv_nhds.filter_mono nhdsWithin_le_nhds] with z hz
            rw [← hz, hre_eq]
            simp only [fv, Pi.mul_apply, fv_mkExpU, E₀, R', Polynomial.eval_add,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          rw [hroot_eq]
          refine (DS S₂).mul_mem ?_ ?_
          · rw [ρM_mkExpU_eq_expPolyM]; exact hp₀_S₂
          · have hR'_mem : R' ∈ (rootExpU (.root n s)).nodes := by
              rw [hre_eq]; simp [UE.nodes, R']
            exact subset_DS S₂ (Set.mem_insert_of_mem _ ⟨R', hR'_mem, rfl⟩)
      -- 2. `p ∈ rootExpPolys (.root n s) → expPolyM z₀ p ∈ DS S₂`
      have h₂ : ∀ p ∈ rootExpPolys (.root n s), expPolyM z₀ p ∈ DS S₂ := by
        intro p hp
        simp only [rootExpPolys, hm, List.mem_singleton] at hp
        rwa [hp]
      -- 3. `u ∈ (rootExpU (.root n s)).nodes → ρM u ∈ adjoin ℂ (DS S₁ ∪ {expPolyM p₀})`
      have h₃ : ∀ u ∈ (rootExpU (.root n s)).nodes, ρM z₀ ov0 u ∈ IntermediateField.adjoin ℂ
          ((DS S₁ : Set (Mer z₀)) ∪
            {w | ∃ p ∈ rootExpPolys (.root n s), w = expPolyM z₀ p}) := by
        set U : Set (Mer z₀) := (DS S₁ : Set (Mer z₀)) ∪
          {w | ∃ p ∈ rootExpPolys (.root n s), w = expPolyM z₀ p}
        have hp₀_U : expPolyM z₀ p₀ ∈ IntermediateField.adjoin ℂ U := by
          refine IntermediateField.subset_adjoin ℂ U (Or.inr ⟨p₀, ?_, rfl⟩)
          simp [rootExpPolys, hm, p₀]
        intro u hu
        rw [hre_eq] at hu
        simp only [UE.nodes, R', List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | (hu | rfl)
        · -- `u ∈ E₀.nodes`
          rcases nodes_mkExpU (d0 / n) (km / n) with ⟨hk0, hnil | hcst⟩ | ⟨_, hself⟩
          · simp only [E₀] at hu; rw [hnil] at hu; cases hu
          · simp only [E₀] at hu; rw [hcst, List.mem_singleton] at hu
            rw [hu]
            have hc : ρM z₀ ov0 (.exp (.cst (d0 / n))) =
                algebraMap ℂ (Mer z₀) (Complex.exp ((d0 / (n : ℚ) : ℚ) : ℂ)) := by
              rw [ρM_eq (mer _ (good_exp_cst z₀ _)),
                Mer.algebraMap_eq, mk_eq_mk]
              exact Eventually.of_forall fun _ ↦ by simp [fv]
            rw [hc]
            exact IntermediateField.subset_adjoin ℂ U (Or.inl ((DS S₁).algebraMap_mem _))
          · simp only [E₀] at hu; rw [hself, List.mem_singleton] at hu
            rw [hu, ρM_mkExpU_eq_expPolyM]
            exact hp₀_U
        · -- `u ∈ (sumU (l.map tm)).nodes`
          obtain ⟨tmu, htmu, hut⟩ := (nodes_sumU_mem _ _).mp hu
          obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp htmu
          have hu_mk : u ∈ (mkExpU (v.2.1 - d0) (v.2.2 - km)).nodes :=
            nodes_mkExpTermU_sub _ _ _ u hut
          -- Find the original term `t ∈ termsU s` corresponding to `v ∈ l`
          obtain ⟨t, ht_mem, htv⟩ := forall₂_mem_right hf2 hv_mem
          obtain ⟨⟨a, _, ha_mem_t, haff⟩, _, _⟩ := expTermU_spec htv
          have ha_mem_s : UE.exp a ∈ s.nodes := (nodes_termsU s _).mpr ⟨t, ht_mem, ha_mem_t⟩
          have ha_mem_root : UE.exp a ∈ (UE.root n s).nodes := List.mem_append_left _ ha_mem_s
          obtain ⟨_, hfv_a⟩ := affQ_spec haff
          rcases nodes_mkExpU (v.2.1 - d0) (v.2.2 - km) with ⟨_, hnil | hcst⟩ | ⟨_, hself⟩
          · rw [hnil] at hu_mk; cases hu_mk
          · rw [hcst, List.mem_singleton] at hu_mk
            rw [hu_mk]
            have hc : ρM z₀ ov0 (.exp (.cst (v.2.1 - d0))) =
                algebraMap ℂ (Mer z₀) (Complex.exp ((v.2.1 - d0 : ℚ) : ℂ)) := by
              rw [ρM_eq (mer _ (good_exp_cst z₀ _)),
                Mer.algebraMap_eq, mk_eq_mk]
              exact Eventually.of_forall fun _ ↦ by simp [fv]
            rw [hc]
            exact IntermediateField.subset_adjoin ℂ U (Or.inl ((DS S₁).algebraMap_mem _))
          · rw [hself, List.mem_singleton] at hu_mk
            rw [hu_mk]
            have hga := good_of_node _ hg_orig (.exp a) ha_mem_root
            have hmk_eq : ρM z₀ ov0 (mkExpU (v.2.1 - d0) (v.2.2 - km)) =
                ρM z₀ ov0 (.exp a) * ((expPolyM z₀ p₀) ^ n)⁻¹ := by
              have hinv_exp : (expPolyM z₀ (C (d0 : ℂ) + C (km : ℂ) * X))⁻¹ =
                  expPolyM z₀ (C (-(d0 : ℂ)) + C (-(km : ℂ)) * X) := by
                rw [expPolyM, expPolyM, mk_inv, mk_eq_mk]
                exact Eventually.of_forall fun z ↦ by
                  simp [← Complex.exp_neg]; ring_nf
              rw [ρM_mkExpU_eq_expPolyM, ρM_eq (mer _ hga), hp₀_pow, hinv_exp,
                expPolyM, expPolyM, mk_mul, mk_eq_mk]
              refine Eventually.of_forall fun z ↦ ?_
              simp only [Pi.mul_apply, fv, Option.getD_none, hfv_a z, Polynomial.eval_add,
                Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← Complex.exp_add]
              congr 1; push_cast; ring
            rw [hmk_eq]
            exact mul_mem
              (IntermediateField.subset_adjoin ℂ U
                (Or.inl (subset_DS S₁ (Set.mem_insert_of_mem _ ⟨.exp a, ha_mem_root, rfl⟩))))
              (inv_mem (pow_mem hp₀_U n))
        · -- `u = R'`
          have hR'_eq : ρM z₀ ov0 R' = (expPolyM z₀ p₀)⁻¹ * ρM z₀ ov0 (.root n s) := by
            have hinv_p₀ : (expPolyM z₀ p₀)⁻¹ =
                expPolyM z₀ (C (-((d0 / (n : ℚ) : ℚ) : ℂ)) + C (-((km / (n : ℚ) : ℚ) : ℂ)) * X) := by
              rw [expPolyM, expPolyM, mk_inv, mk_eq_mk]
              exact Eventually.of_forall fun z ↦ by
                simp [p₀, ← Complex.exp_neg]; ring_nf
            rw [ρM_eq (mer _ hg_re.2), hinv_p₀, expPolyM, ρM_eq (mer _ hg_orig),
              mk_mul, mk_eq_mk]
            filter_upwards [hfv_nhds.filter_mono nhdsWithin_le_nhds] with z hz
            simp only [Pi.mul_apply]
            rw [← hz, hre_eq]
            simp only [fv, Pi.mul_apply, fv_mkExpU, E₀, R', Polynomial.eval_add,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← mul_assoc,
              ← Complex.exp_add]
            have h0 : (-((d0 / (n : ℚ) : ℚ) : ℂ) + -((km / (n : ℚ) : ℚ) : ℂ) * z) +
                (((d0 / (n : ℚ) : ℚ) : ℂ) + ((km / (n : ℚ) : ℚ) : ℂ) * z) = 0 := by ring
            rw [h0, Complex.exp_zero, one_mul]
          rw [hR'_eq]
          exact mul_mem (inv_mem hp₀_U)
            (IntermediateField.subset_adjoin ℂ U (Or.inl (subset_DS S₁
              (Set.mem_insert_of_mem _
                ⟨.root n s, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩))))
      exact ⟨h₁, h₂, h₃⟩

/-- **`a169RootExpText`, proved in the germ model**: at any real point `t₀` where `rootExpU e` is
`Good`, `∫ e` is elementary in the germ field of `e` iff `∫ (rootExpU e)` is elementary in the
germ field of `rootExpU e`. -/
theorem hei_rootExpU (e : UE) (t₀ : ℝ) (hg : Good (t₀ : ℂ) ov0 (rootExpU e)) :
    HasElementaryIntegral (gR (t₀ : ℂ) ov0 e) ↔
      HasElementaryIntegral (gR (t₀ : ℂ) ov0 (rootExpU e)) := by
  set z₀ : ℂ := (t₀ : ℂ)
  obtain ⟨hg_e, hfv⟩ := fv_rootExpU_nhds t₀ e hg
  obtain ⟨h₁, hps, h₂⟩ := rootExp_steps t₀ e hg
  have hx₁ : xM z₀ ∈ DS (T z₀ ov0 e) := subset_DS _ (Set.mem_insert _ _)
  have hT₁ : ∀ t ∈ T z₀ ov0 e, t ∈ DS (T z₀ ov0 (rootExpU e)) := by
    rintro t (rfl | ⟨s, hs, rfl⟩)
    · exact subset_DS _ (Set.mem_insert _ _)
    · exact h₁ s hs
  have hT₂ : ∀ t ∈ T z₀ ov0 (rootExpU e), t ∈ IntermediateField.adjoin ℂ
      ((DS (T z₀ ov0 e) : Set (Mer z₀)) ∪
        {w | ∃ p ∈ rootExpPolys e, w = expPolyM z₀ p}) := by
    rintro t (rfl | ⟨u, hu, rfl⟩)
    · exact IntermediateField.subset_adjoin ℂ _ (Or.inl hx₁)
    · exact h₂ u hu
  refine hei_DS_of_expPolySteps (rootExpPolys e) hx₁ hT₁ hps hT₂
    (gR z₀ ov0 e) (gR z₀ ov0 (rootExpU e)) ?_
  rw [gR_coe e hg_e, gR_coe (rootExpU e) hg, mk_eq_mk]
  exact hfv.symm.filter_mono nhdsWithin_le_nhds

/-! ### 3. `expAsinhU` (`a162ExpAsinhText`: `exp(k asinh L) = (L + √(1 + L²))^k`) -/

/-- `w + (1 + w²)^{1/2} ≠ 0` at every complex number `w`. -/
lemma add_sqrt_one_add_sq_ne_zero (w : ℂ) :
    w + (1 + w ^ 2) ^ ((2 : ℂ)⁻¹) ≠ 0 := by
  intro h0
  have h1 : (1 + w ^ 2) ^ ((2 : ℂ)⁻¹) = -w := eq_neg_of_add_eq_zero_right h0
  have h2 : ((1 + w ^ 2) ^ ((2 : ℂ)⁻¹)) ^ (2 : ℕ) = (-w) ^ (2 : ℕ) := congrArg (· ^ 2) h1
  rw [← Complex.cpow_nat_mul] at h2
  have h3 : ((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
  rw [h3, Complex.cpow_one, neg_sq] at h2
  exact one_ne_zero (by linear_combination h2)

/-- `a ^ k` in `UE` (the mirror of `PE.npow`). -/
def npowU (a : UE) : ℕ → UE
  | 0 => .cst 1
  | 1 => a
  | k + 2 => .mul (npowU a (k + 1)) a

/-- `a ^ k` (`k : ℤ`) in `UE` (the mirror of `PE.npow` / `.inv (npow ...)`). -/
def zpowU (a : UE) (k : ℤ) : UE :=
  if 0 ≤ k then npowU a k.toNat else .inv (npowU a (-k).toNat)

lemma fv_npowU (a : UE) : ∀ (k : ℕ) (z : ℂ), fv ov0 (npowU a k) z = fv ov0 a z ^ k
  | 0, _ => by simp [npowU, fv]
  | 1, _ => by simp [npowU]
  | k + 2, z => by
    simp only [npowU, fv, Pi.mul_apply, fv_npowU a (k + 1) z, pow_succ]

lemma fv_zpowU (a : UE) (k : ℤ) (z : ℂ) : fv ov0 (zpowU a k) z = fv ov0 a z ^ k := by
  unfold zpowU
  split_ifs with hk
  · rw [fv_npowU, ← zpow_natCast, Int.toNat_of_nonneg hk]
  · have hneg : 0 ≤ -k := by omega
    simp only [fv, Pi.inv_apply, fv_npowU, ← zpow_natCast, Int.toNat_of_nonneg hneg, zpow_neg,
      inv_inv]

lemma nodes_npowU_sub (a : UE) : ∀ (k : ℕ) {u : UE}, u ∈ (npowU a k).nodes → u ∈ a.nodes
  | 0, _, hu => by simp [npowU, UE.nodes] at hu
  | 1, _, hu => hu
  | k + 2, _, hu => by
    simp only [npowU, UE.nodes, List.mem_append] at hu
    exact hu.elim (nodes_npowU_sub a (k + 1)) id

lemma nodes_zpowU_sub (a : UE) (k : ℤ) {u : UE} (hu : u ∈ (zpowU a k).nodes) : u ∈ a.nodes := by
  unfold zpowU at hu
  split_ifs at hu with hk
  · exact nodes_npowU_sub a k.toNat hu
  · exact nodes_npowU_sub a (-k).toNat hu

lemma good_npowU {z₀ : ℂ} {a : UE} (ha : Good z₀ ov0 a) : ∀ k : ℕ, Good z₀ ov0 (npowU a k)
  | 0 => trivial
  | 1 => ha
  | k + 2 => ⟨good_npowU ha (k + 1), ha⟩

lemma good_zpowU {z₀ : ℂ} {a : UE} (ha : Good z₀ ov0 a) (k : ℤ) : Good z₀ ov0 (zpowU a k) := by
  unfold zpowU
  split_ifs
  · exact good_npowU ha _
  · exact good_npowU ha _

/-- A rational constant read from `UE` via `LW.polyQ`. -/
def constQ (a : UE) : Option ℚ := do
  let p ← LW.polyQ a
  if LW.isC p then some (p.headD 0) else none

lemma constQ_spec {a : UE} {c : ℚ} (h : constQ a = some c) :
    a.nodes = [] ∧ ∀ z : ℂ, fv ov0 a z = (c : ℂ) := by
  unfold constQ at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  exact ⟨polyQ_nodes a p hp, fun z ↦ by rw [LW.fv_poly ov0 a p hp z, LW.isC_P hc z]⟩

/-- Integer multiple `k · target` read from an exponent `a` (`target`, `-u`, `u + v`, `c * u` or
`u * c` with rational `c` such that `c * k` is an integer). -/
def intMulOf (target : UE) : UE → Option ℤ
  | .neg u =>
    if UE.neg u = target then some 1 else (intMulOf target u).map (- ·)
  | .add u v =>
    if UE.add u v = target then some 1
    else do
      let k₁ ← intMulOf target u
      let k₂ ← intMulOf target v
      pure (k₁ + k₂)
  | .mul u v =>
    if UE.mul u v = target then some 1
    else
      match constQ u, intMulOf target v with
      | some c, some k =>
        let r : ℚ := c * (k : ℚ)
        if r.den = 1 then some r.num else none
      | _, _ =>
        match intMulOf target u, constQ v with
        | some k, some c =>
          let r : ℚ := (k : ℚ) * c
          if r.den = 1 then some r.num else none
        | _, _ => none
  | e => if e = target then some 1 else none

private lemma intMulOf_def (target e : UE) :
    intMulOf target e =
      if e = target then some 1
      else match e with
        | .neg u => (intMulOf target u).map (- ·)
        | .add u v => do
          let k₁ ← intMulOf target u
          let k₂ ← intMulOf target v
          pure (k₁ + k₂)
        | .mul u v =>
          match constQ u, intMulOf target v with
          | some c, some k =>
            let r : ℚ := c * (k : ℚ)
            if r.den = 1 then some r.num else none
          | _, _ =>
            match intMulOf target u, constQ v with
            | some k, some c =>
              let r : ℚ := (k : ℚ) * c
              if r.den = 1 then some r.num else none
            | _, _ => none
        | _ => none := by
  cases e <;> rfl

private lemma rat_num_eq_of_den_one {r : ℚ} (h : r.den = 1) : ((r.num : ℤ) : ℚ) = r := by
  have := Rat.mul_den_eq_num r
  rw [h, Nat.cast_one, mul_one] at this
  exact this.symm

lemma intMulOf_spec (target : UE) :
    ∀ (a : UE) (k : ℤ), intMulOf target a = some k →
      (∀ s ∈ a.nodes, s ∈ target.nodes) ∧
      ∀ z : ℂ, fv ov0 a z = (k : ℂ) * fv ov0 target z := by
  intro a
  induction a with
  | x | cst _ | inv _ | root _ _ | exp _ | log _ | atan _ =>
    intro k h
    rw [intMulOf_def] at h
    split_ifs at h with heq
    obtain rfl := Option.some.inj h; subst heq; exact ⟨fun _ hs ↦ hs, fun _ ↦ by simp⟩
  | neg u ih =>
    intro k h
    rw [intMulOf_def] at h
    split_ifs at h with heq
    · obtain rfl := Option.some.inj h; subst heq; exact ⟨fun _ hs ↦ hs, fun _ ↦ by simp⟩
    · dsimp only at h
      obtain ⟨k₁, hk₁, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hn, hf⟩ := ih k₁ hk₁
      exact ⟨hn, fun z ↦ by simp [fv, hf z]⟩
  | add u v ihu ihv =>
    intro k h
    rw [intMulOf_def] at h
    split_ifs at h with heq
    · obtain rfl := Option.some.inj h; subst heq; exact ⟨fun _ hs ↦ hs, fun _ ↦ by simp⟩
    · dsimp only at h
      obtain ⟨k₁, hk₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k₂, hk₂, h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      obtain ⟨hnu, hfu⟩ := ihu k₁ hk₁
      obtain ⟨hnv, hfv⟩ := ihv k₂ hk₂
      refine ⟨fun s hs ↦ (List.mem_append.mp hs).elim (hnu s) (hnv s), fun z ↦ ?_⟩
      simp only [fv, Pi.add_apply, hfu z, hfv z]; push_cast; ring
  | mul u v ihu ihv =>
    intro k h
    rw [intMulOf_def] at h
    split_ifs at h with heq
    · obtain rfl := Option.some.inj h; subst heq; exact ⟨fun _ hs ↦ hs, fun _ ↦ by simp⟩
    · dsimp only at h
      cases hcu : constQ u with
      | some c =>
        rw [hcu] at h
        cases hkv : intMulOf target v with
        | some kv =>
          rw [hkv] at h
          dsimp only at h
          split_ifs at h with hden
          obtain rfl := Option.some.inj h
          obtain ⟨hnu, hfu⟩ := constQ_spec hcu
          obtain ⟨hnv, hfv⟩ := ihv kv hkv
          refine ⟨fun s hs ↦ ?_, fun z ↦ ?_⟩
          · rw [UE.nodes, hnu, List.nil_append] at hs; exact hnv s hs
          · simp only [fv, Pi.mul_apply, hfu z, hfv z]
            have hr : (((c * (kv : ℚ)).num : ℤ) : ℚ) = c * (kv : ℚ) :=
              rat_num_eq_of_den_one hden
            have hrC : (((c * (kv : ℚ)).num : ℤ) : ℂ) = (c : ℂ) * (kv : ℂ) := by
              exact_mod_cast hr
            rw [hrC, mul_assoc]
        | none =>
          rw [hkv] at h
          cases hku : intMulOf target u with
          | none => rw [hku] at h; simp at h
          | some ku =>
            rw [hku] at h
            cases hcv : constQ v with
            | none => rw [hcv] at h; simp at h
            | some cv =>
              rw [hcv] at h; dsimp only at h
              split_ifs at h with hden
              obtain rfl := Option.some.inj h
              obtain ⟨hnu, hfu⟩ := ihu ku hku
              obtain ⟨hnv, hfv⟩ := constQ_spec hcv
              refine ⟨fun s hs ↦ ?_, fun z ↦ ?_⟩
              · rw [UE.nodes, hnv, List.append_nil] at hs; exact hnu s hs
              · simp only [fv, Pi.mul_apply, hfu z, hfv z]
                have hr : ((((ku : ℚ) * cv).num : ℤ) : ℚ) = (ku : ℚ) * cv :=
                  rat_num_eq_of_den_one hden
                have hrC : ((((ku : ℚ) * cv).num : ℤ) : ℂ) = (ku : ℂ) * (cv : ℂ) := by
                  exact_mod_cast hr
                rw [hrC]; ring
      | none =>
        rw [hcu] at h
        cases hku : intMulOf target u with
        | none => rw [hku] at h; simp at h
        | some ku =>
          rw [hku] at h
          cases hcv : constQ v with
          | none => rw [hcv] at h; simp at h
          | some cv =>
            rw [hcv] at h; dsimp only at h
            split_ifs at h with hden
            obtain rfl := Option.some.inj h
            obtain ⟨hnu, hfu⟩ := ihu ku hku
            obtain ⟨hnv, hfv⟩ := constQ_spec hcv
            refine ⟨fun s hs ↦ ?_, fun z ↦ ?_⟩
            · rw [UE.nodes, hnv, List.append_nil] at hs; exact hnu s hs
            · simp only [fv, Pi.mul_apply, hfu z, hfv z]
              have hr : ((((ku : ℚ) * cv).num : ℤ) : ℚ) = (ku : ℚ) * cv :=
                rat_num_eq_of_den_one hden
              have hrC : ((((ku : ℚ) * cv).num : ℤ) : ℂ) = (ku : ℂ) * (cv : ℂ) := by
                exact_mod_cast hr
              rw [hrC]; ring

/-- **a162's `exp(asinh L)` reading** on `UE`: replaces `exp(k · log(L + root(2, R)))` (`k : ℤ`)
by `(L + root(2, R))^k`. -/
def expAsinhU (L R : UE) : UE → UE
  | .exp a =>
    match intMulOf (.log (.add L (.root 2 R))) a with
    | some k => zpowU (.add L (.root 2 R)) k
    | none => .exp (expAsinhU L R a)
  | .add a b => .add (expAsinhU L R a) (expAsinhU L R b)
  | .mul a b => .mul (expAsinhU L R a) (expAsinhU L R b)
  | .neg a => .neg (expAsinhU L R a)
  | .inv a => .inv (expAsinhU L R a)
  | .log a => .log (expAsinhU L R a)
  | .root n a => .root n (expAsinhU L R a)
  | .atan a => .atan (expAsinhU L R a)
  | e => e

private lemma expAsinhU_eq_cst {L R : UE} :
    ∀ {e : UE} {c : ℚ}, expAsinhU L R e = .cst c →
      e = .cst c ∨ (c = 1 ∧ ∃ a, e = .exp a ∧ intMulOf (.log (.add L (.root 2 R))) a = some 0)
  | .x, _, h => by simp [expAsinhU] at h
  | .cst _, _, h => Or.inl (by simpa [expAsinhU] using h)
  | .add _ _, _, h => by simp [expAsinhU] at h
  | .mul _ _, _, h => by simp [expAsinhU] at h
  | .neg _, _, h => by simp [expAsinhU] at h
  | .inv _, _, h => by simp [expAsinhU] at h
  | .log _, _, h => by simp [expAsinhU] at h
  | .root _ _, _, h => by simp [expAsinhU] at h
  | .atan _, _, h => by simp [expAsinhU] at h
  | .exp a, c, h => by
    simp only [expAsinhU] at h
    cases hm : intMulOf (.log (.add L (.root 2 R))) a with
    | none => rw [hm] at h; simp at h
    | some k =>
      rw [hm] at h
      dsimp only at h
      unfold zpowU at h
      by_cases hk : 0 ≤ k
      · rw [if_pos hk] at h
        cases hkn : k.toNat with
        | zero =>
          have hk0 : k = 0 := by omega
          subst k
          simp only [hkn, npowU, UE.cst.injEq] at h
          exact Or.inr ⟨h.symm, a, rfl, hm⟩
        | succ m =>
          rw [hkn] at h
          cases m with
          | zero => simp [npowU] at h
          | succ _ => simp [npowU] at h
      · rw [if_neg hk] at h; simp at h

theorem fv_expAsinhU {L R : UE} (hR : ∀ z : ℂ, fv ov0 R z = 1 + fv ov0 L z ^ 2) :
    ∀ (e : UE) (z : ℂ), fv ov0 (expAsinhU L R e) z = fv ov0 e z
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, z => by
    simp only [expAsinhU, fv, Pi.add_apply, fv_expAsinhU hR a z, fv_expAsinhU hR b z]
  | .mul a b, z => by
    simp only [expAsinhU, fv, Pi.mul_apply, fv_expAsinhU hR a z, fv_expAsinhU hR b z]
  | .neg a, z => by simp only [expAsinhU, fv, Pi.neg_apply, fv_expAsinhU hR a z]
  | .inv a, z => by simp only [expAsinhU, fv, Pi.inv_apply, fv_expAsinhU hR a z]
  | .log a, z => by simp only [expAsinhU, fv, fv_expAsinhU hR a z]
  | .root n a, z => by simp only [expAsinhU, fv, fv_expAsinhU hR a z]
  | .atan a, z => by simp only [expAsinhU, fv, fv_expAsinhU hR a z]
  | .exp a, z => by
    simp only [expAsinhU]
    cases hm : intMulOf (.log (.add L (.root 2 R))) a with
    | none => simp only [fv, Option.getD_none, fv_expAsinhU hR a z]
    | some k =>
      obtain ⟨_, hfa⟩ := intMulOf_spec _ a k hm
      rw [fv_zpowU]
      simp only [fv, Pi.add_apply, Option.getD_none, hfa z]
      have hnz : fv ov0 L z + fv ov0 R z ^ (((2 : ℕ) : ℂ)⁻¹) ≠ 0 := by
        rw [hR z]; simpa using add_sqrt_one_add_sq_ne_zero (fv ov0 L z)
      rw [Complex.exp_int_mul, Complex.exp_log hnz]

private lemma good_of_expAsinhU {z₀ : ℂ} {L R : UE} (hLn : L.nodes = []) (hRn : R.nodes = [])
    (hR : ∀ z : ℂ, fv ov0 R z = 1 + fv ov0 L z ^ 2)
    (hAg : Good z₀ ov0 (.log (.add L (.root 2 R)))) :
    ∀ e : UE, Good z₀ ov0 (expAsinhU L R e) → Good z₀ ov0 e
  | .x, _ => trivial
  | .cst _, _ => trivial
  | .add a b, hg => ⟨good_of_expAsinhU hLn hRn hR hAg a hg.1,
      good_of_expAsinhU hLn hRn hR hAg b hg.2⟩
  | .mul a b, hg => ⟨good_of_expAsinhU hLn hRn hR hAg a hg.1,
      good_of_expAsinhU hLn hRn hR hAg b hg.2⟩
  | .neg a, hg => good_of_expAsinhU hLn hRn hR hAg a hg
  | .inv a, hg => good_of_expAsinhU hLn hRn hR hAg a hg
  | .atan a, hg => by
    have hfv : fv ov0 (expAsinhU L R a) = fv ov0 a := funext (fv_expAsinhU hR a)
    refine ⟨good_of_expAsinhU hLn hRn hR hAg a hg.1, ?_, ?_⟩
    · simpa only [← hfv] using hg.2.1
    · simpa only [← fv_expAsinhU hR a z₀] using hg.2.2
  | .log a, hg => by
    have hfv : fv ov0 (expAsinhU L R a) = fv ov0 a := funext (fv_expAsinhU hR a)
    refine ⟨good_of_expAsinhU hLn hRn hR hAg a hg.1, ?_⟩
    rcases hg.2 with ⟨han, hsl⟩ | ⟨c, hc0, hcst⟩
    · exact Or.inl ⟨by simpa only [← hfv] using han,
        by simpa only [← fv_expAsinhU hR a z₀] using hsl⟩
    · rcases expAsinhU_eq_cst hcst with rfl | ⟨rfl, b, rfl, hb0⟩
      · exact Or.inr ⟨c, hc0, rfl⟩
      · obtain ⟨_, hfb⟩ := intMulOf_spec _ b 0 hb0
        have hf1 : fv ov0 (.exp b) = fun _ ↦ (1 : ℂ) := by
          funext z; simp [fv, Option.getD_none, hfb z]
        refine Or.inl ⟨by rw [hf1]; exact analyticAt_const, ?_⟩
        rw [hf1]; exact Complex.one_mem_slitPlane
  | .root n a, hg => by
    have hfv : fv ov0 (expAsinhU L R a) = fv ov0 a := funext (fv_expAsinhU hR a)
    refine ⟨good_of_expAsinhU hLn hRn hR hAg a hg.1, hg.2.1, ?_⟩
    rcases hg.2.2 with ⟨han, hsl⟩ | ⟨c, hcst⟩
    · exact Or.inl ⟨by simpa only [← hfv] using han,
        by simpa only [← fv_expAsinhU hR a z₀] using hsl⟩
    · rcases expAsinhU_eq_cst hcst with rfl | ⟨rfl, b, rfl, hb0⟩
      · exact Or.inr ⟨c, rfl⟩
      · obtain ⟨_, hfb⟩ := intMulOf_spec _ b 0 hb0
        have hf1 : fv ov0 (.exp b) = fun _ ↦ (1 : ℂ) := by
          funext z; simp [fv, Option.getD_none, hfb z]
        refine Or.inl ⟨by rw [hf1]; exact analyticAt_const, ?_⟩
        rw [hf1]; exact Complex.one_mem_slitPlane
  | .exp a, hg => by
    simp only [expAsinhU] at hg
    cases hm : intMulOf (.log (.add L (.root 2 R))) a with
    | none =>
      rw [hm] at hg
      have hfv : fv ov0 (expAsinhU L R a) = fv ov0 a := funext (fv_expAsinhU hR a)
      exact ⟨good_of_expAsinhU hLn hRn hR hAg a hg.1, fun _ hc ↦ absurd hc (by simp),
        fun _ ↦ by rw [← hfv]; exact hg.2.2 rfl⟩
    | some k =>
      obtain ⟨hna, hfa⟩ := intMulOf_spec _ a k hm
      have hga : Good z₀ ov0 a := by
        refine LW.good_of_nodes a fun s hs ↦ ?_
        have hsA := hna s hs
        simp [UE.nodes, hLn, hRn] at hsA
        rcases hsA with rfl | rfl
        · exact hAg.1.2
        · exact hAg
      have hanA : AnalyticAt ℂ (fv ov0 (.log (.add L (.root 2 R)))) z₀ := by
        rcases hAg.2 with ⟨han, hsl⟩ | ⟨_, _, hcst⟩
        · exact han.clog hsl
        · simp at hcst
      have hana : AnalyticAt ℂ (fv ov0 a) z₀ := by
        rw [funext hfa]; exact analyticAt_const.mul hanA
      exact ⟨hga, fun _ hc ↦ absurd hc (by simp), fun _ ↦ hana⟩

/-- Check for `R = 1 + L²` as polynomials without nodes (`LW.polyQ`). -/
def asinhRadOK (L R : UE) : Bool :=
  match LW.polyQ L, LW.polyQ R with
  | some pL, some pR =>
    decide (CPoly.trim pR = CPoly.trim (CPoly.add [1] (CPoly.mul pL pL)))
  | _, _ => false

lemma asinhRadOK_spec {L R : UE} (h : asinhRadOK L R = true) :
    L.nodes = [] ∧ R.nodes = [] ∧ ∀ z : ℂ, fv ov0 R z = 1 + fv ov0 L z ^ 2 := by
  unfold asinhRadOK at h
  cases hpL : LW.polyQ L with
  | none => rw [hpL] at h; simp at h
  | some pL =>
    rw [hpL] at h
    cases hpR : LW.polyQ R with
    | none => rw [hpR] at h; simp at h
    | some pR =>
      rw [hpR] at h
      simp only [decide_eq_true_eq] at h
      refine ⟨polyQ_nodes L pL hpL, polyQ_nodes R pR hpR, fun z ↦ ?_⟩
      rw [LW.fv_poly ov0 R pR hpR z, LW.fv_poly ov0 L pL hpL z,
        ← P_trim' z pR, h, P_trim', P_add, P_mul, P_cst]
      push_cast; ring

/-- **`a162ExpAsinhText`, proved in the germ model**: when `asinhRadOK L R = true` (`R = 1 + L²`),
`asinh L = log(L + root(2, R))` is a node of both `e` and `expAsinhU L R e`, and
`Good z₀ ov0 (expAsinhU L R e)` holds, `DS (T z₀ ov0 e) = DS (T z₀ ov0 (expAsinhU L R e))` and
`HasElementaryIntegral (gR z₀ ov0 e) ↔ HasElementaryIntegral (gR z₀ ov0 (expAsinhU L R e))`. -/
theorem hei_expAsinhU {L R e : UE} (hOK : asinhRadOK L R = true)
    (hAe : UE.log (.add L (.root 2 R)) ∈ e.nodes)
    (hAq : UE.log (.add L (.root 2 R)) ∈ (expAsinhU L R e).nodes)
    (z₀ : ℂ) (hg : Good z₀ ov0 (expAsinhU L R e)) :
    HasElementaryIntegral (gR z₀ ov0 e) ↔
      HasElementaryIntegral (gR z₀ ov0 (expAsinhU L R e)) := by
  obtain ⟨hLn, hRn, hR⟩ := asinhRadOK_spec hOK
  set A : UE := .log (.add L (.root 2 R))
  set C_node : UE := .root 2 R
  have hAg : Good z₀ ov0 A := good_of_node _ hg A hAq
  have hg_e : Good z₀ ov0 e := good_of_expAsinhU hLn hRn hR hAg e hg
  have hCg : Good z₀ ov0 C_node := hAg.1.2
  have hC_in_q : C_node ∈ (expAsinhU L R e).nodes :=
    nodes_nodes _ A hAq C_node (by simp [A, C_node, UE.nodes])
  have hC_in_e : C_node ∈ e.nodes :=
    nodes_nodes _ A hAe C_node (by simp [A, C_node, UE.nodes])
  have hL_mem_q : UE.val (xM z₀) (ρM z₀ ov0) L ∈ DS (T z₀ ov0 (expAsinhU L R e)) := by
    refine UE.val_mem_of_nodes (xM z₀) (ρM z₀ ov0) _ (subset_DS _ (Set.mem_insert _ _)) L ?_
    simp [hLn]
  -- Mutual inclusion of node germs
  have hnodes : ∀ w : UE,
      (∀ s ∈ w.nodes, ρM z₀ ov0 s ∈ DS (T z₀ ov0 (expAsinhU L R e)) ∨
        ρM z₀ ov0 s ∈ DS (T z₀ ov0 (expAsinhU L R w))) ∧
      (∀ u ∈ (expAsinhU L R w).nodes, ρM z₀ ov0 u ∈ DS (T z₀ ov0 e) ∨
        ρM z₀ ov0 u ∈ DS (T z₀ ov0 w)) := by
    intro w
    induction w with
    | x => exact ⟨by simp [UE.nodes], by simp [expAsinhU, UE.nodes]⟩
    | cst _ => exact ⟨by simp [UE.nodes], by simp [expAsinhU, UE.nodes]⟩
    | neg a ih => exact ih
    | inv a ih => exact ih
    | add a b iha ihb =>
      refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact (iha.1 s hs).imp_right
            fun h ↦ DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') h
        · exact (ihb.1 s hs).imp_right
            fun h ↦ DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_right _ h') h
      · rcases List.mem_append.mp hu with hu | hu
        · exact (iha.2 u hu).imp_right
            fun h ↦ DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') h
        · exact (ihb.2 u hu).imp_right
            fun h ↦ DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_right _ h') h
    | mul a b iha ihb =>
      refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact (iha.1 s hs).imp_right
            fun h ↦ DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') h
        · exact (ihb.1 s hs).imp_right
            fun h ↦ DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_right _ h') h
      · rcases List.mem_append.mp hu with hu | hu
        · exact (iha.2 u hu).imp_right
            fun h ↦ DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') h
        · exact (ihb.2 u hu).imp_right
            fun h ↦ DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_right _ h') h
    | log a ih =>
      refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact (ih.1 s hs).imp_right
            fun h ↦ DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') h
        · rw [List.mem_singleton.mp hs, ← ρM_congr_fun (fv_expAsinhU hR (.log a))]
          exact Or.inr (subset_DS _ (Set.mem_insert_of_mem _
            ⟨.log (expAsinhU L R a), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩))
      · rcases List.mem_append.mp hu with hu | hu
        · exact (ih.2 u hu).imp_right
            fun h ↦ DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') h
        · right
          rw [List.mem_singleton.mp hu]
          change ρM z₀ ov0 (expAsinhU L R (.log a)) ∈ _
          rw [ρM_congr_fun (fv_expAsinhU hR (.log a))]
          exact subset_DS _ (Set.mem_insert_of_mem _
            ⟨.log a, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
    | root n a ih =>
      refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact (ih.1 s hs).imp_right
            fun h ↦ DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') h
        · rw [List.mem_singleton.mp hs, ← ρM_congr_fun (fv_expAsinhU hR (.root n a))]
          exact Or.inr (subset_DS _ (Set.mem_insert_of_mem _
            ⟨.root n (expAsinhU L R a), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩))
      · rcases List.mem_append.mp hu with hu | hu
        · exact (ih.2 u hu).imp_right
            fun h ↦ DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') h
        · right
          rw [List.mem_singleton.mp hu]
          change ρM z₀ ov0 (expAsinhU L R (.root n a)) ∈ _
          rw [ρM_congr_fun (fv_expAsinhU hR (.root n a))]
          exact subset_DS _ (Set.mem_insert_of_mem _
            ⟨.root n a, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
    | atan a ih =>
      refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact (ih.1 s hs).imp_right
            fun h ↦ DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') h
        · rw [List.mem_singleton.mp hs, ← ρM_congr_fun (fv_expAsinhU hR (.atan a))]
          exact Or.inr (subset_DS _ (Set.mem_insert_of_mem _
            ⟨.atan (expAsinhU L R a), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩))
      · rcases List.mem_append.mp hu with hu | hu
        · exact (ih.2 u hu).imp_right
            fun h ↦ DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') h
        · right
          rw [List.mem_singleton.mp hu]
          change ρM z₀ ov0 (expAsinhU L R (.atan a)) ∈ _
          rw [ρM_congr_fun (fv_expAsinhU hR (.atan a))]
          exact subset_DS _ (Set.mem_insert_of_mem _
            ⟨.atan a, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
    | exp a ih =>
      cases hm : intMulOf A a with
      | none =>
        have hexp : expAsinhU L R (.exp a) = .exp (expAsinhU L R a) := by
          simp [expAsinhU, hm, A]
        refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
        · rcases List.mem_append.mp hs with hs | hs
          · exact (ih.1 s hs).imp_right fun h ↦ by
              rw [hexp]; exact DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') h
          · rw [List.mem_singleton.mp hs, ← ρM_congr_fun (fv_expAsinhU hR (.exp a)), hexp]
            exact Or.inr (subset_DS _ (Set.mem_insert_of_mem _
              ⟨.exp (expAsinhU L R a), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩))
        · rw [hexp] at hu
          rcases List.mem_append.mp hu with hu | hu
          · exact (ih.2 u hu).imp_right
              fun h ↦ DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') h
          · rw [List.mem_singleton.mp hu, ← hexp, ρM_congr_fun (fv_expAsinhU hR (.exp a))]
            exact Or.inr (subset_DS _ (Set.mem_insert_of_mem _
              ⟨.exp a, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩))
      | some k =>
        have hexp : expAsinhU L R (.exp a) = zpowU (.add L C_node) k := by
          simp [expAsinhU, hm, A, C_node]
        obtain ⟨hna, hfa⟩ := intMulOf_spec A a k hm
        refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
        · rcases List.mem_append.mp hs with hs | hs
          · have hsA := hna s hs
            simp [A, C_node, UE.nodes, hLn, hRn] at hsA
            rcases hsA with rfl | rfl
            · exact Or.inl (subset_DS _ (Set.mem_insert_of_mem _ ⟨C_node, hC_in_q, rfl⟩))
            · exact Or.inl (subset_DS _ (Set.mem_insert_of_mem _ ⟨A, hAq, rfl⟩))
          · rw [List.mem_singleton.mp hs]
            -- `ρM (.exp a) = (val L + ρM C_node) ^ k`
            have hgL : Good z₀ ov0 L := LW.good_of_nodes L (by simp [hLn])
            have hfv_ea : ∀ z : ℂ, fv ov0 (.exp a) z = (fv ov0 L z + fv ov0 C_node z) ^ k := by
              intro z
              have := fv_expAsinhU hR (.exp a) z
              rw [hexp, fv_zpowU] at this
              simpa [fv, C_node] using this.symm
            have hmer_ea : MeromorphicAt (fv ov0 (.exp a)) z₀ := by
              rw [funext hfv_ea]
              exact ((mer L hgL).add (mer C_node hCg)).zpow k
            have hgerm_ea : ρM z₀ ov0 (.exp a) =
                (UE.val (xM z₀) (ρM z₀ ov0) L + ρM z₀ ov0 C_node) ^ k := by
              rw [ρM_eq hmer_ea, val_M L hgL, ρM_eq (mer C_node hCg), mk_add, mk_zpow_eq, mk_eq_mk]
              exact Eventually.of_forall hfv_ea
            rw [hgerm_ea]
            exact Or.inl (zpow_mem ((DS _).add_mem hL_mem_q
              (subset_DS _ (Set.mem_insert_of_mem _ ⟨C_node, hC_in_q, rfl⟩))) k)
        · rw [hexp] at hu
          have hu_sub := nodes_zpowU_sub (.add L C_node) k hu
          simp only [C_node, UE.nodes, hLn, hRn, List.nil_append, List.mem_singleton] at hu_sub
          rw [hu_sub]
          exact Or.inl (subset_DS _ (Set.mem_insert_of_mem _ ⟨C_node, hC_in_e, rfl⟩))
  have hDS : DS (T z₀ ov0 e) = DS (T z₀ ov0 (expAsinhU L R e)) := by
    refine DS_eq_of_mem ?_ ?_
    · rintro t (rfl | ⟨s, hs, rfl⟩)
      · exact subset_DS _ (Set.mem_insert _ _)
      · exact ((hnodes e).1 s hs).elim id id
    · rintro t (rfl | ⟨u, hu, rfl⟩)
      · exact subset_DS _ (Set.mem_insert _ _)
      · exact ((hnodes e).2 u hu).elim id id
  refine hei_congr_DS hDS (gR z₀ ov0 e) (gR z₀ ov0 (expAsinhU L R e)) ?_
  rw [gR_coe e hg_e, gR_coe (expAsinhU L R e) hg, mk_eq_mk]
  exact Eventually.of_forall fun z ↦ (fv_expAsinhU hR e z).symm

/-! ### 4. `expAffU` (`a162ExpConstText`: `exp(k x + c) = exp(c) exp(x/m)^{k m}`) -/

/-- The base exponential `T = exp(x/m)` (`exp x` when `m = 1`). -/
def baseExpU (m : ℕ) : UE :=
  if m = 1 then .exp .x else .exp (.mul (.cst (1 / (m : ℚ))) .x)

/-- **a162's affine-exponential reading** on `UE` (the mirror of `PE.a162ExpRead m`). -/
def expAffU (m : ℕ) : UE → Option UE
  | .x => some .x
  | .cst q => some (.cst q)
  | .add a b => do pure (.add (← expAffU m a) (← expAffU m b))
  | .mul a b => do pure (.mul (← expAffU m a) (← expAffU m b))
  | .neg a => do pure (.neg (← expAffU m a))
  | .inv a => do pure (.inv (← expAffU m a))
  | .root n a => do pure (.root n (← expAffU m a))
  | .log a => do pure (.log (← expAffU m a))
  | .atan a => do pure (.atan (← expAffU m a))
  | .exp a => do
    let (c, k) ← affQ a
    if k = 0 then pure (.exp (.cst c))
    else
      let j : ℚ := k * (m : ℚ)
      if j.den ≠ 1 then none
      else
        let T := baseExpU m
        let Tj := zpowU T j.num
        pure (if c = 0 then Tj else .mul (.exp (.cst c)) Tj)

lemma fv_baseExpU (m : ℕ) (z : ℂ) :
    fv ov0 (baseExpU m) z = Complex.exp (z / (m : ℂ)) := by
  unfold baseExpU
  split_ifs with hm1
  · subst hm1; simp [fv]
  · simp [fv, div_eq_inv_mul]

lemma good_baseExpU (z₀ : ℂ) (m : ℕ) : Good z₀ ov0 (baseExpU m) := by
  unfold baseExpU
  split_ifs
  · exact ⟨trivial, fun _ hc ↦ absurd hc (by simp), fun _ ↦ analyticAt_id⟩
  · exact ⟨⟨trivial, trivial⟩, fun _ hc ↦ absurd hc (by simp),
      fun _ ↦ analyticAt_const.mul analyticAt_id⟩

lemma nodes_baseExpU (m : ℕ) : (baseExpU m).nodes = [baseExpU m] := by
  unfold baseExpU; split_ifs <;> rfl

theorem fv_expAffU {m : ℕ} (hm : m ≠ 0) :
    ∀ {e q : UE}, expAffU m e = some q → ∀ z : ℂ, fv ov0 q z = fv ov0 e z
  | .x, _, h, _ => by obtain rfl := Option.some.inj h; rfl
  | .cst _, _, h, _ => by obtain rfl := Option.some.inj h; rfl
  | .add a b, _, h, z => by
    dsimp only [expAffU] at h
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨qb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [fv, Pi.add_apply, fv_expAffU hm ha z, fv_expAffU hm hb z]
  | .mul a b, _, h, z => by
    dsimp only [expAffU] at h
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨qb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [fv, Pi.mul_apply, fv_expAffU hm ha z, fv_expAffU hm hb z]
  | .neg a, _, h, z => by
    dsimp only [expAffU] at h
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [fv, Pi.neg_apply, fv_expAffU hm ha z]
  | .inv a, _, h, z => by
    dsimp only [expAffU] at h
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [fv, Pi.inv_apply, fv_expAffU hm ha z]
  | .root n a, _, h, z => by
    dsimp only [expAffU] at h
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [fv, fv_expAffU hm ha z]
  | .log a, _, h, z => by
    dsimp only [expAffU] at h
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [fv, fv_expAffU hm ha z]
  | .atan a, _, h, z => by
    dsimp only [expAffU] at h
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [fv, fv_expAffU hm ha z]
  | .exp a, qv, h, z => by
    dsimp only [expAffU] at h
    obtain ⟨⟨c, k⟩, haff, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hfa⟩ := affQ_spec haff
    dsimp only at h
    by_cases hk0 : k = 0
    · rw [if_pos hk0] at h
      rw [← Option.some.inj h]
      simp [fv, Option.getD_none, hfa z, hk0]
    · rw [if_neg hk0] at h
      by_cases hjden : (k * (m : ℚ)).den ≠ 1
      · rw [if_pos hjden] at h; simp at h
      · rw [if_neg hjden] at h
        rw [← Option.some.inj h]
        have hj_rat : (((k * (m : ℚ)).num : ℤ) : ℚ) = k * (m : ℚ) :=
          rat_num_eq_of_den_one (Decidable.of_not_not hjden)
        have hjC : (((k * (m : ℚ)).num : ℤ) : ℂ) * (z / (m : ℂ)) = (k : ℂ) * z := by
          have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
          have hjC' : (((k * (m : ℚ)).num : ℤ) : ℂ) = (k : ℂ) * (m : ℂ) := by exact_mod_cast hj_rat
          rw [hjC']; field_simp
        by_cases hc0 : c = 0
        · rw [if_pos hc0, fv_zpowU, fv_baseExpU, ← Complex.exp_int_mul, hjC]
          simp [fv, Option.getD_none, hfa z, hc0]
        · rw [if_neg hc0]
          simp only [fv, Pi.mul_apply, Option.getD_none, fv_zpowU, fv_baseExpU,
            ← Complex.exp_int_mul, hjC, ← Complex.exp_add, hfa z]

private lemma expAffU_eq_cst {m : ℕ} (hm : m ≠ 0) :
    ∀ {e q : UE} {c : ℚ}, expAffU m e = some q → q = .cst c → e = .cst c
  | .x, _, _, h, hq => by obtain rfl := Option.some.inj h; simp at hq
  | .cst _, _, _, h, hq => by obtain rfl := Option.some.inj h; exact hq
  | .add _ _, _, _, h, hq => by
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h; simp at hq
  | .mul _ _, _, _, h, hq => by
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h; simp at hq
  | .neg _, _, _, h, hq => by
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h; simp at hq
  | .inv _, _, _, h, hq => by
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h; simp at hq
  | .root _ _, _, _, h, hq => by
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h; simp at hq
  | .log _, _, _, h, hq => by
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h; simp at hq
  | .atan _, _, _, h, hq => by
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h; simp at hq
  | .exp a, qv, _, h, hq => by
    dsimp only [expAffU] at h
    obtain ⟨⟨c₀, k⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    by_cases hk0 : k = 0
    · rw [if_pos hk0] at h; rw [← Option.some.inj h] at hq; simp at hq
    · rw [if_neg hk0] at h
      by_cases hjden : (k * (m : ℚ)).den ≠ 1
      · rw [if_pos hjden] at h; simp at h
      · rw [if_neg hjden] at h
        rw [← Option.some.inj h] at hq
        by_cases hc0 : c₀ = 0
        · rw [if_pos hc0] at hq
          unfold zpowU at hq
          by_cases hj0 : 0 ≤ (k * (m : ℚ)).num
          · rw [if_pos hj0] at hq
            cases hjn : (k * (m : ℚ)).num.toNat with
            | zero =>
              have hnum0 : (k * (m : ℚ)).num = 0 := by omega
              have hj0' : k * (m : ℚ) = 0 := Rat.num_eq_zero.mp hnum0
              exact absurd hj0' (mul_ne_zero hk0 (Nat.cast_ne_zero.mpr hm))
            | succ r =>
              rw [hjn] at hq
              cases r with
              | zero =>
                simp only [npowU, baseExpU] at hq
                split_ifs at hq <;> simp at hq
              | succ _ => simp [npowU] at hq
          · rw [if_neg hj0] at hq; simp at hq
        · rw [if_neg hc0] at hq; simp at hq

private lemma good_of_expAffU {z₀ : ℂ} {m : ℕ} (hm : m ≠ 0) :
    ∀ {e q : UE}, expAffU m e = some q → Good z₀ ov0 q → Good z₀ ov0 e
  | .x, _, _, _ => trivial
  | .cst _, _, _, _ => trivial
  | .add _ _, _, h, hg => by
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨qb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact ⟨good_of_expAffU hm ha hg.1, good_of_expAffU hm hb hg.2⟩
  | .mul _ _, _, h, hg => by
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨qb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact ⟨good_of_expAffU hm ha hg.1, good_of_expAffU hm hb hg.2⟩
  | .neg a, _, h, hg => by
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    rw [← Option.some.inj h] at hg
    exact good_of_expAffU hm (e := a) ha hg
  | .inv a, _, h, hg => by
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    rw [← Option.some.inj h] at hg
    exact good_of_expAffU hm (e := a) ha hg
  | .atan a, _, h, hg => by
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    have hfv : fv ov0 qa = fv ov0 a := funext (fv_expAffU hm ha)
    exact ⟨good_of_expAffU hm ha hg.1, by rw [← hfv]; exact hg.2.1,
      by simpa only [← fv_expAffU hm ha z₀] using hg.2.2⟩
  | .log a, _, h, hg => by
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    have hfv : fv ov0 qa = fv ov0 a := funext (fv_expAffU hm ha)
    refine ⟨good_of_expAffU hm ha hg.1, ?_⟩
    rcases hg.2 with ⟨han, hsl⟩ | ⟨c, hc0, hcst⟩
    · exact Or.inl ⟨by rwa [← hfv], by rwa [← fv_expAffU hm ha z₀]⟩
    · exact Or.inr ⟨c, hc0, expAffU_eq_cst hm ha hcst⟩
  | .root n a, _, h, hg => by
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    have hfv : fv ov0 qa = fv ov0 a := funext (fv_expAffU hm ha)
    refine ⟨good_of_expAffU hm ha hg.1, hg.2.1, ?_⟩
    rcases hg.2.2 with ⟨han, hsl⟩ | ⟨c, hcst⟩
    · exact Or.inl ⟨by rwa [← hfv], by rwa [← fv_expAffU hm ha z₀]⟩
    · exact Or.inr ⟨c, expAffU_eq_cst hm ha hcst⟩
  | .exp a, _, h, _ => by
    dsimp only [expAffU] at h
    obtain ⟨⟨c, k⟩, haff, _⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨han, hfa⟩ := affQ_spec haff
    refine ⟨LW.good_of_nodes a (by simp [han]), fun _ hc ↦ absurd hc (by simp), fun _ ↦ ?_⟩
    rw [funext hfa]
    exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)

/-- **`a162ExpConstText`, proved in the germ model**: when `m ≠ 0`, `expAffU m e = some q`, and
`Good z₀ ov0 q` holds, `HasElementaryIntegral (gR z₀ ov0 e) ↔ HasElementaryIntegral (gR z₀ ov0 q)`.
-/
theorem hei_expAffU {m : ℕ} (hm : m ≠ 0) {e q : UE} (heq : expAffU m e = some q)
    (z₀ : ℂ) (hg : Good z₀ ov0 q) :
    HasElementaryIntegral (gR z₀ ov0 e) ↔ HasElementaryIntegral (gR z₀ ov0 q) := by
  have hg_e : Good z₀ ov0 e := good_of_expAffU hm heq hg
  -- Adjoin `baseExpU m` to `q` as `q' = .add q (.mul (.cst 0) (baseExpU m))` so `exp(z/m)` is
  -- unconditionally in the reading's germ field (`DS S_q ≤ DS S_{q'}` and `DS S_{q'}` is a single
  -- exponential step over `DS S_q` AND over `DS S_e`!).
  set pT : ℂ[X] := C ((m : ℂ)⁻¹) * X
  have hpT_eq : ρM z₀ ov0 (baseExpU m) = expPolyM z₀ pT := by
    rw [ρM_eq (mer _ (good_baseExpU z₀ m)), expPolyM, mk_eq_mk]
    exact Eventually.of_forall fun z ↦ by
      simp [fv_baseExpU, pT, div_eq_inv_mul]
  set S_top : Set (Mer z₀) := insert (expPolyM z₀ pT) (T z₀ ov0 q)
  have hpT_top : expPolyM z₀ pT ∈ DS S_top := subset_DS S_top (Set.mem_insert _ _)
  -- Step A: `HasElementaryIntegral` in `DF (T z₀ ov0 q)` iff in `DF S_top`
  have hq_top : ∀ t ∈ T z₀ ov0 q, t ∈ DS S_top := fun t ht ↦
    subset_DS S_top (Set.mem_insert_of_mem _ ht)
  have htop_q : ∀ t ∈ S_top, t ∈ IntermediateField.adjoin ℂ
      ((DS (T z₀ ov0 q) : Set (Mer z₀)) ∪ {w | ∃ p ∈ [pT], w = expPolyM z₀ p}) := by
    rintro t (rfl | ht)
    · exact IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨pT, List.mem_singleton_self _, rfl⟩)
    · exact IntermediateField.subset_adjoin ℂ _ (Or.inl (subset_DS _ ht))
  have hps_top : ∀ p ∈ [pT], expPolyM z₀ p ∈ DS S_top := by
    intro p hp; rw [List.mem_singleton.mp hp]; exact hpT_top
  -- Step B: `T z₀ ov0 e ⊆ DS S_top` and `S_top ⊆ adjoin ℂ (DS (T z₀ ov0 e) ∪ {expPolyM pT})`
  have hsteps : ∀ {w qw : UE}, expAffU m w = some qw →
      (∀ s ∈ w.nodes, ρM z₀ ov0 s ∈ DS (insert (expPolyM z₀ pT) (T z₀ ov0 qw))) ∧
      (∀ u ∈ qw.nodes, ρM z₀ ov0 u ∈ IntermediateField.adjoin ℂ
        ((DS (T z₀ ov0 w) : Set (Mer z₀)) ∪ {v | ∃ p ∈ [pT], v = expPolyM z₀ p})) := by
    intro w
    induction w with
    | x =>
      intro qw h; obtain rfl := Option.some.inj h
      exact ⟨by simp [UE.nodes], by simp [UE.nodes]⟩
    | cst _ =>
      intro qw h; obtain rfl := Option.some.inj h
      exact ⟨by simp [UE.nodes], by simp [UE.nodes]⟩
    | neg a ih =>
      intro qw h
      obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
      rw [← Option.some.inj h]
      obtain ⟨a1, a2⟩ := ih ha
      exact ⟨a1, a2⟩
    | inv a ih =>
      intro qw h
      obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
      rw [← Option.some.inj h]
      obtain ⟨a1, a2⟩ := ih ha
      exact ⟨a1, a2⟩
    | add a b iha ihb =>
      intro qw h
      obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨qb, hb, h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      obtain ⟨a1, a2⟩ := iha ha
      obtain ⟨b1, b2⟩ := ihb hb
      refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact DS_mono (Set.insert_subset_insert
            (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h')) (a1 s hs)
        · exact DS_mono (Set.insert_subset_insert
            (T_mono_nodes fun _ h' ↦ List.mem_append_right _ h')) (b1 s hs)
      · rcases List.mem_append.mp hu with hu | hu
        · refine IntermediateField.adjoin.mono ℂ _ _ ?_ (a2 u hu)
          rintro v (hv | hp)
          · exact Or.inl (DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') hv)
          · exact Or.inr hp
        · refine IntermediateField.adjoin.mono ℂ _ _ ?_ (b2 u hu)
          rintro v (hv | hp)
          · exact Or.inl (DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_right _ h') hv)
          · exact Or.inr hp
    | mul a b iha ihb =>
      intro qw h
      obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨qb, hb, h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      obtain ⟨a1, a2⟩ := iha ha
      obtain ⟨b1, b2⟩ := ihb hb
      refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact DS_mono (Set.insert_subset_insert
            (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h')) (a1 s hs)
        · exact DS_mono (Set.insert_subset_insert
            (T_mono_nodes fun _ h' ↦ List.mem_append_right _ h')) (b1 s hs)
      · rcases List.mem_append.mp hu with hu | hu
        · refine IntermediateField.adjoin.mono ℂ _ _ ?_ (a2 u hu)
          rintro v (hv | hp)
          · exact Or.inl (DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') hv)
          · exact Or.inr hp
        · refine IntermediateField.adjoin.mono ℂ _ _ ?_ (b2 u hu)
          rintro v (hv | hp)
          · exact Or.inl (DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_right _ h') hv)
          · exact Or.inr hp
    | root n a ih =>
      intro qw h
      obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      obtain ⟨a1, a2⟩ := ih ha
      have hfr : ρM z₀ ov0 (.root n qa) = ρM z₀ ov0 (.root n a) :=
        ρM_congr_fun fun z ↦ by simp [fv, fv_expAffU hm ha z]
      refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact DS_mono (Set.insert_subset_insert
            (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h')) (a1 s hs)
        · rw [List.mem_singleton.mp hs, ← hfr]
          exact subset_DS _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            ⟨.root n qa, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩))
      · rcases List.mem_append.mp hu with hu | hu
        · refine IntermediateField.adjoin.mono ℂ _ _ ?_ (a2 u hu)
          rintro v (hv | hp)
          · exact Or.inl (DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') hv)
          · exact Or.inr hp
        · rw [List.mem_singleton.mp hu, hfr]
          exact IntermediateField.subset_adjoin ℂ _ (Or.inl (subset_DS _
            (Set.mem_insert_of_mem _ ⟨.root n a, List.mem_append_right _ (List.mem_singleton_self _),
              rfl⟩)))
    | log a ih =>
      intro qw h
      obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      obtain ⟨a1, a2⟩ := ih ha
      have hfl : ρM z₀ ov0 (.log qa) = ρM z₀ ov0 (.log a) :=
        ρM_congr_fun fun z ↦ by simp [fv, fv_expAffU hm ha z]
      refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact DS_mono (Set.insert_subset_insert
            (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h')) (a1 s hs)
        · rw [List.mem_singleton.mp hs, ← hfl]
          exact subset_DS _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            ⟨.log qa, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩))
      · rcases List.mem_append.mp hu with hu | hu
        · refine IntermediateField.adjoin.mono ℂ _ _ ?_ (a2 u hu)
          rintro v (hv | hp)
          · exact Or.inl (DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') hv)
          · exact Or.inr hp
        · rw [List.mem_singleton.mp hu, hfl]
          exact IntermediateField.subset_adjoin ℂ _ (Or.inl (subset_DS _
            (Set.mem_insert_of_mem _ ⟨.log a, List.mem_append_right _ (List.mem_singleton_self _),
              rfl⟩)))
    | atan a ih =>
      intro qw h
      obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      obtain ⟨a1, a2⟩ := ih ha
      have hfa : ρM z₀ ov0 (.atan qa) = ρM z₀ ov0 (.atan a) :=
        ρM_congr_fun fun z ↦ by simp [fv, fv_expAffU hm ha z]
      refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact DS_mono (Set.insert_subset_insert
            (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h')) (a1 s hs)
        · rw [List.mem_singleton.mp hs, ← hfa]
          exact subset_DS _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            ⟨.atan qa, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩))
      · rcases List.mem_append.mp hu with hu | hu
        · refine IntermediateField.adjoin.mono ℂ _ _ ?_ (a2 u hu)
          rintro v (hv | hp)
          · exact Or.inl (DS_mono (T_mono_nodes fun _ h' ↦ List.mem_append_left _ h') hv)
          · exact Or.inr hp
        · rw [List.mem_singleton.mp hu, hfa]
          exact IntermediateField.subset_adjoin ℂ _ (Or.inl (subset_DS _
            (Set.mem_insert_of_mem _ ⟨.atan a, List.mem_append_right _ (List.mem_singleton_self _),
              rfl⟩)))
    | exp a _ =>
      intro qw h
      dsimp only [expAffU] at h
      obtain ⟨⟨c, k⟩, haff, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨han, hfa⟩ := affQ_spec haff
      dsimp only at h
      have hga : Good z₀ ov0 (.exp a) :=
        ⟨LW.good_of_nodes a (by simp [han]), fun _ hc ↦ absurd hc (by simp),
          fun _ ↦ by rw [funext hfa]; exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)⟩
      have hconst_exp : ∀ d : ℚ, ρM z₀ ov0 (.exp (.cst d)) =
          algebraMap ℂ (Mer z₀) (Complex.exp (d : ℂ)) := fun d ↦ by
        rw [ρM_eq (mer _ (good_exp_cst z₀ d)),
          Mer.algebraMap_eq, mk_eq_mk]
        exact Eventually.of_forall fun _ ↦ by simp [fv]
      by_cases hk0 : k = 0
      · rw [if_pos hk0] at h
        rw [← Option.some.inj h]
        refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
        · simp only [UE.nodes, han, List.nil_append, List.mem_singleton] at hs
          rw [hs]
          have hgerm : ρM z₀ ov0 (.exp a) = algebraMap ℂ (Mer z₀) (Complex.exp (c : ℂ)) := by
            rw [ρM_eq (mer _ hga), Mer.algebraMap_eq, mk_eq_mk]
            exact Eventually.of_forall fun z ↦ by simp [fv, hfa z, hk0]
          rw [hgerm]; exact (DS _).algebraMap_mem _
        · simp only [UE.nodes, List.nil_append, List.mem_singleton] at hu
          rw [hu, hconst_exp]
          exact IntermediateField.subset_adjoin ℂ _ (Or.inl ((DS _).algebraMap_mem _))
      · rw [if_neg hk0] at h
        by_cases hjden : (k * (m : ℚ)).den ≠ 1
        · rw [if_pos hjden] at h; simp at h
        · rw [if_neg hjden] at h
          rw [← Option.some.inj h]
          set j := (k * (m : ℚ)).num
          have hj_rat : (j : ℚ) = k * (m : ℚ) :=
            rat_num_eq_of_den_one (Decidable.of_not_not hjden)
          have hgerm_ea : ρM z₀ ov0 (.exp a) =
              algebraMap ℂ (Mer z₀) (Complex.exp (c : ℂ)) * (expPolyM z₀ pT) ^ j := by
            rw [ρM_eq (mer _ hga), expPolyM, Mer.algebraMap_eq, mk_zpow_eq, mk_mul, mk_eq_mk]
            refine Eventually.of_forall fun z ↦ ?_
            simp only [Pi.mul_apply, Pi.pow_apply, fv, Option.getD_none, hfa z, pT,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← Complex.exp_int_mul,
              ← Complex.exp_add]
            congr 2
            have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
            have hjC : (j : ℂ) = (k : ℂ) * (m : ℂ) := by exact_mod_cast hj_rat
            rw [hjC]; field_simp
          refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
          · simp only [UE.nodes, han, List.nil_append, List.mem_singleton] at hs
            rw [hs, hgerm_ea]
            exact (DS _).mul_mem ((DS _).algebraMap_mem _)
              (zpow_mem (subset_DS _ (Set.mem_insert _ _)) j)
          · by_cases hc0 : c = 0
            · rw [if_pos hc0] at hu
              have hu_sub := nodes_zpowU_sub (baseExpU m) j hu
              rw [nodes_baseExpU, List.mem_singleton] at hu_sub
              rw [hu_sub, hpT_eq]
              exact IntermediateField.subset_adjoin ℂ _
                (Or.inr ⟨pT, List.mem_singleton_self _, rfl⟩)
            · rw [if_neg hc0] at hu
              simp [UE.nodes] at hu
              rcases hu with rfl | hu
              · rw [hconst_exp]
                exact IntermediateField.subset_adjoin ℂ _ (Or.inl ((DS _).algebraMap_mem _))
              · have hu_sub := nodes_zpowU_sub (baseExpU m) j hu
                rw [nodes_baseExpU, List.mem_singleton] at hu_sub
                rw [hu_sub, hpT_eq]
                exact IntermediateField.subset_adjoin ℂ _
                  (Or.inr ⟨pT, List.mem_singleton_self _, rfl⟩)
  obtain ⟨he_to_top, hq_to_e⟩ := hsteps heq
  have hTe_top : ∀ t ∈ T z₀ ov0 e, t ∈ DS S_top := by
    rintro t (rfl | ⟨s, hs, rfl⟩)
    · exact subset_DS S_top (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact he_to_top s hs
  have htop_Te : ∀ t ∈ S_top, t ∈ IntermediateField.adjoin ℂ
      ((DS (T z₀ ov0 e) : Set (Mer z₀)) ∪ {w | ∃ p ∈ [pT], w = expPolyM z₀ p}) := by
    rintro t (rfl | (rfl | ⟨u, hu, rfl⟩))
    · exact IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨pT, List.mem_singleton_self _, rfl⟩)
    · exact IntermediateField.subset_adjoin ℂ _ (Or.inl (subset_DS _ (Set.mem_insert _ _)))
    · exact hq_to_e u hu
  set f_top : DF S_top := ⟨(gR z₀ ov0 q : Mer z₀), hq_top |> fun h ↦ DS_mono (fun _ ht ↦ Set.mem_insert_of_mem _ ht) (gR z₀ ov0 q).2⟩
  have hf_eq_e : ((gR z₀ ov0 e : Mer z₀)) = (f_top : Mer z₀) := by
    change (gR z₀ ov0 e : Mer z₀) = (gR z₀ ov0 q : Mer z₀)
    rw [gR_coe e hg_e, gR_coe q hg, mk_eq_mk]
    exact Eventually.of_forall fun z ↦ (fv_expAffU hm heq z).symm
  have h_e_top := hei_DS_of_expPolySteps [pT]
    (subset_DS (T z₀ ov0 e) (Set.mem_insert _ _)) hTe_top hps_top htop_Te
    (gR z₀ ov0 e) f_top hf_eq_e
  have h_q_top := hei_DS_of_expPolySteps [pT]
    (subset_DS (T z₀ ov0 q) (Set.mem_insert _ _)) hq_top hps_top htop_q
    (gR z₀ ov0 q) f_top rfl
  exact h_e_top.trans h_q_top.symm

/-! ### 5. `hei_rootDenExp` (`acsch(exp u)`, `asech(exp u)` after `expNegU`) -/

/-- Replace `root(n, b)` by `t` throughout a `UE` expression (the mirror of `PE.a155ReplRoot`). -/
def replRootU (n : ℕ) (b t : UE) : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add u v => .add (replRootU n b t u) (replRootU n b t v)
  | .mul u v => .mul (replRootU n b t u) (replRootU n b t v)
  | .neg u => .neg (replRootU n b t u)
  | .inv u => .inv (replRootU n b t u)
  | .exp u => .exp (replRootU n b t u)
  | .log u => .log (replRootU n b t u)
  | .root m u => if m = n ∧ u = b then t else .root m (replRootU n b t u)
  | .atan u => .atan (replRootU n b t u)

/-- A nonzero monomial `c · X^k` (`c ≠ 0`) read from a `CPoly ℚ`. -/
def monomOf : CPoly ℚ → Option (ℚ × ℕ)
  | [] => none
  | [c] => if c = 0 then none else some (c, 0)
  | c₀ :: c₁ :: r => if c₀ = 0 then (monomOf (c₁ :: r)).map fun ck ↦ (ck.1, ck.2 + 1) else none

lemma monomOf_spec :
    ∀ {p : CPoly ℚ} {c : ℚ} {k : ℕ}, monomOf p = some (c, k) →
      c ≠ 0 ∧ ∀ w : ℂ, P w p = (c : ℂ) * w ^ k
  | [], _, _, h => by simp [monomOf] at h
  | [c₀], c, k, h => by
    simp only [monomOf] at h
    split_ifs at h with hc0
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hc0, fun w ↦ by simp [P, CPoly.toPoly_cons]⟩
  | c₀ :: c₁ :: r, c, k, h => by
    simp only [monomOf] at h
    split_ifs at h with hc0
    subst hc0
    obtain ⟨⟨c', k'⟩, hm, hEq⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    obtain ⟨hc', hfw⟩ := monomOf_spec hm
    refine ⟨hc', fun w ↦ ?_⟩
    have : P w (0 :: c₁ :: r) = w * P w (c₁ :: r) := by simp [P, CPoly.toPoly_cons]
    rw [this, hfw w, pow_succ]; ring

/-- `X^k` as a `CPoly ℚ`. -/
def xpowP : ℕ → CPoly ℚ
  | 0 => [1]
  | k + 1 => 0 :: xpowP k

lemma P_xpowP (w : ℂ) : ∀ k : ℕ, P w (xpowP k) = w ^ k
  | 0 => by simp [xpowP, P, CPoly.toPoly_cons]
  | k + 1 => by
    have hstep : P w (0 :: xpowP k) = w * P w (xpowP k) := by simp [P, CPoly.toPoly_cons]
    rw [xpowP, hstep, P_xpowP w k, pow_succ]; ring

/-- Rational expression in a non-vanishing atom `K` whose denominators are monomials `c · K^j`
(`c ≠ 0`), returning `(pn, pd)` with `(monomOf (trim pd)).isSome`. -/
def ratOfAtom (K : UE) : UE → Option (CPoly ℚ × CPoly ℚ)
  | .cst q => if UE.cst q = K then some ([0, 1], [1]) else some ([q], [1])
  | .add a₁ a₂ =>
    if UE.add a₁ a₂ = K then some ([0, 1], [1])
    else do
      let (p₁, q₁) ← ratOfAtom K a₁
      let (p₂, q₂) ← ratOfAtom K a₂
      pure (CPoly.add (CPoly.mul p₁ q₂) (CPoly.mul p₂ q₁), CPoly.mul q₁ q₂)
  | .mul a₁ a₂ =>
    if UE.mul a₁ a₂ = K then some ([0, 1], [1])
    else do
      let (p₁, q₁) ← ratOfAtom K a₁
      let (p₂, q₂) ← ratOfAtom K a₂
      pure (CPoly.mul p₁ p₂, CPoly.mul q₁ q₂)
  | .neg a₁ =>
    if UE.neg a₁ = K then some ([0, 1], [1])
    else do
      let (p₁, q₁) ← ratOfAtom K a₁
      pure (CPoly.neg p₁, q₁)
  | .inv a₁ =>
    if UE.inv a₁ = K then some ([0, 1], [1])
    else do
      let (p₁, q₁) ← ratOfAtom K a₁
      let _ ← monomOf (CPoly.trim p₁)
      pure (q₁, p₁)
  | e => if e = K then some ([0, 1], [1]) else none

private lemma ratOfAtom_def (K e : UE) :
    ratOfAtom K e =
      if e = K then some ([0, 1], [1])
      else match e with
        | .cst q => some ([q], [1])
        | .add a₁ a₂ => do
          let (p₁, q₁) ← ratOfAtom K a₁
          let (p₂, q₂) ← ratOfAtom K a₂
          pure (CPoly.add (CPoly.mul p₁ q₂) (CPoly.mul p₂ q₁), CPoly.mul q₁ q₂)
        | .mul a₁ a₂ => do
          let (p₁, q₁) ← ratOfAtom K a₁
          let (p₂, q₂) ← ratOfAtom K a₂
          pure (CPoly.mul p₁ p₂, CPoly.mul q₁ q₂)
        | .neg a₁ => do
          let (p₁, q₁) ← ratOfAtom K a₁
          pure (CPoly.neg p₁, q₁)
        | .inv a₁ => do
          let (p₁, q₁) ← ratOfAtom K a₁
          let _ ← monomOf (CPoly.trim p₁)
          pure (q₁, p₁)
        | _ => none := by
  cases e <;> rfl

private lemma ratOfAtom_spec {K : UE} (hK_nz : ∀ z : ℂ, fv ov0 K z ≠ 0) :
    ∀ {e : UE} {pn pd : CPoly ℚ}, ratOfAtom K e = some (pn, pd) →
      (∀ s ∈ e.nodes, s ∈ K.nodes) ∧
      (∀ z₀ : ℂ, Good z₀ ov0 K → Good z₀ ov0 e) ∧
      (∀ z₀ : ℂ, AnalyticAt ℂ (fv ov0 K) z₀ → AnalyticAt ℂ (fv ov0 e) z₀) ∧
      (∀ z : ℂ, P (fv ov0 K z) pd ≠ 0) ∧
      (∀ z : ℂ, fv ov0 e z = P (fv ov0 K z) pn / P (fv ov0 K z) pd) := by
  intro e
  induction e with
  | x | root _ _ | exp _ | log _ | atan _ =>
    intro pn pd h
    rw [ratOfAtom_def] at h
    split_ifs at h with heK
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; subst heK
    exact ⟨fun _ hs ↦ hs, fun _ hg ↦ hg, fun _ han ↦ han,
      fun _ ↦ by simp [P, CPoly.toPoly_cons], fun _ ↦ by simp [P, CPoly.toPoly_cons]⟩
  | cst q =>
    intro pn pd h
    rw [ratOfAtom_def] at h
    split_ifs at h with heK
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; subst heK
      exact ⟨fun _ hs ↦ hs, fun _ hg ↦ hg, fun _ han ↦ han,
        fun _ ↦ by simp [P, CPoly.toPoly_cons], fun _ ↦ by simp [P, CPoly.toPoly_cons]⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [UE.nodes], fun _ _ ↦ trivial, fun _ _ ↦ analyticAt_const,
        fun _ ↦ by simp [P, CPoly.toPoly_cons],
        fun _ ↦ by simp [fv, P, CPoly.toPoly_cons]⟩
  | add a₁ a₂ ih₁ ih₂ =>
    intro pn pd h
    rw [ratOfAtom_def] at h
    split_ifs at h with heK
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; subst heK
      exact ⟨fun _ hs ↦ hs, fun _ hg ↦ hg, fun _ han ↦ han,
        fun _ ↦ by simp [P, CPoly.toPoly_cons], fun _ ↦ by simp [P, CPoly.toPoly_cons]⟩
    · dsimp only at h
      obtain ⟨⟨p₁, q₁⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨p₂, q₂⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨n₁, g₁, an₁, nz₁, f₁⟩ := ih₁ h₁
      obtain ⟨n₂, g₂, an₂, nz₂, f₂⟩ := ih₂ h₂
      refine ⟨fun s hs ↦ (List.mem_append.mp hs).elim (n₁ s) (n₂ s),
        fun z₀ hg ↦ ⟨g₁ z₀ hg, g₂ z₀ hg⟩,
        fun z₀ han ↦ (an₁ z₀ han).add (an₂ z₀ han),
        fun z ↦ by rw [P_mul]; exact mul_ne_zero (nz₁ z) (nz₂ z),
        fun z ↦ ?_⟩
      simp only [fv, Pi.add_apply, f₁ z, f₂ z, P_add, P_mul]
      have hq₁ := nz₁ z; have hq₂ := nz₂ z
      field_simp
  | mul a₁ a₂ ih₁ ih₂ =>
    intro pn pd h
    rw [ratOfAtom_def] at h
    split_ifs at h with heK
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; subst heK
      exact ⟨fun _ hs ↦ hs, fun _ hg ↦ hg, fun _ han ↦ han,
        fun _ ↦ by simp [P, CPoly.toPoly_cons], fun _ ↦ by simp [P, CPoly.toPoly_cons]⟩
    · dsimp only at h
      obtain ⟨⟨p₁, q₁⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨p₂, q₂⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨n₁, g₁, an₁, nz₁, f₁⟩ := ih₁ h₁
      obtain ⟨n₂, g₂, an₂, nz₂, f₂⟩ := ih₂ h₂
      refine ⟨fun s hs ↦ (List.mem_append.mp hs).elim (n₁ s) (n₂ s),
        fun z₀ hg ↦ ⟨g₁ z₀ hg, g₂ z₀ hg⟩,
        fun z₀ han ↦ (an₁ z₀ han).mul (an₂ z₀ han),
        fun z ↦ by rw [P_mul]; exact mul_ne_zero (nz₁ z) (nz₂ z),
        fun z ↦ ?_⟩
      simp only [fv, Pi.mul_apply, f₁ z, f₂ z, P_mul, mul_div_mul_comm]
  | neg a₁ ih₁ =>
    intro pn pd h
    rw [ratOfAtom_def] at h
    split_ifs at h with heK
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; subst heK
      exact ⟨fun _ hs ↦ hs, fun _ hg ↦ hg, fun _ han ↦ han,
        fun _ ↦ by simp [P, CPoly.toPoly_cons], fun _ ↦ by simp [P, CPoly.toPoly_cons]⟩
    · dsimp only at h
      obtain ⟨⟨p₁, q₁⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨n₁, g₁, an₁, nz₁, f₁⟩ := ih₁ h₁
      exact ⟨n₁, g₁, fun z₀ han ↦ (an₁ z₀ han).neg, nz₁,
        fun z ↦ by simp only [fv, Pi.neg_apply, f₁ z, P_neg, neg_div]⟩
  | inv a₁ ih₁ =>
    intro pn pd h
    rw [ratOfAtom_def] at h
    split_ifs at h with heK
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; subst heK
      exact ⟨fun _ hs ↦ hs, fun _ hg ↦ hg, fun _ han ↦ han,
        fun _ ↦ by simp [P, CPoly.toPoly_cons], fun _ ↦ by simp [P, CPoly.toPoly_cons]⟩
    · dsimp only at h
      obtain ⟨⟨p₁, q₁⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨c, k⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨n₁, g₁, an₁, nz₁, f₁⟩ := ih₁ h₁
      obtain ⟨hc0, hmon⟩ := monomOf_spec hm
      have hp₁_nz : ∀ z : ℂ, P (fv ov0 K z) p₁ ≠ 0 := fun z ↦ by
        rw [← P_trim', hmon (fv ov0 K z)]
        exact mul_ne_zero (Rat.cast_ne_zero.mpr hc0) (pow_ne_zero k (hK_nz z))
      have ha₁_nz : ∀ z : ℂ, fv ov0 a₁ z ≠ 0 := fun z ↦ by
        rw [f₁ z]; exact div_ne_zero (hp₁_nz z) (nz₁ z)
      refine ⟨n₁, g₁, fun z₀ han ↦ (an₁ z₀ han).inv (ha₁_nz z₀), hp₁_nz, fun z ↦ ?_⟩
      simp only [fv, Pi.inv_apply, f₁ z, inv_div]

/-- Exact check that `b = P_e / (exp u)^{n m}`, where `u` is a polynomial in `x`, `b` is a
monomial-denominator rational expression in `exp u`, and `P_e` (not `.cst c`) is a polynomial in
`exp u`. -/
def isNotCst : UE → Bool
  | .cst _ => false
  | _ => true

private lemma P_ofReal_eq (r : ℝ) : ∀ p : CPoly ℚ, ∃ s : ℝ, P (r : ℂ) p = (s : ℂ)
  | [] => ⟨0, by simp [P]⟩
  | c :: q => by
    obtain ⟨s, hs⟩ := P_ofReal_eq r q
    refine ⟨(c : ℝ) + r * s, ?_⟩
    have hstep : P (r : ℂ) (c :: q) = (c : ℂ) + (r : ℂ) * P (r : ℂ) q := by
      simp [P, CPoly.toPoly_cons]
    rw [hstep, hs]; push_cast; rfl

def denExpOK (n m : ℕ) (u b P_e : UE) : Bool :=
  decide (n ≠ 0) && decide (m ≠ 0) && isNotCst P_e && (LW.polyQ u).isSome &&
  match ratOfAtom (.exp u) b, ratOfAtom (.exp u) P_e with
  | some (pn, pd), some (pnP, [1]) =>
    decide (CPoly.trim (CPoly.mul pnP pd) = CPoly.trim (CPoly.mul pn (xpowP (n * m))))
  | _, _ => false

private lemma denExpOK_spec {n m : ℕ} {u b P_e : UE} (h : denExpOK n m u b P_e = true) :
    n ≠ 0 ∧ m ≠ 0 ∧ (∀ c, P_e ≠ .cst c) ∧ u.nodes = [] ∧
    (∀ s ∈ b.nodes, s = .exp u) ∧ (∀ s ∈ P_e.nodes, s = .exp u) ∧
    (∀ z₀ : ℂ, Good z₀ ov0 (.exp u)) ∧
    (∀ z₀ : ℂ, Good z₀ ov0 b) ∧ (∀ z₀ : ℂ, AnalyticAt ℂ (fv ov0 b) z₀) ∧
    (∀ z₀ : ℂ, Good z₀ ov0 P_e) ∧ (∀ z₀ : ℂ, AnalyticAt ℂ (fv ov0 P_e) z₀) ∧
    (∀ t₀ : ℝ, (fv ov0 u (t₀ : ℂ)).im = 0) ∧
    (∀ t₀ : ℝ, (fv ov0 P_e (t₀ : ℂ)).im = 0) ∧
    (∀ z : ℂ, fv ov0 b z = Complex.exp (-((n * m : ℕ) : ℂ) * fv ov0 u z) * fv ov0 P_e z) := by
  unfold denExpOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨hn0, hm0⟩, hnc⟩, ⟨pu, hpu⟩⟩, hrat⟩ := h
  have hP_ne_cst : ∀ c, P_e ≠ .cst c := by
    intro c hc; subst hc; simp [isNotCst] at hnc
  have hun : u.nodes = [] := polyQ_nodes u pu hpu
  have hu_an : ∀ z₀ : ℂ, AnalyticAt ℂ (fv ov0 u) z₀ := fun z₀ ↦ by
    have hf : fv ov0 u = fun z ↦ aeval z (CPoly.toPoly pu) :=
      funext (LW.fv_poly ov0 u pu hpu)
    rw [hf]; exact (Polynomial.differentiable_aeval _).analyticAt z₀
  have hexp_good : ∀ z₀ : ℂ, Good z₀ ov0 (.exp u) := fun z₀ ↦
    ⟨LW.good_of_nodes u (by simp [hun]), fun _ hc ↦ absurd hc (by simp), fun _ ↦ hu_an z₀⟩
  have hexp_an : ∀ z₀ : ℂ, AnalyticAt ℂ (fv ov0 (.exp u)) z₀ := fun z₀ ↦ by
    rw [fv_exp_none rfl]; exact (hu_an z₀).cexp'
  have hexp_nz : ∀ z : ℂ, fv ov0 (.exp u) z ≠ 0 := fun z ↦ by
    simp [fv, Complex.exp_ne_zero]
  cases hrb : ratOfAtom (.exp u) b with
  | none => rw [hrb] at hrat; simp at hrat
  | some pnd =>
    rcases pnd with ⟨pn, pd⟩
    rw [hrb] at hrat
    cases hrP : ratOfAtom (.exp u) P_e with
    | none => rw [hrP] at hrat; simp at hrat
    | some pqP =>
      rcases pqP with ⟨pnP, pdP⟩
      rw [hrP] at hrat
      cases pdP with
      | nil => simp at hrat
      | cons d₀ rest =>
        cases rest with
        | cons _ _ => simp at hrat
        | nil =>
          by_cases hd1 : d₀ = 1
          · subst hd1
            replace hrat := of_decide_eq_true hrat
            obtain ⟨nb, gb, anb, nzb, fb⟩ := ratOfAtom_spec hexp_nz hrb
            obtain ⟨nP, gP, anP, _, fP⟩ := ratOfAtom_spec hexp_nz hrP
            have hKnodes : ∀ s ∈ (UE.exp u).nodes, s = .exp u := by
              intro s hs; simpa [UE.nodes, hun] using hs
            have hP_poly : ∀ z : ℂ, fv ov0 P_e z = P (fv ov0 (.exp u) z) pnP := fun z ↦ by
              rw [fP z]; simp [P, CPoly.toPoly_cons]
            have hu_real : ∀ t₀ : ℝ, ∃ r : ℝ, fv ov0 u (t₀ : ℂ) = (r : ℂ) := fun t₀ ↦ by
              rw [LW.fv_poly ov0 u pu hpu (t₀ : ℂ)]
              exact P_ofReal_eq t₀ pu
            have hu_im : ∀ t₀ : ℝ, (fv ov0 u (t₀ : ℂ)).im = 0 := fun t₀ ↦ by
              obtain ⟨r, hr⟩ := hu_real t₀; rw [hr, Complex.ofReal_im]
            have hP_im : ∀ t₀ : ℝ, (fv ov0 P_e (t₀ : ℂ)).im = 0 := fun t₀ ↦ by
              rw [hP_poly (t₀ : ℂ)]
              obtain ⟨r, hr⟩ := hu_real t₀
              have hKreal : fv ov0 (.exp u) (t₀ : ℂ) = (Real.exp r : ℂ) := by
                simp [fv, hr, Complex.ofReal_exp]
              rw [hKreal]
              obtain ⟨s, hs⟩ := P_ofReal_eq (Real.exp r) pnP
              rw [hs, Complex.ofReal_im]
            refine ⟨hn0, hm0, hP_ne_cst, hun,
              fun s hs ↦ hKnodes s (nb s hs), fun s hs ↦ hKnodes s (nP s hs),
              hexp_good, fun z₀ ↦ gb z₀ (hexp_good z₀), fun z₀ ↦ anb z₀ (hexp_an z₀),
              fun z₀ ↦ gP z₀ (hexp_good z₀), fun z₀ ↦ anP z₀ (hexp_an z₀),
              hu_im, hP_im, fun z ↦ ?_⟩
            have hpoly_eq : P (fv ov0 (.exp u) z) pnP * P (fv ov0 (.exp u) z) pd =
                P (fv ov0 (.exp u) z) pn * (fv ov0 (.exp u) z) ^ (n * m) := by
              rw [← P_mul, ← P_trim', hrat, P_trim', P_mul, P_xpowP]
            have hpd_nz := nzb z
            have hKpow_nz : (fv ov0 (.exp u) z) ^ (n * m) ≠ 0 := pow_ne_zero _ (hexp_nz z)
            have hdiv : P (fv ov0 (.exp u) z) pn / P (fv ov0 (.exp u) z) pd =
                P (fv ov0 (.exp u) z) pnP / (fv ov0 (.exp u) z) ^ (n * m) := by
              rw [div_eq_div_iff hpd_nz hKpow_nz]
              linear_combination -hpoly_eq
            rw [fb z, hdiv, ← hP_poly z, div_eq_inv_mul]
            congr 1
            simp only [fv, Option.getD_none, ← Complex.exp_nat_mul, ← Complex.exp_neg, neg_mul]
          · have hneq : ¬ ([d₀] : CPoly ℚ) = [1] := by simp [hd1]
            split at hrat
            · rename_i h1 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h2
              exact absurd h2.2 hneq
            · simp at hrat

private lemma replRootU_eq_cst {n m : ℕ} {u b P_e : UE} :
    ∀ {e : UE} {c : ℚ},
      replRootU n b (.mul (.root n P_e) (.inv (npowU (.exp u) m))) e = .cst c → e = .cst c
  | .x, _, h => by simp [replRootU] at h
  | .cst _, _, h => by simpa [replRootU] using h
  | .add _ _, _, h => by simp [replRootU] at h
  | .mul _ _, _, h => by simp [replRootU] at h
  | .neg _, _, h => by simp [replRootU] at h
  | .inv _, _, h => by simp [replRootU] at h
  | .exp _, _, h => by simp [replRootU] at h
  | .log _, _, h => by simp [replRootU] at h
  | .atan _, _, h => by simp [replRootU] at h
  | .root m' w, _, h => by
    simp only [replRootU] at h
    by_cases hm : m' = n ∧ w = b
    · rw [if_pos hm] at h; simp at h
    · rw [if_neg hm] at h; simp at h

/-- **`acsch(exp u)` / `asech(exp u)` denominator reading, proved in the germ model**:
when `denExpOK n m u b P_e = true` (`b = P_e / (exp u)^{n m}`), `.exp u ∈ e₁.nodes`, and
`e₂ = replRootU n b (root(n, P_e) / (exp u)^m) e₁` is `Good` at a real point `t₀ : ℝ`,
`Good (t₀ : ℂ) ov0 e₁` holds, `fv ov0 e₂ =ᶠ[𝓝 (t₀ : ℂ)] fv ov0 e₁`, and
`HasElementaryIntegral (gR (t₀ : ℂ) ov0 e₁) ↔ HasElementaryIntegral (gR (t₀ : ℂ) ov0 e₂)`. -/
theorem hei_rootDenExp {n m : ℕ} {u b P_e e₁ : UE}
    (hOK : denExpOK n m u b P_e = true)
    (hK_in_e₁ : UE.exp u ∈ e₁.nodes)
    (t₀ : ℝ)
    (hg : Good (t₀ : ℂ) ov0
      (replRootU n b (.mul (.root n P_e) (.inv (npowU (.exp u) m))) e₁)) :
    Good (t₀ : ℂ) ov0 e₁ ∧
    (fv ov0 (replRootU n b (.mul (.root n P_e) (.inv (npowU (.exp u) m))) e₁) =ᶠ[𝓝 (t₀ : ℂ)]
      fv ov0 e₁) ∧
    (HasElementaryIntegral (gR (t₀ : ℂ) ov0 e₁) ↔
      HasElementaryIntegral
        (gR (t₀ : ℂ) ov0 (replRootU n b (.mul (.root n P_e) (.inv (npowU (.exp u) m))) e₁))) := by
  set z₀ : ℂ := (t₀ : ℂ)
  set rep : UE := .mul (.root n P_e) (.inv (npowU (.exp u) m))
  set e₂ : UE := replRootU n b rep e₁
  obtain ⟨hn0, hm0, hP_ne_cst, hun, hnb, hnP, hgK, hgb, hanb, hgP, hanP, hu_im, hP_im, hfv_b⟩ :=
    denExpOK_spec hOK
  have hu_an : AnalyticAt ℂ (fv ov0 u) z₀ := (hgK z₀).2.2 rfl
  -- Whenever `Good z₀ ov0 rep` holds, `Good z₀ ov0 (.root n b)` holds,
  -- `fv ov0 rep =ᶠ[𝓝 z₀] fv ov0 (.root n b)`, and the two root germs differ by `(exp u)^{±m}`.
  have hrep_local : Good z₀ ov0 rep →
      Good z₀ ov0 (.root n b) ∧ fv ov0 rep =ᶠ[𝓝 z₀] fv ov0 (.root n b) ∧
      ρM z₀ ov0 (.root n b) = ρM z₀ ov0 (.root n P_e) * (ρM z₀ ov0 (.exp u)) ^ (-(m : ℤ)) ∧
      ρM z₀ ov0 (.root n P_e) = ρM z₀ ov0 (.root n b) * (ρM z₀ ov0 (.exp u)) ^ (m : ℤ) := by
    intro hgrep
    have hg_rP : Good z₀ ov0 (.root n P_e) := hgrep.1
    have hP_slit : fv ov0 P_e z₀ ∈ Complex.slitPlane := by
      rcases hg_rP.2.2 with ⟨_, hsl⟩ | ⟨c, hcst⟩
      · exact hsl
      · exact absurd hcst (hP_ne_cst c)
    have hP_re : 0 < (fv ov0 P_e z₀).re := by
      rcases Complex.mem_slitPlane_iff.mp hP_slit with h | h
      · exact h
      · exact absurd (hP_im t₀) h
    set B : ℂ → ℂ := fun z ↦ -((n * m : ℕ) : ℂ) * fv ov0 u z
    have hBan : AnalyticAt ℂ B z₀ := analyticAt_const.mul hu_an
    have hu_z₀_im : (fv ov0 u z₀).im = 0 := hu_im t₀
    have hP_z₀_im : (fv ov0 P_e z₀).im = 0 := hP_im t₀
    have hB_real : B z₀ = (-((n * m : ℕ) : ℝ) * (fv ov0 u z₀).re : ℝ) := by
      have hu_eq : fv ov0 u z₀ = ((fv ov0 u z₀).re : ℂ) :=
        Complex.ext rfl (by simpa using hu_z₀_im)
      dsimp only [B]; rw [hu_eq]; push_cast; rfl
    have hBim : (B z₀).im = 0 := by rw [hB_real, Complex.ofReal_im]
    have hb_slit : fv ov0 b z₀ ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left
      rw [hfv_b z₀]
      change 0 < (Complex.exp (B z₀) * fv ov0 P_e z₀).re
      have hP_eq : fv ov0 P_e z₀ = ((fv ov0 P_e z₀).re : ℂ) :=
        Complex.ext rfl (by simpa using hP_z₀_im)
      rw [hB_real, ← Complex.ofReal_exp, hP_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_pos (Real.exp_pos _) hP_re
    have hg_rb : Good z₀ ov0 (.root n b) := ⟨hgb z₀, hn0, Or.inl ⟨hanb z₀, hb_slit⟩⟩
    have hcpow := cpow_exp_mul_near n hn0 hBan hBim (hanP z₀) hP_slit (hP_im t₀)
    have hfv_loc : fv ov0 rep =ᶠ[𝓝 z₀] fv ov0 (.root n b) := by
      filter_upwards [hcpow] with z hz
      simp only [rep, fv, Pi.mul_apply, Pi.inv_apply, fv_npowU, Option.getD_none]
      rw [hfv_b z]
      change fv ov0 P_e z ^ ((n : ℂ)⁻¹) * (Complex.exp (fv ov0 u z) ^ m)⁻¹ =
        (Complex.exp (B z) * fv ov0 P_e z) ^ ((n : ℂ)⁻¹)
      rw [hz, mul_comm (fv ov0 P_e z ^ _)]
      congr 1
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1
      simp only [B]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      push_cast; field_simp
    have hgerm_b : ρM z₀ ov0 (.root n b) =
        ρM z₀ ov0 (.root n P_e) * (ρM z₀ ov0 (.exp u)) ^ (-(m : ℤ)) := by
      rw [ρM_eq (mer _ hg_rb), ρM_eq (mer _ hg_rP), ρM_eq (mer _ (hgK z₀)),
        mk_zpow_eq, mk_mul, mk_eq_mk]
      filter_upwards [hfv_loc.symm.filter_mono nhdsWithin_le_nhds] with z hz
      rw [hz]
      simp only [rep, fv, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, fv_npowU, zpow_neg,
        zpow_natCast]
    have hgerm_P : ρM z₀ ov0 (.root n P_e) =
        ρM z₀ ov0 (.root n b) * (ρM z₀ ov0 (.exp u)) ^ (m : ℤ) := by
      rw [hgerm_b, mul_assoc]
      have hK_mer_nz : ρM z₀ ov0 (.exp u) ≠ 0 := by
        have h1 : ρM z₀ ov0 (.exp u) * mk (fv ov0 (.exp u))⁻¹ (mer _ (hgK z₀)).inv = 1 := by
          rw [ρM_eq (mer _ (hgK z₀)), mk_mul, mk_one, mk_eq_mk]
          exact Eventually.of_forall fun z ↦ mul_inv_cancel₀ (by simp [fv, Complex.exp_ne_zero])
        exact left_ne_zero_of_mul_eq_one h1
      rw [← zpow_add₀ hK_mer_nz, neg_add_cancel, zpow_zero, mul_one]
    exact ⟨hg_rb, hfv_loc, hgerm_b, hgerm_P⟩
  -- Structural induction over subexpressions `w` of `e₁`
  have hwalk : ∀ w : UE, Good z₀ ov0 (replRootU n b rep w) →
      (∀ nd ∈ w.nodes, nd ∈ e₁.nodes) →
      (∀ nd ∈ (replRootU n b rep w).nodes, nd ∈ e₂.nodes) →
      Good z₀ ov0 w ∧
      fv ov0 (replRootU n b rep w) =ᶠ[𝓝 z₀] fv ov0 w ∧
      (∀ s ∈ w.nodes, ρM z₀ ov0 s ∈ DS (T z₀ ov0 e₂)) ∧
      (∀ v ∈ (replRootU n b rep w).nodes, ρM z₀ ov0 v ∈ DS (T z₀ ov0 e₁)) := by
    intro w
    induction w with
    | x =>
      intro _ _ _
      exact ⟨trivial, EventuallyEq.rfl, by simp [UE.nodes], by simp [replRootU, UE.nodes]⟩
    | cst _ =>
      intro _ _ _
      exact ⟨trivial, EventuallyEq.rfl, by simp [UE.nodes], by simp [replRootU, UE.nodes]⟩
    | neg a ih =>
      intro hgw hs1 hs2
      obtain ⟨ga, fa, n1, n2⟩ := ih hgw hs1 hs2
      exact ⟨ga, fa.neg, n1, n2⟩
    | inv a ih =>
      intro hgw hs1 hs2
      obtain ⟨ga, fa, n1, n2⟩ := ih hgw hs1 hs2
      exact ⟨ga, fa.inv, n1, n2⟩
    | add a c iha ihc =>
      intro hgw hs1 hs2
      obtain ⟨ga, fa, a1, a2⟩ := iha hgw.1
        (fun _ h ↦ hs1 _ (List.mem_append_left _ h))
        (fun _ h ↦ hs2 _ (List.mem_append_left _ h))
      obtain ⟨gc, fc, c1, c2⟩ := ihc hgw.2
        (fun _ h ↦ hs1 _ (List.mem_append_right _ h))
        (fun _ h ↦ hs2 _ (List.mem_append_right _ h))
      exact ⟨⟨ga, gc⟩, fa.add fc,
        fun s hs ↦ (List.mem_append.mp hs).elim (a1 s) (c1 s),
        fun v hv ↦ (List.mem_append.mp hv).elim (a2 v) (c2 v)⟩
    | mul a c iha ihc =>
      intro hgw hs1 hs2
      obtain ⟨ga, fa, a1, a2⟩ := iha hgw.1
        (fun _ h ↦ hs1 _ (List.mem_append_left _ h))
        (fun _ h ↦ hs2 _ (List.mem_append_left _ h))
      obtain ⟨gc, fc, c1, c2⟩ := ihc hgw.2
        (fun _ h ↦ hs1 _ (List.mem_append_right _ h))
        (fun _ h ↦ hs2 _ (List.mem_append_right _ h))
      exact ⟨⟨ga, gc⟩, fa.mul fc,
        fun s hs ↦ (List.mem_append.mp hs).elim (a1 s) (c1 s),
        fun v hv ↦ (List.mem_append.mp hv).elim (a2 v) (c2 v)⟩
    | exp a ih =>
      intro hgw hs1 hs2
      obtain ⟨ga, fa, a1, a2⟩ := ih hgw.1
        (fun _ h ↦ hs1 _ (List.mem_append_left _ h))
        (fun _ h ↦ hs2 _ (List.mem_append_left _ h))
      have hfe : fv ov0 (.exp (replRootU n b rep a)) =ᶠ[𝓝 z₀] fv ov0 (.exp a) := by
        filter_upwards [fa] with z hz; simp [fv, hz]
      refine ⟨⟨ga, fun _ hc ↦ absurd hc (by simp), fun _ ↦ (hgw.2.2 rfl).congr fa⟩, hfe,
        fun s hs ↦ ?_, fun v hv ↦ ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact a1 s hs
        · rw [List.mem_singleton.mp hs, ← ρM_congr_nhds hfe]
          exact subset_DS _ (Set.mem_insert_of_mem _
            ⟨.exp (replRootU n b rep a), hs2 _ (List.mem_append_right _ (List.mem_singleton_self _)),
              rfl⟩)
      · rcases List.mem_append.mp hv with hv | hv
        · exact a2 v hv
        · rw [List.mem_singleton.mp hv, ρM_congr_nhds hfe]
          exact subset_DS _ (Set.mem_insert_of_mem _
            ⟨.exp a, hs1 _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩)
    | log a ih =>
      intro hgw hs1 hs2
      obtain ⟨ga, fa, a1, a2⟩ := ih hgw.1
        (fun _ h ↦ hs1 _ (List.mem_append_left _ h))
        (fun _ h ↦ hs2 _ (List.mem_append_left _ h))
      have h0 := fa.eq_of_nhds
      have hfl : fv ov0 (.log (replRootU n b rep a)) =ᶠ[𝓝 z₀] fv ov0 (.log a) := by
        filter_upwards [fa] with z hz; simp [fv, hz]
      refine ⟨⟨ga, ?_⟩, hfl, fun s hs ↦ ?_, fun v hv ↦ ?_⟩
      · rcases hgw.2 with ⟨han, hsl⟩ | ⟨c, hc0, hcst⟩
        · exact Or.inl ⟨han.congr fa, by rwa [← h0]⟩
        · exact Or.inr ⟨c, hc0, replRootU_eq_cst hcst⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact a1 s hs
        · rw [List.mem_singleton.mp hs, ← ρM_congr_nhds hfl]
          exact subset_DS _ (Set.mem_insert_of_mem _
            ⟨.log (replRootU n b rep a), hs2 _ (List.mem_append_right _ (List.mem_singleton_self _)),
              rfl⟩)
      · rcases List.mem_append.mp hv with hv | hv
        · exact a2 v hv
        · rw [List.mem_singleton.mp hv, ρM_congr_nhds hfl]
          exact subset_DS _ (Set.mem_insert_of_mem _
            ⟨.log a, hs1 _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩)
    | atan a ih =>
      intro hgw hs1 hs2
      obtain ⟨ga, fa, a1, a2⟩ := ih hgw.1
        (fun _ h ↦ hs1 _ (List.mem_append_left _ h))
        (fun _ h ↦ hs2 _ (List.mem_append_left _ h))
      have h0 := fa.eq_of_nhds
      have hfa : fv ov0 (.atan (replRootU n b rep a)) =ᶠ[𝓝 z₀] fv ov0 (.atan a) := by
        filter_upwards [fa] with z hz; simp [fv, hz]
      refine ⟨⟨ga, hgw.2.1.congr fa, by simpa only [← h0] using hgw.2.2⟩, hfa,
        fun s hs ↦ ?_, fun v hv ↦ ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact a1 s hs
        · rw [List.mem_singleton.mp hs, ← ρM_congr_nhds hfa]
          exact subset_DS _ (Set.mem_insert_of_mem _
            ⟨.atan (replRootU n b rep a), hs2 _ (List.mem_append_right _ (List.mem_singleton_self _)),
              rfl⟩)
      · rcases List.mem_append.mp hv with hv | hv
        · exact a2 v hv
        · rw [List.mem_singleton.mp hv, ρM_congr_nhds hfa]
          exact subset_DS _ (Set.mem_insert_of_mem _
            ⟨.atan a, hs1 _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩)
    | root k a ih =>
      intro hgw hs1 hs2
      by_cases hmatch : k = n ∧ a = b
      · obtain ⟨rfl, rfl⟩ := hmatch
        have hrepl : replRootU k a rep (.root k a) = rep := by simp [replRootU]
        rw [hrepl] at hgw hs2 ⊢
        obtain ⟨hg_rb, hfv_loc, hgerm_b, hgerm_P⟩ := hrep_local hgw
        have hK_in_rep : UE.exp u ∈ rep.nodes := by
          simp only [rep, UE.nodes, List.mem_append]
          right
          clear * - hm0
          cases m with
          | zero => exact absurd rfl hm0
          | succ r =>
            cases r with
            | zero => simp [npowU, UE.nodes]
            | succ r' => simp [npowU, UE.nodes]
        have hrP_in_rep : UE.root k P_e ∈ rep.nodes := by simp [rep, UE.nodes]
        have hK_in_e₂ : UE.exp u ∈ e₂.nodes := hs2 _ hK_in_rep
        have hrP_in_e₂ : UE.root k P_e ∈ e₂.nodes := hs2 _ hrP_in_rep
        have hrb_in_e₁ : UE.root k a ∈ e₁.nodes :=
          hs1 _ (List.mem_append_right _ (List.mem_singleton_self _))
        refine ⟨hg_rb, hfv_loc, fun s hs ↦ ?_, fun v hv ↦ ?_⟩
        · rcases List.mem_append.mp hs with hs | hs
          · rw [hnb s hs]
            exact subset_DS _ (Set.mem_insert_of_mem _ ⟨.exp u, hK_in_e₂, rfl⟩)
          · rw [List.mem_singleton.mp hs, hgerm_b]
            exact (DS (T z₀ ov0 e₂)).mul_mem
              (subset_DS (T z₀ ov0 e₂) (Set.mem_insert_of_mem _ ⟨.root k P_e, hrP_in_e₂, rfl⟩))
              (zpow_mem (subset_DS (T z₀ ov0 e₂)
                (Set.mem_insert_of_mem _ ⟨.exp u, hK_in_e₂, rfl⟩)) _)
        · simp only [rep, UE.nodes, List.mem_append, List.mem_singleton] at hv
          rcases hv with (hv | rfl) | hv
          · rw [hnP v hv]
            exact subset_DS (T z₀ ov0 e₁) (Set.mem_insert_of_mem _ ⟨.exp u, hK_in_e₁, rfl⟩)
          · rw [hgerm_P]
            exact (DS (T z₀ ov0 e₁)).mul_mem
              (subset_DS (T z₀ ov0 e₁) (Set.mem_insert_of_mem _ ⟨.root k a, hrb_in_e₁, rfl⟩))
              (zpow_mem (subset_DS (T z₀ ov0 e₁)
                (Set.mem_insert_of_mem _ ⟨.exp u, hK_in_e₁, rfl⟩)) _)
          · have hvK := nodes_npowU_sub (.exp u) m hv
            simp only [UE.nodes, hun, List.nil_append, List.mem_singleton] at hvK
            rw [hvK]
            exact subset_DS _ (Set.mem_insert_of_mem _ ⟨.exp u, hK_in_e₁, rfl⟩)
      · have hrepl : replRootU n b rep (.root k a) = .root k (replRootU n b rep a) := by
          simp [replRootU, hmatch]
        rw [hrepl] at hgw hs2 ⊢
        obtain ⟨ga, fa, a1, a2⟩ := ih hgw.1
          (fun _ h ↦ hs1 _ (List.mem_append_left _ h))
          (fun _ h ↦ hs2 _ (List.mem_append_left _ h))
        have h0 := fa.eq_of_nhds
        have hfr : fv ov0 (.root k (replRootU n b rep a)) =ᶠ[𝓝 z₀] fv ov0 (.root k a) := by
          filter_upwards [fa] with z hz; simp [fv, hz]
        refine ⟨⟨ga, hgw.2.1, ?_⟩, hfr, fun s hs ↦ ?_, fun v hv ↦ ?_⟩
        · rcases hgw.2.2 with ⟨han, hsl⟩ | ⟨c, hcst⟩
          · exact Or.inl ⟨han.congr fa, by rwa [← h0]⟩
          · exact Or.inr ⟨c, replRootU_eq_cst hcst⟩
        · rcases List.mem_append.mp hs with hs | hs
          · exact a1 s hs
          · rw [List.mem_singleton.mp hs, ← ρM_congr_nhds hfr]
            exact subset_DS _ (Set.mem_insert_of_mem _
              ⟨.root k (replRootU n b rep a),
                hs2 _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩)
        · rcases List.mem_append.mp hv with hv | hv
          · exact a2 v hv
          · rw [List.mem_singleton.mp hv, ρM_congr_nhds hfr]
            exact subset_DS _ (Set.mem_insert_of_mem _
              ⟨.root k a, hs1 _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩)
  obtain ⟨hg_e₁, hfv_eq, h₁₂, h₂₁⟩ := hwalk e₁ hg (fun _ h ↦ h) (fun _ h ↦ h)
  have hDS : DS (T z₀ ov0 e₁) = DS (T z₀ ov0 e₂) := by
    refine DS_eq_of_mem ?_ ?_
    · rintro t (rfl | ⟨s, hs, rfl⟩)
      · exact subset_DS _ (Set.mem_insert _ _)
      · exact h₁₂ s hs
    · rintro t (rfl | ⟨v, hv, rfl⟩)
      · exact subset_DS _ (Set.mem_insert _ _)
      · exact h₂₁ v hv
  refine ⟨hg_e₁, hfv_eq, hei_congr_DS hDS (gR z₀ ov0 e₁) (gR z₀ ov0 e₂) ?_⟩
  rw [gR_coe e₁ hg_e₁, gR_coe e₂ hg, mk_eq_mk]
  exact hfv_eq.symm.filter_mono nhdsWithin_le_nhds

end Uni.RM

