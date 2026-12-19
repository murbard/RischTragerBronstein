import RischTragerBronstein.Mixed.ReadField
import RischTragerBronstein.Mixed.StepExt

/-!
# Exponential germ steps over a differential subfield (a172)

When `S₁, S₂ ⊆ Mer z₀` satisfy `DS S₁ ≤ DS S₂` and `DS S₂` is generated over `DS S₁` by a finite
list of exponential germs `exp(p(z))` (`p ∈ ℂ[X]`), an element `f₁ ∈ DF S₁` has an elementary
integral over `DF S₁` iff its image `f₂ ∈ DF S₂` has one over `DF S₂` (`hei_DS_of_expPolySteps`),
by `Differential.hei_iff_steps`.

Used for the germ-field equivalences of `a169RootExpText` (`exp((k z + d)/n)` adjoined),
`a162ExpConstText` (`exp(z/m)` adjoined), and `tDecideSN_real`/`tDecideSA_real` (`exp(i β(z))`
adjoined).

No axiom: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Filter Topology Set Polynomial Differential IntermediateField
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false

noncomputable section

namespace Uni.RM

/-- The germ at `z₀` of the polynomial `p ∈ ℂ[X]`. -/
def polyM (z₀ : ℂ) (p : ℂ[X]) : Mer z₀ :=
  mk (fun z ↦ p.eval z) (((Polynomial.differentiable p).analyticAt z₀).meromorphicAt)

/-- The germ at `z₀` of `exp(p(z))` (`p ∈ ℂ[X]`). -/
def expPolyM (z₀ : ℂ) (p : ℂ[X]) : Mer z₀ :=
  mk (fun z ↦ Complex.exp (p.eval z))
    (((Polynomial.differentiable p).analyticAt z₀).cexp.meromorphicAt)

lemma polyM_mem {z₀ : ℂ} {S : Set (Mer z₀)} (hx : xM z₀ ∈ DS S) (p : ℂ[X]) :
    polyM z₀ p ∈ DS S := by
  refine Polynomial.induction_on' p (fun q₁ q₂ h₁ h₂ ↦ ?_) (fun n c ↦ ?_)
  · have heq : polyM z₀ (q₁ + q₂) = polyM z₀ q₁ + polyM z₀ q₂ := by
      rw [polyM, polyM, polyM, mk_add, mk_eq_mk]
      exact Eventually.of_forall fun z ↦ Polynomial.eval_add
    rw [heq]
    exact (DS S).add_mem h₁ h₂
  · have heq : polyM z₀ (Polynomial.monomial n c) =
        algebraMap ℂ (Mer z₀) c * (xM z₀) ^ n := by
      rw [polyM, algebraMap_eq, xM, mk_pow, mk_mul, mk_eq_mk]
      exact Eventually.of_forall fun z ↦ by simp [Polynomial.eval_monomial]
    rw [heq]
    exact (DS S).mul_mem ((DS S).algebraMap_mem c) (pow_mem hx n)

lemma expPolyM_ne (z₀ : ℂ) (p : ℂ[X]) : expPolyM z₀ p ≠ 0 := by
  intro h
  rw [expPolyM, mk_zero, mk_eq_mk] at h
  obtain ⟨z, hz⟩ := h.exists
  exact Complex.exp_ne_zero _ hz

lemma polyM_deriv (z₀ : ℂ) (p : ℂ[X]) :
    (polyM z₀ p)′ = polyM z₀ (Polynomial.derivative p) := by
  rw [polyM, polyM, deriv_mk, mk_eq_mk]
  exact Eventually.of_forall fun z ↦ (p.hasDerivAt z).deriv

lemma expPolyM_deriv (z₀ : ℂ) (p : ℂ[X]) :
    (expPolyM z₀ p)′ = polyM z₀ (Polynomial.derivative p) * expPolyM z₀ p := by
  rw [expPolyM, polyM, deriv_mk, mk_mul, mk_eq_mk]
  exact Eventually.of_forall fun z ↦ by
    simp only [Pi.mul_apply]
    rw [((p.hasDerivAt z).cexp).deriv, mul_comm]

lemma expPolyM_deriv_polyM (z₀ : ℂ) (p : ℂ[X]) :
    (expPolyM z₀ p)′ = (polyM z₀ p)′ * expPolyM z₀ p := by
  rw [polyM_deriv]
  exact expPolyM_deriv z₀ p

/-- Monotonicity of `DS`: `S₁ ⊆ DS S₂` implies `DS S₁ ≤ DS S₂`. -/
lemma DS_le_of_mem {z₀ : ℂ} {S₁ S₂ : Set (Mer z₀)} (h : ∀ t ∈ S₁, t ∈ DS S₂) :
    DS S₁ ≤ DS S₂ := by
  have hd : ∀ a : Mer z₀, (RingHom.id (Mer z₀) a)′ =
      algebraMap ℂ (Mer z₀) 1 * RingHom.id (Mer z₀) a′ := by
    intro a; rw [map_one, one_mul]; rfl
  exact fun a ha ↦ map_DS (RingHom.id _) (fun _ ↦ rfl) 1 one_ne_zero hd S₁ S₂ h a ha

universe u in
lemma stepTop_le {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E]
    (N : IntermediateField Kc E) :
    ∀ (l : List (E × E)) (F : IntermediateField N E), F ≤ Differential.stepTop F l
  | [], _ => le_rfl
  | _ :: r, _ => le_sup_left.trans (stepTop_le N r _)

universe u in
lemma mem_stepTop_fst {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E]
    (N : IntermediateField Kc E) :
    ∀ (l : List (E × E)) (F : IntermediateField N E) {p : E × E},
      p ∈ l → p.1 ∈ Differential.stepTop F l
  | [], _, _, h => by cases h
  | q :: r, F, p, h => by
    rcases List.mem_cons.mp h with rfl | h
    · refine stepTop_le N r _ ?_
      exact (le_sup_right : IntermediateField.adjoin N {p.1, p.2} ≤ _)
        (IntermediateField.subset_adjoin N _ (Set.mem_insert _ _))
    · exact mem_stepTop_fst N r _ h

/-- **Exponential germ steps preserve elementary integrability**: if `DS S₁ ≤ DS S₂` (`h₁₂`),
`xM z₀ ∈ DS S₁` (`hx₁`), every `expPolyM z₀ p` (`p ∈ ps`) lies in `DS S₂` (`hps`), and every
generator in `S₂` lies in the field generated over `DS S₁` by `{expPolyM z₀ p | p ∈ ps}` (`h₂₁`),
then `f₁ : DF S₁` and `f₂ : DF S₂` with equal germs have the same elementary integrability. -/
theorem hei_DS_of_expPolySteps {z₀ : ℂ} {S₁ S₂ : Set (Mer z₀)} (ps : List ℂ[X])
    (hx₁ : xM z₀ ∈ DS S₁) (h₁₂ : ∀ t ∈ S₁, t ∈ DS S₂)
    (hps : ∀ p ∈ ps, expPolyM z₀ p ∈ DS S₂)
    (h₂₁ : ∀ t ∈ S₂, t ∈ IntermediateField.adjoin ℂ
      ((DS S₁ : Set (Mer z₀)) ∪ {w | ∃ p ∈ ps, w = expPolyM z₀ p}))
    (f₁ : DF S₁) (f₂ : DF S₂) (hf : (f₁ : Mer z₀) = (f₂ : Mer z₀)) :
    HasElementaryIntegral f₁ ↔ HasElementaryIntegral f₂ := by
  letI := cDiff
  haveI := DF_diffAlg S₂
  have hle : DS S₁ ≤ DS S₂ := DS_le_of_mem h₁₂
  let N : IntermediateField ℂ (DF S₂) :=
    { carrier := {a : DF S₂ | (a : Mer z₀) ∈ DS S₁}
      mul_mem' := fun ha hb ↦ (DS S₁).mul_mem ha hb
      add_mem' := fun ha hb ↦ (DS S₁).add_mem ha hb
      algebraMap_mem' := fun c ↦ (DS S₁).algebraMap_mem c
      inv_mem' := fun _ ha ↦ (DS S₁).inv_mem ha }
  have hNc : DerivClosed N := fun a ha ↦ DS_closed S₁ a.1 ha
  letI : Differential N := differentialOfDerivClosed hNc
  let j : DF S₁ →+* N :=
    { toFun := fun a ↦ ⟨⟨a.1, hle a.2⟩, a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hj : ∀ a, (j a)′ = 1 * j a′ := fun a ↦ by rw [one_mul]; rfl
  have hjs : Function.Surjective j := fun b ↦ ⟨⟨b.1.1, b.2⟩, rfl⟩
  have hmap : HasElementaryIntegral (j f₁) ↔ HasElementaryIntegral f₁ :=
    hei_map_scaled j 1 one_ne_zero (Derivation.map_one_eq_zero _) hj hjs f₁
  let stepOf : (p : ℂ[X]) → p ∈ ps → DF S₂ × DF S₂ :=
    fun p hp ↦ (⟨expPolyM z₀ p, hps p hp⟩, 0)
  let gs : List (DF S₂ × DF S₂) := ps.attach.map fun ⟨p, hp⟩ ↦ stepOf p hp
  have hSteps : ∀ (l : List {p // p ∈ ps}) (F : IntermediateField N (DF S₂)),
      Differential.Steps F (l.map fun ⟨p, hp⟩ ↦ stepOf p hp) := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons q r ih =>
      intro F
      refine ⟨?_, ih _⟩
      have ha₁ : polyM z₀ q.1 ∈ DS S₁ := polyM_mem hx₁ q.1
      let aN : N := ⟨⟨polyM z₀ q.1, hle ha₁⟩, ha₁⟩
      refine Or.inl ⟨rfl, Or.inl ⟨algebraMap N (DF S₂) aN, F.algebraMap_mem aN, ?_, ?_⟩⟩
      · apply Subtype.ext
        change (expPolyM z₀ q.1)′ = (polyM z₀ q.1)′ * expPolyM z₀ q.1
        exact expPolyM_deriv_polyM z₀ q.1
      · intro h0
        exact expPolyM_ne z₀ q.1 (congrArg Subtype.val h0)
  have htop : ∀ z : DF S₂, z ∈ Differential.stepTop (⊥ : IntermediateField N (DF S₂)) gs := by
    set K := Differential.stepTop (⊥ : IntermediateField N (DF S₂)) gs
    let MK : IntermediateField ℂ (Mer z₀) := (K.restrictScalars ℂ).map (DS S₂).val
    set U : Set (Mer z₀) := (DS S₁ : Set (Mer z₀)) ∪ {w | ∃ p ∈ ps, w = expPolyM z₀ p}
    have hU : U ⊆ (MK : Set (Mer z₀)) := by
      rintro w (hw | ⟨p, hp, rfl⟩)
      · let wN : N := ⟨⟨w, hle hw⟩, hw⟩
        have hwK : (wN : DF S₂) ∈ K :=
          stepTop_le N gs ⊥ ((⊥ : IntermediateField N (DF S₂)).algebraMap_mem wN)
        exact ⟨(wN : DF S₂), hwK, rfl⟩
      · have hmem : stepOf p hp ∈ gs :=
          List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩
        have hwK : (⟨expPolyM z₀ p, hps p hp⟩ : DF S₂) ∈ K := mem_stepTop_fst N gs ⊥ hmem
        exact ⟨⟨expPolyM z₀ p, hps p hp⟩, hwK, rfl⟩
    set A := IntermediateField.adjoin ℂ U
    have hAMK : A ≤ MK := IntermediateField.adjoin_le_iff.mpr hU
    have hAd : ∀ u ∈ U, u′ ∈ A := by
      rintro u (hu | ⟨p, hp, rfl⟩)
      · exact IntermediateField.subset_adjoin ℂ U (Or.inl (DS_closed S₁ u hu))
      · rw [expPolyM_deriv]
        exact A.mul_mem
          (IntermediateField.subset_adjoin ℂ U (Or.inl (polyM_mem hx₁ p.derivative)))
          (IntermediateField.subset_adjoin ℂ U (Or.inr ⟨p, hp, rfl⟩))
    have hDS_A : DS S₂ ≤ A := sInf_le ⟨h₂₁, deriv_mem_adjoin U hAd⟩
    intro z
    obtain ⟨w, hwK, hwz⟩ := hAMK (hDS_A z.2)
    have : w = z := Subtype.ext hwz
    rwa [← this]
  have hst := Differential.hei_iff_steps N hNc gs (hSteps ps.attach ⊥) htop (j f₁)
  have hjf : ((j f₁ : N) : DF S₂) = f₂ := Subtype.ext hf
  rw [hjf] at hst
  exact hmap.symm.trans hst.symm

/-- Linear case `p(z) = d + k z` (`dk = (d, k) : ℚ × ℚ`). -/
def linPolyC (dk : ℚ × ℚ) : ℂ[X] := C (dk.1 : ℂ) + C (dk.2 : ℂ) * X

lemma expPolyM_lin (z₀ : ℂ) (dk : ℚ × ℚ) :
    expPolyM z₀ (linPolyC dk) =
      mk (fun z ↦ Complex.exp ((dk.1 : ℂ) + (dk.2 : ℂ) * z))
        ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).cexp.meromorphicAt) := by
  rw [expPolyM, mk_eq_mk]
  exact Eventually.of_forall fun z ↦ by simp [linPolyC]

end Uni.RM
