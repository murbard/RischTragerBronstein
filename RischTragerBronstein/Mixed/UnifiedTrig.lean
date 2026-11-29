import RischTragerBronstein.Mixed.UnifiedConst
import RischTragerBronstein.Elementary.AlgDeriv

/-!
# Sines and cosines under the one statement

`UT`: expressions built from expressions of `UE` and from the sines and the cosines of the
multiples `k b` of one argument `b : UE` (their values by the addition formulas). In a differential field `E` they are realized by two elements `S`, `C` with
`S′ = b′ C`, `C′ = −b′ S`, `S² + C² = 1`.

`UT.read b e : UE` is the expression in which `sin b = (τ − 1/τ)/(2κ)`, `cos b = (τ + 1/τ)/2`,
`τ = exp(κ b)`, `κ = root(−1, 2)`. `runTrig_spec`: an answer of `uRun0` on the reading is the
decision for the value of `e` in `E`. The proof realizes the reading in the finite extension
`E(i)` (inside an algebraic closure of `E`, with `τ = C + i S`); integrability is the same over
a finite extension (`hasElementaryIntegral_elementary_iff`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- Expressions with the sine and the cosine of one argument. -/
inductive UT : Type
  | u (e : UE) : UT
  | add (a b : UT) : UT
  | mul (a b : UT) : UT
  | neg (a : UT) : UT
  | inv (a : UT) : UT
  | sinK (k : ℕ) : UT
  | cosK (k : ℕ) : UT
  deriving DecidableEq, Repr, Inhabited

namespace UT

/-- `(cos(k b), sin(k b))` from `C = cos b`, `S = sin b`, by the addition formulas. -/
def csK {E : Type*} [Field E] (S C : E) : ℕ → E × E
  | 0 => (1, 0)
  | k + 1 => ((csK S C k).1 * C - (csK S C k).2 * S, (csK S C k).2 * C + (csK S C k).1 * S)

/-- `tᵏ`. -/
def upow (t : UE) : ℕ → UE
  | 0 => .cst 1
  | k + 1 => .mul (upow t k) t

lemma upow_nodes (t : UE) : ∀ (k : ℕ), ∀ s ∈ (upow t k).nodes, s ∈ t.nodes
  | 0, s, hs => by cases hs
  | k + 1, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · exact upow_nodes t k s h
    · exact h

lemma upow_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (t : UE) :
    ∀ k : ℕ, UE.val x ρ (upow t k) = UE.val x ρ t ^ k
  | 0 => by simp [upow, UE.val]
  | k + 1 => by rw [upow, UE.val, upow_val x ρ t k, pow_succ]

/-- The value, `S` and `C` being the values of the sine and of the cosine of the argument;
those of its multiples by the addition formulas. -/
noncomputable def val {E : Type*} [Field E] (x : E) (ρ : UE → E) (S C : E) : UT → E
  | .u e => UE.val x ρ e
  | .add a b => val x ρ S C a + val x ρ S C b
  | .mul a b => val x ρ S C a * val x ρ S C b
  | .neg a => -val x ρ S C a
  | .inv a => (val x ρ S C a)⁻¹
  | .sinK k => (csK S C k).2
  | .cosK k => (csK S C k).1

/-- `i`, the node `root(−1, 2)`. -/
def kap : UE := .root 2 (.cst (-1))

/-- `exp(i b)`. -/
def tau (b : UE) : UE := .exp (.mul kap b)

/-- **The reading**: `sin b = (τ − 1/τ)/(2i)`, `cos b = (τ + 1/τ)/2`, `τ = exp(i b)`. -/
def read (b : UE) : UT → UE
  | .u e => e
  | .add a c => .add (read b a) (read b c)
  | .mul a c => .mul (read b a) (read b c)
  | .neg a => .neg (read b a)
  | .inv a => .inv (read b a)
  | .sinK k =>
    .mul (.add (upow (tau b) k) (.neg (.inv (upow (tau b) k)))) (.inv (.mul (.cst 2) kap))
  | .cosK k => .mul (.add (upow (tau b) k) (.inv (upow (tau b) k))) (.cst (1 / 2))

/-- The parts without sine and cosine. -/
def core : UT → UE
  | .u e => e
  | .add a c => .add (core a) (core c)
  | .mul a c => .mul (core a) (core c)
  | .neg a => core a
  | .inv a => core a
  | .sinK _ => .cst 0
  | .cosK _ => .cst 0

/-- An expression of `UE` whose nodes are those of the argument and of the parts. -/
def shadow (b : UE) (e : UT) : UE := .add b (core e)

end UT

/-- The nodes of a node of `w` are nodes of `w`. -/
lemma nodes_sub : ∀ (w s : UE), s ∈ w.nodes → ∀ r ∈ s.nodes, r ∈ w.nodes
  | .x, s, hs, _, _ => by cases hs
  | .cst _, s, hs, _, _ => by cases hs
  | .add a b, s, hs, r, hr => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (nodes_sub a s h r hr)
    · exact List.mem_append_right _ (nodes_sub b s h r hr)
  | .mul a b, s, hs, r, hr => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (nodes_sub a s h r hr)
    · exact List.mem_append_right _ (nodes_sub b s h r hr)
  | .neg a, s, hs, r, hr => nodes_sub a s hs r hr
  | .inv a, s, hs, r, hr => nodes_sub a s hs r hr
  | .root n a, s, hs, r, hr => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (nodes_sub a s h r hr)
    · rw [List.mem_singleton.mp h] at hr
      exact hr
  | .exp a, s, hs, r, hr => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (nodes_sub a s h r hr)
    · rw [List.mem_singleton.mp h] at hr
      exact hr
  | .log a, s, hs, r, hr => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (nodes_sub a s h r hr)
    · rw [List.mem_singleton.mp h] at hr
      exact hr
  | .atan a, s, hs, r, hr => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (nodes_sub a s h r hr)
    · rw [List.mem_singleton.mp h] at hr
      exact hr

lemma core_nodes_read (b : UE) : ∀ (e : UT), ∀ s ∈ (e.core).nodes, s ∈ (e.read b).nodes
  | .u _, s, hs => hs
  | .add a c, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (core_nodes_read b a s h)
    · exact List.mem_append_right _ (core_nodes_read b c s h)
  | .mul a c, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (core_nodes_read b a s h)
    · exact List.mem_append_right _ (core_nodes_read b c s h)
  | .neg a, s, hs => core_nodes_read b a s hs
  | .inv a, s, hs => core_nodes_read b a s hs
  | .sinK _, s, hs => by cases hs
  | .cosK _, s, hs => by cases hs

lemma kap_nodes (s : UE) (hs : s ∈ UT.kap.nodes) : s = UT.kap := by
  simpa [UT.kap, UE.nodes] using hs

lemma tau_nodes (b s : UE) (hs : s ∈ (UT.tau b).nodes) :
    s = UT.kap ∨ s = UT.tau b ∨ s ∈ b.nodes := by
  simp only [UT.tau, UE.nodes, List.mem_append, List.mem_singleton] at hs
  rcases hs with (h | h) | h
  · exact Or.inl (kap_nodes s h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

lemma read_nodes (b : UE) : ∀ (e : UT), ∀ s ∈ (e.read b).nodes,
    s = UT.kap ∨ s = UT.tau b ∨ s ∈ b.nodes ∨ s ∈ (e.core).nodes
  | .u _, s, hs => Or.inr (Or.inr (Or.inr hs))
  | .add a c, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · rcases read_nodes b a s h with h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (List.mem_append_left _ h1)))
    · rcases read_nodes b c s h with h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (List.mem_append_right _ h1)))
  | .mul a c, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · rcases read_nodes b a s h with h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (List.mem_append_left _ h1)))
    · rcases read_nodes b c s h with h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (List.mem_append_right _ h1)))
  | .neg a, s, hs => read_nodes b a s hs
  | .inv a, s, hs => read_nodes b a s hs
  | .sinK k, s, hs => by
    have hP : ∀ r ∈ (UT.upow (UT.tau b) k).nodes, r = UT.kap ∨ r = UT.tau b ∨ r ∈ b.nodes :=
      fun r hr ↦ tau_nodes b r (UT.upow_nodes _ k r hr)
    simp only [UT.read, UE.nodes, List.mem_append, List.not_mem_nil, false_or] at hs
    rcases hs with (h | h) | h
    · rcases hP s h with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
    · rcases hP s h with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inl (kap_nodes s h)
  | .cosK k, s, hs => by
    have hP : ∀ r ∈ (UT.upow (UT.tau b) k).nodes, r = UT.kap ∨ r = UT.tau b ∨ r ∈ b.nodes :=
      fun r hr ↦ tau_nodes b r (UT.upow_nodes _ k r hr)
    simp only [UT.read, UE.nodes, List.mem_append, List.not_mem_nil, or_false] at hs
    rcases hs with h | h
    · rcases hP s h with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
    · rcases hP s h with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))

/-- The value in an extension, when the nodes have the image values. -/
lemma val_map {E M : Type*} [Field E] [Field M] (φ : E →+* M) (x : E) (ρ : UE → E)
    (ρ' : UE → M) :
    ∀ w : UE, (∀ s ∈ w.nodes, ρ' s = φ (ρ s)) → UE.val (φ x) ρ' w = φ (UE.val x ρ w)
  | .x, _ => rfl
  | .cst q, _ => (map_ratCast φ q).symm
  | .add a b, h => by
    rw [UE.val, UE.val, map_add, val_map φ x ρ ρ' a (fun s hs ↦ h s (List.mem_append_left _ hs)),
      val_map φ x ρ ρ' b (fun s hs ↦ h s (List.mem_append_right _ hs))]
  | .mul a b, h => by
    rw [UE.val, UE.val, map_mul, val_map φ x ρ ρ' a (fun s hs ↦ h s (List.mem_append_left _ hs)),
      val_map φ x ρ ρ' b (fun s hs ↦ h s (List.mem_append_right _ hs))]
  | .neg a, h => by rw [UE.val, UE.val, map_neg, val_map φ x ρ ρ' a h]
  | .inv a, h => by rw [UE.val, UE.val, map_inv₀, val_map φ x ρ ρ' a h]
  | .root n a, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .exp a, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .log a, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .atan a, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))

/-- **The run for an expression with the sine and the cosine of `b`**: a certificate of
`uRun0` on the reading. The nodes `i` and `exp(i b)` of the reading must not be nodes of the
expression itself, and `exp(i b)` must occur. -/
def runTrigG (D : UE → Option Bool) (b : UE) (e : UT) : Option Bool :=
  if decide (UT.kap ∉ (e.shadow b).nodes) && decide (UT.tau b ∉ (e.shadow b).nodes) &&
      decide (UT.tau b ∈ (e.read b).nodes) then D (e.read b)
  else none

/-- `runTrigG` with a certificate of `uRun0`. -/
def runTrig (c : UCert0) (b : UE) (e : UT) : Option Bool := runTrigG (uRun0 c) b e

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the finite extension E(i)
/-- **Sines and cosines.** An answer of `runTrig` is the decision for the value of `e`, in
every differential field generated over its constants by `x`, the values `S`, `C` of the sine
and of the cosine of `b` (`S′ = b′ C`, `C′ = −b′ S`, `S² + C² = 1`) and the values of the other
nodes. -/
theorem runTrigG_spec (D : UE → Option Bool)
    (hD : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → Realizes x ρ e₀ → Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (b : UE) (e : UT) (ans : Bool)
    (h : runTrigG D b e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  classical
  unfold runTrigG at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hκn, hτn⟩, hτm⟩ := hchk
  -- `i` in the algebraic closure
  obtain ⟨i, hi⟩ : ∃ i : AlgebraicClosure E, i ^ 2 = -1 :=
    IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0] at hi
    norm_num at hi
  have hi' : i′ = 0 := by
    have h1 : (i ^ 2)′ = 0 := by rw [hi]; simp
    rw [Derivation.leibniz_pow] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have h3 : ((2 : ℕ) : AlgebraicClosure E) * i ^ (2 - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by norm_num)) (pow_ne_zero _ hi0)
    have h2 : ((2 : ℕ) : AlgebraicClosure E) * i ^ (2 - 1) * i′ = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left h3
  have hMc : DerivClosed (adjoin E ({i} : Set (AlgebraicClosure E))) := by
    have h := (derivClosed_bot (F := E) (K := AlgebraicClosure E)).adjoin_set {i} (by
      intro w hw
      rw [Set.mem_singleton_iff.mp hw, hi']
      exact zero_mem _)
    rwa [bot_sup_eq] at h
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField E (AlgebraicClosure E),
      M = adjoin E ({i} : Set (AlgebraicClosure E)) := ⟨_, rfl⟩
  have hiM : i ∈ M := by rw [hMdef]; exact mem_adjoin_simple_self E i
  rw [← hMdef] at hMc
  letI : Differential M := differentialOfDerivClosed hMc
  haveI : DifferentialAlgebra M (AlgebraicClosure E) := differentialAlgebra_of_derivClosed hMc
  haveI : DifferentialAlgebra E M :=
    ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := AlgebraicClosure E) k)⟩
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap E M).injective
  haveI : FiniteDimensional E M := by
    rw [hMdef]
    exact adjoin.finiteDimensional (IsIntegral.of_pow (by norm_num : 0 < 2)
      (by rw [hi]; exact isIntegral_one.neg))
  obtain ⟨iM, hiMdef⟩ : ∃ iM : M, iM = ⟨i, hiM⟩ := ⟨_, rfl⟩
  have hiM2 : iM ^ 2 = -1 := by
    apply (algebraMap M (AlgebraicClosure E)).injective
    rw [hiMdef, map_pow, map_neg, map_one]
    exact hi
  have hiM' : iM′ = 0 := by
    apply (algebraMap M (AlgebraicClosure E)).injective
    rw [map_zero, ← deriv_algebraMap, hiMdef]
    exact hi'
  have hiM0 : iM ≠ 0 := by
    intro h0
    rw [h0] at hiM2
    norm_num at hiM2
  -- the images
  obtain ⟨φ, hφ⟩ : ∃ φ : E →+* M, φ = algebraMap E M := ⟨_, rfl⟩
  have hφd : ∀ z : E, (φ z)′ = φ (z′) := fun z ↦ by rw [hφ, deriv_algebraMap]
  obtain ⟨tM, htMdef⟩ : ∃ tM : M, tM = φ C + iM * φ S := ⟨_, rfl⟩
  have hSCM : φ S ^ 2 + φ C ^ 2 = 1 := by rw [← map_pow, ← map_pow, ← map_add, hSC, map_one]
  have htM1 : tM * (φ C - iM * φ S) = 1 := by
    rw [htMdef]
    linear_combination hSCM - φ S ^ 2 * hiM2
  have htM0 : tM ≠ 0 := left_ne_zero_of_mul_eq_one htM1
  have htinv : tM⁻¹ = φ C - iM * φ S := (eq_inv_of_mul_eq_one_right htM1).symm
  have htM' : tM′ = iM * φ ((UE.val x ρ b)′) * tM := by
    rw [htMdef, map_add, Derivation.leibniz, hiM', smul_zero, add_zero, smul_eq_mul, hφd, hφd,
      hS, hCd, map_neg, map_mul, map_mul]
    linear_combination (-(φ ((UE.val x ρ b)′) * φ S)) * hiM2
  -- the values of the nodes in `M`
  obtain ⟨ρ', hρ'def⟩ : ∃ ρ' : UE → M, ρ' = fun s ↦
      if s = UT.kap then iM else if s = UT.tau b then tM else φ (ρ s) := ⟨_, rfl⟩
  have hκτ : UT.kap ≠ UT.tau b := by
    intro h0
    cases h0
  have hρ'κ : ρ' (.root 2 (.cst (-1))) = iM := by
    rw [hρ'def]
    exact if_pos rfl
  have hρ'τ : ρ' (.exp (.mul (.root 2 (.cst (-1))) b)) = tM := by
    rw [hρ'def]
    change (if UT.tau b = UT.kap then iM else if UT.tau b = UT.tau b then tM else _) = tM
    rw [if_neg (fun h0 ↦ hκτ h0.symm), if_pos rfl]
  have hρ'sh : ∀ s ∈ (e.shadow b).nodes, ρ' s = φ (ρ s) := fun s hs ↦ by
    rw [hρ'def]
    change (if s = UT.kap then iM else if s = UT.tau b then tM else φ (ρ s)) = φ (ρ s)
    rw [if_neg (fun (h0 : s = UT.kap) ↦ hκn (h0 ▸ hs)),
      if_neg (fun (h0 : s = UT.tau b) ↦ hτn (h0 ▸ hs))]
  have hvalmap : ∀ w : UE, (∀ s ∈ w.nodes, s ∈ (e.shadow b).nodes) →
      UE.val (φ x) ρ' w = φ (UE.val x ρ w) :=
    fun w hw ↦ val_map φ x ρ ρ' w (fun s hs ↦ hρ'sh s (hw s hs))
  have hbsub : ∀ s ∈ b.nodes, s ∈ (e.shadow b).nodes := fun s hs ↦ List.mem_append_left _ hs
  have hcsub : ∀ s ∈ (e.core).nodes, s ∈ (e.shadow b).nodes :=
    fun s hs ↦ List.mem_append_right _ hs
  have hrn : ∀ s ∈ (e.read b).nodes, s = UT.kap ∨ s = UT.tau b ∨ s ∈ (e.shadow b).nodes :=
    fun s hs ↦ by
      rcases read_nodes b e s hs with h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (hbsub s h1))
      · exact Or.inr (Or.inr (hcsub s h1))
  have hsubn : ∀ s ∈ (e.shadow b).nodes, ∀ r ∈ s.nodes, r ∈ (e.shadow b).nodes :=
    fun s hs r hr ↦ nodes_sub _ s hs r hr
  have hshr : ∀ s ∈ (e.shadow b).nodes, s ∈ (e.read b).nodes := fun s hs ↦ by
    rcases List.mem_append.mp hs with h1 | h1
    · refine nodes_sub _ (UT.tau b) hτm s ?_
      simp only [UT.tau, UE.nodes, List.mem_append]
      exact Or.inl (Or.inr h1)
    · exact core_nodes_read b e s h1
  -- the reading is realized in `M`
  have hR' : Realizes (φ x) ρ' (e.read b) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n a hmem
      rcases hrn _ hmem with h1 | h1 | h1
      · obtain ⟨rfl, rfl⟩ : n = 2 ∧ a = .cst (-1) := by
          simpa [UT.kap] using h1
        rw [hρ'κ, hiM2]
        simp [UE.val]
      · cases h1
      · rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr)),
          ← map_pow, hR.1 n a h1]
    · intro a hmem
      rcases hrn _ hmem with h1 | h1 | h1
      · cases h1
      · obtain rfl : a = .mul (.root 2 (.cst (-1))) b := by
          simpa [UT.tau, UT.kap] using h1
        have e2 : UE.val (φ x) ρ' (.mul (.root 2 (.cst (-1))) b) = iM * φ (UE.val x ρ b) := by
          rw [UE.val, hvalmap b hbsub]
          change ρ' (.root 2 (.cst (-1))) * _ = _
          rw [hρ'κ]
        rw [hρ'τ, e2]
        refine ⟨?_, htM0⟩
        rw [Derivation.leibniz, hiM', smul_zero, add_zero, smul_eq_mul, hφd, htM']
      · obtain ⟨hd, hne⟩ := hR.2.1 a h1
        rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr))]
        exact ⟨by rw [hφd, hφd, hd, map_mul],
          fun h0 ↦ hne (φ.injective (by rw [h0, map_zero]))⟩
    · intro a hmem
      rcases hrn _ hmem with h1 | h1 | h1
      · cases h1
      · cases h1
      · obtain ⟨hd, hne⟩ := hR.2.2.1 a h1
        rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr))]
        exact ⟨by rw [hφd, hφd, hd, map_div₀],
          fun h0 ↦ hne (φ.injective (by rw [h0, map_zero]))⟩
    · intro a hmem
      rcases hrn _ hmem with h1 | h1 | h1
      · cases h1
      · cases h1
      · obtain ⟨hd, hne⟩ := hR.2.2.2.1 a h1
        rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr))]
        refine ⟨by rw [hφd, hφd, hd, map_div₀, map_add, map_one, map_pow], fun h0 ↦ hne ?_⟩
        apply φ.injective
        rw [map_zero, map_add, map_one, map_pow]
        exact h0
    · intro q hmem hq1 P hP
      rcases hrn _ hmem with h1 | h1 | h1
      · cases h1
      · cases h1
      · have h2 := hR.2.2.2.2 q h1 hq1 P hP
        rw [hρ'sh _ h1]
        intro h0
        apply h2
        apply φ.injective
        rw [map_zero, ← h0, Polynomial.hom_eval₂,
          Subsingleton.elim (φ.comp (algebraMap ℚ E)) (algebraMap ℚ M)]
  have hC' : ∀ c : constants M, c′ = 0 := fun _ ↦ rfl
  have hconst' : ∀ z : M, z′ = 0 → z ∈ Set.range (algebraMap (constants M) M) :=
    fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
  have hx' : (φ x)′ = 1 := by rw [hφd, hx, map_one]
  -- generation
  have hG' : Gen (constants M) (φ x) ρ' (e.read b) := by
    obtain ⟨Ts, hTs⟩ : ∃ Ts : Subfield M, Ts = (adjoin (constants M)
        (insert (φ x) (ρ' '' {s | s ∈ (e.read b).nodes}))).toSubfield := ⟨_, rfl⟩
    have hcT : ∀ c : M, c′ = 0 → c ∈ Ts := fun c hc ↦ by
      rw [hTs]
      exact (adjoin (constants M) _).algebraMap_mem (⟨c, hc⟩ : constants M)
    have hxT : φ x ∈ Ts := by
      rw [hTs]
      exact subset_adjoin (constants M) _ (Set.mem_insert _ _)
    have hnT : ∀ s ∈ (e.read b).nodes, ρ' s ∈ Ts := fun s hs ↦ by
      rw [hTs]
      exact subset_adjoin (constants M) _ (Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩)
    have hiT : iM ∈ Ts := hcT _ hiM'
    have htT : tM ∈ Ts := by
      have := hnT _ hτm
      rwa [show ρ' (UT.tau b) = tM from hρ'τ] at this
    have hSM : φ S ∈ Ts := by
      have hne : iM + iM ≠ 0 := by
        intro h0
        have : (2 : M) * iM = 0 := by linear_combination h0
        exact hiM0 ((mul_eq_zero.mp this).resolve_left two_ne_zero)
      have hSe : φ S = (tM - tM⁻¹) / (iM + iM) := by
        rw [eq_div_iff hne, htinv, htMdef]
        ring
      rw [hSe]
      exact div_mem (sub_mem htT (inv_mem htT)) (add_mem hiT hiT)
    have hCM : φ C ∈ Ts := by
      have hCe : φ C = tM - iM * φ S := by rw [htMdef]; ring
      rw [hCe]
      exact sub_mem htT (mul_mem hiT hSM)
    have hET : ∀ z : E, φ z ∈ Ts := by
      intro z
      have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
          (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) := hG z
      have hle : Subfield.closure (Set.range (algebraMap Kc E) ∪
          (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) ≤ Ts.comap φ := by
        rw [Subfield.closure_le]
        rintro w (⟨k, rfl⟩ | (hw | hw | hw) | ⟨s, hs, rfl⟩)
        · exact hcT _ (by rw [hφd, deriv_algebraMap, hC, map_zero, map_zero])
        · rw [hw]; exact hxT
        · rw [hw]; exact hSM
        · rw [Set.mem_singleton_iff.mp hw]; exact hCM
        · change φ (ρ s) ∈ Ts
          rw [← hρ'sh s hs]
          exact hnT s (hshr s hs)
      exact hle hz
    rintro ⟨zv, hzv⟩
    have hzM : zv ∈
        Subfield.closure (Set.range (algebraMap E (AlgebraicClosure E)) ∪ {i}) := by
      have h2 : zv ∈ adjoin E ({i} : Set (AlgebraicClosure E)) := by rw [← hMdef]; exact hzv
      exact h2
    have hle : Subfield.closure (Set.range (algebraMap E (AlgebraicClosure E)) ∪ {i}) ≤
        Ts.map (algebraMap M (AlgebraicClosure E)) := by
      rw [Subfield.closure_le]
      rintro w (⟨k, rfl⟩ | hw)
      · exact ⟨φ k, hET k, by rw [hφ]; rfl⟩
      · rw [Set.mem_singleton_iff.mp hw]
        exact ⟨iM, hiT, by rw [hiMdef]; rfl⟩
    obtain ⟨z', hz'T, hz'⟩ := hle hzM
    have hzz : z' = ⟨zv, hzv⟩ := Subtype.ext hz'
    rw [hzz, hTs] at hz'T
    exact hz'T
  have key := hD (e.read b) ans h _ _ hC' hconst' (φ x) ρ' hx' hR' hG'
  -- the multiples of the argument
  have hcs1 : ∀ k : ℕ, (UT.csK S C k).2 ^ 2 + (UT.csK S C k).1 ^ 2 = 1 := by
    intro k
    induction k with
    | zero => simp [UT.csK]
    | succ k ih =>
      simp only [UT.csK]
      linear_combination (S ^ 2 + C ^ 2) * ih + hSC
  have hpow : ∀ k : ℕ, tM ^ k = φ (UT.csK S C k).1 + iM * φ (UT.csK S C k).2 := by
    intro k
    induction k with
    | zero => simp [UT.csK]
    | succ k ih =>
      rw [pow_succ, ih, htMdef]
      simp only [UT.csK, map_sub, map_add, map_mul]
      linear_combination (φ (UT.csK S C k).2 * φ S) * hiM2
  have hpowinv : ∀ k : ℕ, (tM ^ k)⁻¹ = φ (UT.csK S C k).1 - iM * φ (UT.csK S C k).2 := by
    intro k
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    have h1 : φ (UT.csK S C k).2 ^ 2 + φ (UT.csK S C k).1 ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, hcs1 k, map_one]
    rw [hpow k]
    linear_combination h1 - φ (UT.csK S C k).2 ^ 2 * hiM2
  -- the value of the reading
  have hv : ∀ e' : UT, (∀ s ∈ (e'.core).nodes, s ∈ (e.shadow b).nodes) →
      UE.val (φ x) ρ' (e'.read b) = φ (e'.val x ρ S C) := by
    intro e'
    induction e' with
    | u w => intro hw; exact hvalmap w hw
    | add a c iha ihc =>
      intro hw
      simp only [UT.read, UT.val, UE.val, map_add]
      rw [iha (fun s hs ↦ hw s (List.mem_append_left _ hs)),
        ihc (fun s hs ↦ hw s (List.mem_append_right _ hs))]
    | mul a c iha ihc =>
      intro hw
      simp only [UT.read, UT.val, UE.val, map_mul]
      rw [iha (fun s hs ↦ hw s (List.mem_append_left _ hs)),
        ihc (fun s hs ↦ hw s (List.mem_append_right _ hs))]
    | neg a iha =>
      intro hw
      simp only [UT.read, UT.val, UE.val, map_neg]
      rw [iha hw]
    | inv a iha =>
      intro hw
      simp only [UT.read, UT.val, UE.val, map_inv₀]
      rw [iha hw]
    | sinK k =>
      intro _
      simp only [UT.read, UE.val, UT.val, UT.upow_val, UT.tau, UT.kap, hρ'κ, hρ'τ]
      have h2 : ((2 : ℚ) : M) * iM ≠ 0 := mul_ne_zero (by norm_num) hiM0
      rw [hpowinv, hpow, mul_inv_eq_iff_eq_mul₀ h2]
      push_cast
      ring
    | cosK k =>
      intro _
      simp only [UT.read, UE.val, UT.val, UT.upow_val, UT.tau, UT.kap, hρ'κ, hρ'τ]
      rw [hpowinv, hpow]
      push_cast
      ring
  rw [hv e hcsub] at key
  rw [hφ] at key
  exact key.trans
    (hasElementaryIntegral_elementary_iff isElementaryExtension_of_finiteDimensional _)

/-- **Sines and cosines** with a certificate of `uRun0` (`runTrigG_spec`). -/
theorem runTrig_spec (c : UCert0) (b : UE) (e : UT) (ans : Bool)
    (h : runTrig c b e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigG_spec (uRun0 c) (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
    uRun0_spec c e₀ ans h hC' hc' x' ρ' hx' hR' hG') b e ans h hC x ρ S C hx hR hS hCd hSC hG

/-- **The decision of an expression with the sine and the cosine of `b`**, a function of the
expression alone: the certificate that `uAuto0` reads from the reading, then the reduction of a
constant factor. -/
def tDecide (b : UE) (e : UT) : Option Bool :=
  ((uAuto0 (e.read b)).bind fun c ↦ runTrig c b e).orElse fun _ ↦
    (autoConstMul (e.read b)).bind fun c ↦ runTrig c b e

/-- **`tDecide` is correct.** -/
theorem tDecide_spec (b : UE) (e : UT) (ans : Bool) (h : tDecide b e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecide at h
  rcases h1 : (uAuto0 (e.read b)).bind fun c ↦ runTrig c b e with _ | d
  · rw [h1] at h
    obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact runTrig_spec c b e ans h hC x ρ S C hx hR hS hCd hSC hG
  · rw [h1] at h
    obtain rfl := Option.some.inj h
    obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.mp h1
    exact runTrig_spec c b e _ h hC x ρ S C hx hR hS hCd hSC hG

/-! ### Exponentials of the multiples of one argument

`UP`: expressions built from expressions of `UE` and from `exp(k a)`, `k ≥ 1`, whose value is
the `k`-th power of the value of the node `exp a`. The reading replaces `exp(k a)` by the
product; its value is the value of the expression (`UP.read_val`), so the decisions of the
reading are decisions for the expression (`pRun_spec`). -/

/-- Expressions with the exponentials of the multiples of one argument; `expK k` is
`exp((k + 1) a)`. Roots and logarithms of such expressions are nodes. -/
inductive UP : Type
  | u (e : UE) : UP
  | add (a b : UP) : UP
  | mul (a b : UP) : UP
  | neg (a : UP) : UP
  | inv (a : UP) : UP
  | expK (k : ℕ) : UP
  | root (n : ℕ) (a : UP) : UP
  | log (a : UP) : UP
  deriving DecidableEq, Repr, Inhabited

namespace UP

/-- **The reading**: `exp((k + 1) a)` as a product of `k + 1` factors `exp a`. -/
def read (a : UE) : UP → UE
  | .u e => e
  | .add p q => .add (read a p) (read a q)
  | .mul p q => .mul (read a p) (read a q)
  | .neg p => .neg (read a p)
  | .inv p => .inv (read a p)
  | .expK k => UT.upow (.exp a) (k + 1)
  | .root n p => .root n (read a p)
  | .log p => .log (read a p)

/-- The value: `exp((k + 1) a)` is the `(k + 1)`-th power of the value of the node `exp a`; a
root or a logarithm has the value of its node. -/
noncomputable def val {E : Type*} [Field E] (x : E) (ρ : UE → E) (a : UE) : UP → E
  | .u e => UE.val x ρ e
  | .add p q => val x ρ a p + val x ρ a q
  | .mul p q => val x ρ a p * val x ρ a q
  | .neg p => -val x ρ a p
  | .inv p => (val x ρ a p)⁻¹
  | .expK k => ρ (.exp a) ^ (k + 1)
  | .root n p => ρ (.root n (read a p))
  | .log p => ρ (.log (read a p))

lemma read_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (a : UE) :
    ∀ e : UP, UE.val x ρ (e.read a) = e.val x ρ a
  | .u _ => rfl
  | .add p q => by rw [read, UE.val, val, read_val x ρ a p, read_val x ρ a q]
  | .mul p q => by rw [read, UE.val, val, read_val x ρ a p, read_val x ρ a q]
  | .neg p => by rw [read, UE.val, val, read_val x ρ a p]
  | .inv p => by rw [read, UE.val, val, read_val x ρ a p]
  | .expK k => by rw [read, UT.upow_val, val]; rfl
  | .root _ _ => rfl
  | .log _ => rfl

end UP

/-- **Dependent exponentials.** An answer of `uRun0` on the reading is the decision for the
value of the expression, in every differential field in which the nodes of the reading — the
node `exp a` and the nodes of the other parts — are realized and which they generate. -/
theorem pRun_spec (c : UCert0) (a : UE) (e : UP) (ans : Bool)
    (h : uRun0 c (e.read a) = some ans) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ (e.read a))
    (hG : Gen Kc x ρ (e.read a)) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ a) := by
  rw [← UP.read_val x ρ a e]
  exact uRun0_spec c (e.read a) ans h hC hconst x ρ hx hR hG

end Uni
