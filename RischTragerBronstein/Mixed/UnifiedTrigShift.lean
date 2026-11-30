import RischTragerBronstein.Mixed.UnifiedShiftD

/-!
# Sines and cosines of arguments that differ by constants

`US`: expressions built from expressions of `UE` and from `sin(k b + n η)`, `cos(k b + n η)`
(`k ∈ ℕ`, `n ∈ ℤ`, `b : UE` the argument, `η` a rational number): `sin(x + 1) cos x`,
`tan(x + 1) tan x`, `1/(sin x + sin(x + 1))`, `cos(2x + 1) sin x`. In a differential field `E`
the argument is realized by `S`, `C` with `S′ = b′ C`, `C′ = −b′ S`, `S² + C² = 1`, and the shift
by two constants `P`, `Q` with `P² + Q² = 1` (`cos η`, `sin η`); the values are given by the
addition formulas.

`US.read b η e : UE` is the expression with `sin(k b + n η) = (w − 1/w)/(2i)`,
`cos(k b + n η) = (w + 1/w)/2`, `w = μⁿ τᵏ`, `τ = exp(i b)`, `μ = exp(i η)` (the node `US.mu η`).
`runTrigS_spec`: an answer of a decision function correct whenever `μ` is transcendental
(`UOKS`) on the reading is the decision for the value of `e` in `E`, provided **`P` is
transcendental over `ℚ`** — for the functions themselves `P = cos η`, and `cos η` is
transcendental for rational `η ≠ 0` by the theorem of Lindemann–Weierstrass (a hypothesis of the
theorem, not an axiom). The proof realizes the reading in `E(i)` (`τ = C + i S`,
`μ = P + i Q`), as `runTrigG_spec` does; `μ` is transcendental since `P = (μ + 1/μ)/2`.

`tDecideS`: `runTrigS` with `shD` (`tDecideS_spec`). `usOfN` reads an expression of `UTN` whose
arguments are polynomials `kⱼ β + cⱼ` as an expression of `US` (`β` without constant term,
`cⱼ = nⱼ η`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- Expressions with the sines and the cosines of `k b + n η`. -/
inductive US : Type
  | u (e : UE) : US
  | add (a b : US) : US
  | mul (a b : US) : US
  | neg (a : US) : US
  | inv (a : US) : US
  | sinK (k : ℕ) (n : ℤ) : US
  | cosK (k : ℕ) (n : ℤ) : US
  deriving DecidableEq, Repr, Inhabited

namespace US

/-- `(cos(n η), sin(n η))` from `P = cos η`, `Q = sin η`, `n ∈ ℤ`. -/
def csZ {E : Type*} [Field E] (P Q : E) : ℤ → E × E
  | .ofNat n => UT.csK Q P n
  | .negSucc n => ((UT.csK Q P (n + 1)).1, -(UT.csK Q P (n + 1)).2)

/-- The value: `S`, `C` the sine and the cosine of `b`, `P`, `Q` those of `η`; the addition
formulas. -/
noncomputable def val {E : Type*} [Field E] (x : E) (ρ : UE → E) (S C P Q : E) : US → E
  | .u e => UE.val x ρ e
  | .add a b => val x ρ S C P Q a + val x ρ S C P Q b
  | .mul a b => val x ρ S C P Q a * val x ρ S C P Q b
  | .neg a => -val x ρ S C P Q a
  | .inv a => (val x ρ S C P Q a)⁻¹
  | .sinK k n => (UT.csK S C k).2 * (csZ P Q n).1 + (UT.csK S C k).1 * (csZ P Q n).2
  | .cosK k n => (UT.csK S C k).1 * (csZ P Q n).1 - (UT.csK S C k).2 * (csZ P Q n).2

/-- `mⁿ`, `n ∈ ℤ`. -/
def zpw (m : UE) : ℤ → UE
  | .ofNat n => UT.upow m n
  | .negSucc n => .inv (UT.upow m (n + 1))

/-- `μⁿ τᵏ`. -/
def wR (b : UE) (η : ℚ) (k : ℕ) (n : ℤ) : UE := .mul (zpw (mu η) n) (UT.upow (UT.tau b) k)

/-- **The reading**: `sin(k b + n η) = (w − 1/w)/(2i)`, `cos(k b + n η) = (w + 1/w)/2`,
`w = μⁿ τᵏ`. -/
def read (b : UE) (η : ℚ) : US → UE
  | .u e => e
  | .add a c => .add (read b η a) (read b η c)
  | .mul a c => .mul (read b η a) (read b η c)
  | .neg a => .neg (read b η a)
  | .inv a => .inv (read b η a)
  | .sinK k n => .mul (.add (wR b η k n) (.neg (.inv (wR b η k n)))) (.inv (.mul (.cst 2) UT.kap))
  | .cosK k n => .mul (.add (wR b η k n) (.inv (wR b η k n))) (.cst (1 / 2))

/-- The parts without sine and cosine. -/
def core : US → UE
  | .u e => e
  | .add a c => .add (core a) (core c)
  | .mul a c => .mul (core a) (core c)
  | .neg a => core a
  | .inv a => core a
  | .sinK _ _ => .cst 0
  | .cosK _ _ => .cst 0

/-- An expression of `UE` whose nodes are those of the argument and of the parts. -/
def shadow (b : UE) (e : US) : UE := .add b (core e)

end US

lemma mu_nodes (η : ℚ) (s : UE) (hs : s ∈ (US.mu η).nodes) : s = UT.kap ∨ s = US.mu η := by
  simp only [US.mu, UE.nodes, List.mem_append, List.mem_singleton, List.not_mem_nil,
    or_false] at hs
  rcases hs with h | h
  · exact Or.inl (kap_nodes s h)
  · exact Or.inr h

lemma zpw_nodes (m : UE) : ∀ (n : ℤ), ∀ s ∈ (US.zpw m n).nodes, s ∈ m.nodes
  | .ofNat n, s, hs => UT.upow_nodes m n s hs
  | .negSucc n, s, hs => UT.upow_nodes m (n + 1) s hs

lemma wR_nodes (b : UE) (η : ℚ) (k : ℕ) (n : ℤ) (s : UE) (hs : s ∈ (US.wR b η k n).nodes) :
    s = UT.kap ∨ s = UT.tau b ∨ s = US.mu η ∨ s ∈ b.nodes := by
  rcases List.mem_append.mp hs with h | h
  · rcases mu_nodes η s (zpw_nodes _ n s h) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h1))
  · rcases tau_nodes b s (UT.upow_nodes _ k s h) with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr h1))

lemma core_nodes_readS (b : UE) (η : ℚ) :
    ∀ (e : US), ∀ s ∈ (e.core).nodes, s ∈ (e.read b η).nodes
  | .u _, s, hs => hs
  | .add a c, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (core_nodes_readS b η a s h)
    · exact List.mem_append_right _ (core_nodes_readS b η c s h)
  | .mul a c, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (core_nodes_readS b η a s h)
    · exact List.mem_append_right _ (core_nodes_readS b η c s h)
  | .neg a, s, hs => core_nodes_readS b η a s hs
  | .inv a, s, hs => core_nodes_readS b η a s hs
  | .sinK _ _, s, hs => by cases hs
  | .cosK _ _, s, hs => by cases hs

lemma read_nodesS (b : UE) (η : ℚ) : ∀ (e : US), ∀ s ∈ (e.read b η).nodes,
    s = UT.kap ∨ s = UT.tau b ∨ s = US.mu η ∨ s ∈ b.nodes ∨ s ∈ (e.core).nodes
  | .u _, s, hs => Or.inr (Or.inr (Or.inr (Or.inr hs)))
  | .add a c, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · rcases read_nodesS b η a s h with h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_append_left _ h1))))
    · rcases read_nodesS b η c s h with h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_append_right _ h1))))
  | .mul a c, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · rcases read_nodesS b η a s h with h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_append_left _ h1))))
    · rcases read_nodesS b η c s h with h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_append_right _ h1))))
  | .neg a, s, hs => read_nodesS b η a s hs
  | .inv a, s, hs => read_nodesS b η a s hs
  | .sinK k n, s, hs => by
    have hw := wR_nodes b η k n s
    simp only [US.read, UE.nodes, List.mem_append, List.not_mem_nil, false_or, or_self] at hs
    rcases hs with h | h
    · rcases hw h with h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inl (kap_nodes s h)
  | .cosK k n, s, hs => by
    have hw := wR_nodes b η k n s
    simp only [US.read, UE.nodes, List.mem_append, List.not_mem_nil, or_false, or_self] at hs
    rcases hw hs with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))

/-- **The run for an expression with the sines and the cosines of `k b + n η`**: `D` on the
reading. The nodes `i`, `exp(i b)`, `exp(i η)` of the reading are not nodes of the expression
itself, and `exp(i b)` occurs. -/
def runTrigS (D : UE → Option Bool) (b : UE) (η : ℚ) (e : US) : Option Bool :=
  if decide (UT.kap ∉ (e.shadow b).nodes) && decide (UT.tau b ∉ (e.shadow b).nodes) &&
      decide (US.mu η ∉ (e.shadow b).nodes) && decide (UT.tau b ≠ US.mu η) &&
      decide (UT.tau b ∈ (e.read b η).nodes) then D (e.read b η)
  else none

/-- `μ` transcendental over `ℚ` when `(μ + 1/μ)/2` is. -/
lemma transc_mu {M : Type*} [Field M] [CharZero M] (μ p : M) (hμ0 : μ ≠ 0)
    (hp : p = (1 / 2 : ℚ) * (μ + μ⁻¹)) (hpt : RFC.Transc (algebraMap ℚ M) p) :
    RFC.Transc (algebraMap ℚ M) μ := by
  intro P hP h0
  have hA : IsAlgebraic ℚ μ := ⟨P, hP, by rwa [aeval_def]⟩
  have h1 : IsIntegral ℚ μ := isAlgebraic_iff_isIntegral.mp hA
  have h2 : IsIntegral ℚ μ⁻¹ := isAlgebraic_iff_isIntegral.mp hA.inv
  have h3 : IsIntegral ℚ (algebraMap ℚ M (1 / 2 : ℚ) * (μ + μ⁻¹)) :=
    (isIntegral_algebraMap).mul (h1.add h2)
  have h4 : IsAlgebraic ℚ p := by
    rw [hp]
    have : ((1 / 2 : ℚ) : M) = algebraMap ℚ M (1 / 2 : ℚ) := (eq_ratCast _ _).symm
    rw [this]
    exact h3.isAlgebraic
  obtain ⟨Q, hQ, hQ0⟩ := h4
  exact hpt Q hQ (by rwa [aeval_def] at hQ0)

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the finite extension E(i)
/-- **Sines and cosines of `k b + n η`.** An answer of `runTrigS D` (`D` correct whenever `μ`
is transcendental) is the decision for the value of `e`, in every differential field generated
over its constants by `x`, the values `S`, `C` of the sine and of the cosine of `b`
(`S′ = b′ C`, `C′ = −b′ S`, `S² + C² = 1`) and the values of the other nodes, `P`, `Q` being
constants with `P² + Q² = 1` and `P` transcendental over `ℚ` (`P = cos η`: Lindemann). -/
theorem runTrigS_spec (D : UE → Option Bool) (η : ℚ) (hD : UOKS η D)
    (b : UE) (e : US) (ans : Bool)
    (h : runTrigS D b η e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C P Q : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hP' : P′ = 0) (hQ' : Q′ = 0) (hPQ : P ^ 2 + Q ^ 2 = 1)
    (hPt : Transcendental ℚ P)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C P Q) := by
  classical
  unfold runTrigS at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hκn, hτn⟩, hμn⟩, hτμ⟩, hτm⟩ := hchk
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
  have htM' : tM′ = iM * φ ((UE.val x ρ b)′) * tM := by
    rw [htMdef, map_add, Derivation.leibniz, hiM', smul_zero, add_zero, smul_eq_mul, hφd, hφd,
      hS, hCd, map_neg, map_mul, map_mul]
    linear_combination (-(φ ((UE.val x ρ b)′) * φ S)) * hiM2
  -- `μ = P + i Q`
  obtain ⟨mM, hmMdef⟩ : ∃ mM : M, mM = φ P + iM * φ Q := ⟨_, rfl⟩
  have hPQM : φ Q ^ 2 + φ P ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, add_comm, hPQ, map_one]
  have hmM1 : mM * (φ P - iM * φ Q) = 1 := by
    rw [hmMdef]
    linear_combination hPQM - φ Q ^ 2 * hiM2
  have hmM0 : mM ≠ 0 := left_ne_zero_of_mul_eq_one hmM1
  have hminv : mM⁻¹ = φ P - iM * φ Q := (eq_inv_of_mul_eq_one_right hmM1).symm
  have hmM' : mM′ = 0 := by
    rw [hmMdef, map_add, Derivation.leibniz, hiM', smul_zero, add_zero, smul_eq_mul, hφd, hφd,
      hP', hQ', map_zero]
    simp
  have hmT : RFC.Transc (algebraMap ℚ M) mM := by
    have hPT : RFC.Transc (algebraMap ℚ M) (φ P) := by
      intro p hp h0
      apply transc_of_transcendental hPt p hp
      apply φ.injective
      rw [map_zero, ← h0, Polynomial.hom_eval₂,
        Subsingleton.elim (φ.comp (algebraMap ℚ E)) (algebraMap ℚ M)]
    refine transc_mu mM (φ P) hmM0 ?_ hPT
    rw [hminv, hmMdef]
    push_cast
    ring
  -- the values of the nodes in `M`
  obtain ⟨ρ', hρ'def⟩ : ∃ ρ' : UE → M, ρ' = fun s ↦
      if s = UT.kap then iM else if s = UT.tau b then tM else if s = US.mu η then mM
      else φ (ρ s) := ⟨_, rfl⟩
  have hκτ : UT.kap ≠ UT.tau b := by
    intro h0
    cases h0
  have hκμ : UT.kap ≠ US.mu η := by
    intro h0
    cases h0
  have hρ'κ : ρ' (.root 2 (.cst (-1))) = iM := by
    rw [hρ'def]
    exact if_pos rfl
  have hρ'τ : ρ' (.exp (.mul (.root 2 (.cst (-1))) b)) = tM := by
    rw [hρ'def]
    change (if UT.tau b = UT.kap then iM else if UT.tau b = UT.tau b then tM else _) = tM
    rw [if_neg (fun h0 ↦ hκτ h0.symm), if_pos rfl]
  have hρ'μ : ρ' (US.mu η) = mM := by
    rw [hρ'def]
    change (if US.mu η = UT.kap then iM else if US.mu η = UT.tau b then tM
      else if US.mu η = US.mu η then mM else _) = mM
    rw [if_neg (fun h0 ↦ hκμ h0.symm), if_neg (fun h0 ↦ hτμ h0.symm), if_pos rfl]
  have hρ'sh : ∀ s ∈ (e.shadow b).nodes, ρ' s = φ (ρ s) := fun s hs ↦ by
    rw [hρ'def]
    change (if s = UT.kap then iM else if s = UT.tau b then tM else if s = US.mu η then mM
      else φ (ρ s)) = φ (ρ s)
    rw [if_neg (fun (h0 : s = UT.kap) ↦ hκn (h0 ▸ hs)),
      if_neg (fun (h0 : s = UT.tau b) ↦ hτn (h0 ▸ hs)),
      if_neg (fun (h0 : s = US.mu η) ↦ hμn (h0 ▸ hs))]
  have hvalmap : ∀ w : UE, (∀ s ∈ w.nodes, s ∈ (e.shadow b).nodes) →
      UE.val (φ x) ρ' w = φ (UE.val x ρ w) :=
    fun w hw ↦ val_map φ x ρ ρ' w (fun s hs ↦ hρ'sh s (hw s hs))
  have hbsub : ∀ s ∈ b.nodes, s ∈ (e.shadow b).nodes := fun s hs ↦ List.mem_append_left _ hs
  have hcsub : ∀ s ∈ (e.core).nodes, s ∈ (e.shadow b).nodes :=
    fun s hs ↦ List.mem_append_right _ hs
  have hrn : ∀ s ∈ (e.read b η).nodes, s = UT.kap ∨ s = UT.tau b ∨ s = US.mu η ∨
      s ∈ (e.shadow b).nodes :=
    fun s hs ↦ by
      rcases read_nodesS b η e s hs with h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (hbsub s h1)))
      · exact Or.inr (Or.inr (Or.inr (hcsub s h1)))
  have hsubn : ∀ s ∈ (e.shadow b).nodes, ∀ r ∈ s.nodes, r ∈ (e.shadow b).nodes :=
    fun s hs r hr ↦ nodes_sub _ s hs r hr
  have hshr : ∀ s ∈ (e.shadow b).nodes, s ∈ (e.read b η).nodes := fun s hs ↦ by
    rcases List.mem_append.mp hs with h1 | h1
    · refine nodes_sub _ (UT.tau b) hτm s ?_
      simp only [UT.tau, UE.nodes, List.mem_append]
      exact Or.inl (Or.inr h1)
    · exact core_nodes_readS b η e s h1
  -- the reading is realized in `M`
  have hR' : Realizes (φ x) ρ' (e.read b η) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n a hmem
      rcases hrn _ hmem with h1 | h1 | h1 | h1
      · obtain ⟨rfl, rfl⟩ : n = 2 ∧ a = .cst (-1) := by
          simpa [UT.kap] using h1
        rw [hρ'κ, hiM2]
        simp [UE.val]
      · cases h1
      · cases h1
      · rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr)),
          ← map_pow, hR.1 n a h1]
    · intro a hmem
      rcases hrn _ hmem with h1 | h1 | h1 | h1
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
      · obtain rfl : a = .mul (.root 2 (.cst (-1))) (.cst η) := by
          simpa [US.mu, UT.kap] using h1
        have e2 : UE.val (φ x) ρ' (.mul (.root 2 (.cst (-1))) (.cst η)) = iM * (η : M) := by
          simp only [UE.val, hρ'κ]
        rw [show UE.exp (.mul (.root 2 (.cst (-1))) (.cst η)) = US.mu η from rfl, hρ'μ, e2]
        refine ⟨?_, hmM0⟩
        rw [hmM', Derivation.leibniz, hiM', Differential.deriv_ratCast_L]
        simp
      · obtain ⟨hd, hne⟩ := hR.2.1 a h1
        rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr))]
        exact ⟨by rw [hφd, hφd, hd, map_mul],
          fun h0 ↦ hne (φ.injective (by rw [h0, map_zero]))⟩
    · intro a hmem
      rcases hrn _ hmem with h1 | h1 | h1 | h1
      · cases h1
      · cases h1
      · cases h1
      · obtain ⟨hd, hne⟩ := hR.2.2.1 a h1
        rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr))]
        exact ⟨by rw [hφd, hφd, hd, map_div₀],
          fun h0 ↦ hne (φ.injective (by rw [h0, map_zero]))⟩
    · intro a hmem
      rcases hrn _ hmem with h1 | h1 | h1 | h1
      · cases h1
      · cases h1
      · cases h1
      · obtain ⟨hd, hne⟩ := hR.2.2.2.1 a h1
        rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr))]
        refine ⟨by rw [hφd, hφd, hd, map_div₀, map_add, map_one, map_pow], fun h0 ↦ hne ?_⟩
        apply φ.injective
        rw [map_zero, map_add, map_one, map_pow]
        exact h0
    · intro q hmem hq1 P hP
      rcases hrn _ hmem with h1 | h1 | h1 | h1
      · cases h1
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
  have hG' : Gen (constants M) (φ x) ρ' (e.read b η) := by
    obtain ⟨Ts, hTs⟩ : ∃ Ts : Subfield M, Ts = (adjoin (constants M)
        (insert (φ x) (ρ' '' {s | s ∈ (e.read b η).nodes}))).toSubfield := ⟨_, rfl⟩
    have hcT : ∀ c : M, c′ = 0 → c ∈ Ts := fun c hc ↦ by
      rw [hTs]
      exact (adjoin (constants M) _).algebraMap_mem (⟨c, hc⟩ : constants M)
    have hxT : φ x ∈ Ts := by
      rw [hTs]
      exact subset_adjoin (constants M) _ (Set.mem_insert _ _)
    have hnT : ∀ s ∈ (e.read b η).nodes, ρ' s ∈ Ts := fun s hs ↦ by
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
      have htinv : tM⁻¹ = φ C - iM * φ S := (eq_inv_of_mul_eq_one_right htM1).symm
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
  have hμT : Transcendental ℚ (ρ' (US.mu η)) := by
    rw [hρ'μ]
    rintro ⟨p, hp, h0⟩
    exact hmT p hp (by rwa [aeval_def] at h0)
  have key := hD (e.read b η) ans h _ _ hC' hconst' (φ x) ρ' hx' hR' hG' hμT
  -- the multiples of the argument and of the shift
  have hcs1 : ∀ (S₀ C₀ : E), S₀ ^ 2 + C₀ ^ 2 = 1 → ∀ k : ℕ,
      (UT.csK S₀ C₀ k).2 ^ 2 + (UT.csK S₀ C₀ k).1 ^ 2 = 1 := by
    intro S₀ C₀ h1 k
    induction k with
    | zero => simp [UT.csK]
    | succ k ih =>
      simp only [UT.csK]
      linear_combination (S₀ ^ 2 + C₀ ^ 2) * ih + h1
  have hpow : ∀ (S₀ C₀ : E) (t₀ : M), t₀ = φ C₀ + iM * φ S₀ → ∀ k : ℕ,
      t₀ ^ k = φ (UT.csK S₀ C₀ k).1 + iM * φ (UT.csK S₀ C₀ k).2 := by
    intro S₀ C₀ t₀ ht₀ k
    induction k with
    | zero => simp [UT.csK]
    | succ k ih =>
      rw [pow_succ, ih, ht₀]
      simp only [UT.csK, map_sub, map_add, map_mul]
      linear_combination (φ (UT.csK S₀ C₀ k).2 * φ S₀) * hiM2
  have hpowinv : ∀ (S₀ C₀ : E) (t₀ : M), S₀ ^ 2 + C₀ ^ 2 = 1 → t₀ = φ C₀ + iM * φ S₀ →
      ∀ k : ℕ, (t₀ ^ k)⁻¹ = φ (UT.csK S₀ C₀ k).1 - iM * φ (UT.csK S₀ C₀ k).2 := by
    intro S₀ C₀ t₀ h1 ht₀ k
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    have h2 : φ (UT.csK S₀ C₀ k).2 ^ 2 + φ (UT.csK S₀ C₀ k).1 ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, hcs1 S₀ C₀ h1 k, map_one]
    rw [hpow S₀ C₀ t₀ ht₀ k]
    linear_combination h2 - φ (UT.csK S₀ C₀ k).2 ^ 2 * hiM2
  have hQP : Q ^ 2 + P ^ 2 = 1 := by rw [add_comm]; exact hPQ
  -- `μⁿ` and its inverse
  have hzp : ∀ n : ℤ, UE.val (φ x) ρ' (US.zpw (US.mu η) n) =
      φ (US.csZ P Q n).1 + iM * φ (US.csZ P Q n).2 ∧
      (UE.val (φ x) ρ' (US.zpw (US.mu η) n))⁻¹ =
      φ (US.csZ P Q n).1 - iM * φ (US.csZ P Q n).2 := by
    intro n
    have hmv : UE.val (φ x) ρ' (US.mu η) = mM := hρ'μ
    cases n with
    | ofNat n =>
      simp only [US.zpw, US.csZ, UT.upow_val, hmv]
      exact ⟨hpow Q P mM hmMdef n, hpowinv Q P mM hQP hmMdef n⟩
    | negSucc n =>
      simp only [US.zpw, US.csZ, UT.upow_val, hmv, UE.val, inv_inv, map_neg]
      refine ⟨?_, ?_⟩
      · rw [hpowinv Q P mM hQP hmMdef (n + 1)]
        ring
      · rw [hpow Q P mM hmMdef (n + 1)]
        ring
  have htp : ∀ k : ℕ, UE.val (φ x) ρ' (UT.upow (UT.tau b) k) =
      φ (UT.csK S C k).1 + iM * φ (UT.csK S C k).2 ∧
      (UE.val (φ x) ρ' (UT.upow (UT.tau b) k))⁻¹ =
      φ (UT.csK S C k).1 - iM * φ (UT.csK S C k).2 := by
    intro k
    have htv : UE.val (φ x) ρ' (UT.tau b) = tM := hρ'τ
    simp only [UT.upow_val, htv]
    exact ⟨hpow S C tM htMdef k, hpowinv S C tM hSC htMdef k⟩
  -- the value of the reading
  have hv : ∀ e' : US, (∀ s ∈ (e'.core).nodes, s ∈ (e.shadow b).nodes) →
      UE.val (φ x) ρ' (e'.read b η) = φ (e'.val x ρ S C P Q) := by
    intro e'
    induction e' with
    | u w => intro hw; exact hvalmap w hw
    | add a c iha ihc =>
      intro hw
      simp only [US.read, US.val, UE.val, map_add]
      rw [iha (fun s hs ↦ hw s (List.mem_append_left _ hs)),
        ihc (fun s hs ↦ hw s (List.mem_append_right _ hs))]
    | mul a c iha ihc =>
      intro hw
      simp only [US.read, US.val, UE.val, map_mul]
      rw [iha (fun s hs ↦ hw s (List.mem_append_left _ hs)),
        ihc (fun s hs ↦ hw s (List.mem_append_right _ hs))]
    | neg a iha =>
      intro hw
      simp only [US.read, US.val, UE.val, map_neg]
      rw [iha hw]
    | inv a iha =>
      intro hw
      simp only [US.read, US.val, UE.val, map_inv₀]
      rw [iha hw]
    | sinK k n =>
      intro _
      obtain ⟨hz1, hz2⟩ := hzp n
      obtain ⟨ht1, ht2⟩ := htp k
      have hκv : UE.val (φ x) ρ' UT.kap = iM := hρ'κ
      simp only [US.read, US.wR, UE.val, US.val, mul_inv, hκv]
      rw [hz2, hz1, ht2, ht1]
      simp only [map_add, map_mul]
      push_cast
      field_simp
      ring
    | cosK k n =>
      intro _
      obtain ⟨hz1, hz2⟩ := hzp n
      obtain ⟨ht1, ht2⟩ := htp k
      simp only [US.read, US.wR, UE.val, US.val, mul_inv]
      rw [hz2, hz1, ht2, ht1]
      simp only [map_sub, map_mul]
      push_cast
      linear_combination (φ (US.csZ P Q n).2 * φ (UT.csK S C k).2) * hiM2
  rw [hv e hcsub] at key
  rw [hφ] at key
  exact key.trans
    (hasElementaryIntegral_elementary_iff isElementaryExtension_of_finiteDimensional _)

/-- **The decision of an expression with the sines and the cosines of `k b + n η`.** -/
def tDecideS (b : UE) (η : ℚ) (e : US) : Option Bool := runTrigS (shD η b) b η e

/-- **`tDecideS` is correct**, `P = cos η` being transcendental over `ℚ`. -/
theorem tDecideS_spec (b : UE) (η : ℚ) (e : US) (ans : Bool) (h : tDecideS b η e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C P Q : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hP' : P′ = 0) (hQ' : Q′ = 0) (hPQ : P ^ 2 + Q ^ 2 = 1)
    (hPt : Transcendental ℚ P)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C P Q) :=
  runTrigS_spec (shD η b) η (shD_ok η b) b e ans h hC x ρ S C P Q hx hR hS hCd hSC hP' hQ' hPQ
    hPt hG

end Uni
