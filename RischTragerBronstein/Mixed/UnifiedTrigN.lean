import RischTragerBronstein.Mixed.UnifiedTrigSub

/-!
# Sines and cosines of several arguments under the one statement

`UTN`: expressions built from expressions of `UE` and from the sines and the cosines of the
multiples `k bⱼ` of several arguments `b₀, …, b_{n-1} : UE` (`sinK j k`, `cosK j k`; the values
by the addition formulas). In a differential field `E` the argument `bⱼ` is realized by two
elements `Sⱼ`, `Cⱼ` with `Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`.

`UTN.read bs e : UE` is the expression in which `sin bⱼ = (τⱼ − 1/τⱼ)/(2κ)`,
`cos bⱼ = (τⱼ + 1/τⱼ)/2`, `τⱼ = exp(κ bⱼ)`, one node `κ = root(−1, 2)` shared by all the
arguments. `runTrigN_spec`: for any decision function `D` correct in the shape of
`uDecideS_spec` (`UOK`), an answer of `D` on the reading is the decision for the value of `e` in
`E`. The proof realizes the reading in the finite extension `E(i)` (`τⱼ = Cⱼ + i Sⱼ`), as
`runTrigG_spec` does for one argument.

Nothing is assumed about the dependence of the arguments: when two of them differ by a constant
(`x²`, `x² − 2`), `exp(i(x² − 2)) / exp(i x²)` is a new constant of `E(i)`, which the deciders
see as such (the certificate `expExpK` checks the independence of the two exponents and gives no
answer otherwise).

`tDecideN`: `uDecide0`, then the certificate `expExpK` (`κ`, two exponentials) with the two
orders of the exponentials (`tDecideN_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- Expressions with the sines and the cosines of several arguments: `sinK j k` is
`sin(k bⱼ)`, `cosK j k` is `cos(k bⱼ)`. -/
inductive UTN : Type
  | u (e : UE) : UTN
  | add (a b : UTN) : UTN
  | mul (a b : UTN) : UTN
  | neg (a : UTN) : UTN
  | inv (a : UTN) : UTN
  | sinK (j k : ℕ) : UTN
  | cosK (j k : ℕ) : UTN
  deriving DecidableEq, Repr, Inhabited

namespace UTN

/-- The argument `bⱼ`. -/
def arg (bs : List UE) (j : ℕ) : UE := bs.getD j (.cst 0)

/-- The value, `S j`, `C j` being the values of the sine and of the cosine of `bⱼ`. -/
noncomputable def val {E : Type*} [Field E] (x : E) (ρ : UE → E) (S C : ℕ → E) : UTN → E
  | .u e => UE.val x ρ e
  | .add a b => val x ρ S C a + val x ρ S C b
  | .mul a b => val x ρ S C a * val x ρ S C b
  | .neg a => -val x ρ S C a
  | .inv a => (val x ρ S C a)⁻¹
  | .sinK j k => (UT.csK (S j) (C j) k).2
  | .cosK j k => (UT.csK (S j) (C j) k).1

/-- `sin(k b)` read with `t = exp(i b)`. -/
def sinR (t : UE) (k : ℕ) : UE :=
  .mul (.add (UT.upow t k) (.neg (.inv (UT.upow t k)))) (.inv (.mul (.cst 2) UT.kap))

/-- `cos(k b)` read with `t = exp(i b)`. -/
def cosR (t : UE) (k : ℕ) : UE := .mul (.add (UT.upow t k) (.inv (UT.upow t k))) (.cst (1 / 2))

/-- **The reading**: `sin bⱼ = (τⱼ − 1/τⱼ)/(2i)`, `cos bⱼ = (τⱼ + 1/τⱼ)/2`, `τⱼ = exp(i bⱼ)`. -/
def read (bs : List UE) : UTN → UE
  | .u e => e
  | .add a c => .add (read bs a) (read bs c)
  | .mul a c => .mul (read bs a) (read bs c)
  | .neg a => .neg (read bs a)
  | .inv a => .inv (read bs a)
  | .sinK j k => sinR (UT.tau (arg bs j)) k
  | .cosK j k => cosR (UT.tau (arg bs j)) k

/-- The parts without sine and cosine. -/
def core : UTN → UE
  | .u e => e
  | .add a c => .add (core a) (core c)
  | .mul a c => .mul (core a) (core c)
  | .neg a => core a
  | .inv a => core a
  | .sinK _ _ => .cst 0
  | .cosK _ _ => .cst 0

/-- The indices of the arguments are below `n`. -/
def idxOK (n : ℕ) : UTN → Bool
  | .u _ => true
  | .add a c => idxOK n a && idxOK n c
  | .mul a c => idxOK n a && idxOK n c
  | .neg a => idxOK n a
  | .inv a => idxOK n a
  | .sinK j _ => decide (j < n)
  | .cosK j _ => decide (j < n)

/-- `b₀ + (b₁ + … + 0)`. -/
def sumL : List UE → UE
  | [] => .cst 0
  | b :: bs => .add b (sumL bs)

/-- An expression of `UE` whose nodes are those of the arguments and of the parts. -/
def shadow (bs : List UE) (e : UTN) : UE := .add (sumL bs) (core e)

lemma sumL_nodes : ∀ (bs : List UE), ∀ s ∈ (sumL bs).nodes, ∃ b ∈ bs, s ∈ b.nodes
  | [], s, hs => by simp [sumL, UE.nodes] at hs
  | b :: bs, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · exact ⟨b, List.mem_cons_self .., h⟩
    · obtain ⟨b', hb', h'⟩ := sumL_nodes bs s h
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

lemma nodes_sumL : ∀ (bs : List UE), ∀ b ∈ bs, ∀ s ∈ b.nodes, s ∈ (sumL bs).nodes
  | [], b, hb, _, _ => by simp at hb
  | b' :: bs, b, hb, s, hs => by
    rcases List.mem_cons.mp hb with h | h
    · subst h
      exact List.mem_append_left _ hs
    · exact List.mem_append_right _ (nodes_sumL bs b h s hs)

lemma arg_mem (bs : List UE) (j : ℕ) (hj : j < bs.length) : arg bs j ∈ bs := by
  rw [arg, List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

end UTN

lemma tau_inj : Function.Injective UT.tau := by
  intro a b h
  simp only [UT.tau, UE.exp.injEq, UE.mul.injEq, true_and] at h
  exact h

lemma kap_ne_tau (b : UE) : UT.kap ≠ UT.tau b := by
  intro h
  cases h

lemma core_nodes_readN (bs : List UE) :
    ∀ (e : UTN), ∀ s ∈ (e.core).nodes, s ∈ (e.read bs).nodes
  | .u _, s, hs => hs
  | .add a c, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (core_nodes_readN bs a s h)
    · exact List.mem_append_right _ (core_nodes_readN bs c s h)
  | .mul a c, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (core_nodes_readN bs a s h)
    · exact List.mem_append_right _ (core_nodes_readN bs c s h)
  | .neg a, s, hs => core_nodes_readN bs a s hs
  | .inv a, s, hs => core_nodes_readN bs a s hs
  | .sinK _ _, s, hs => by cases hs
  | .cosK _ _, s, hs => by cases hs

lemma sinR_nodes (b : UE) (k : ℕ) (s : UE) (hs : s ∈ (UTN.sinR (UT.tau b) k).nodes) :
    s = UT.kap ∨ s = UT.tau b ∨ s ∈ b.nodes := by
  have hP : ∀ r ∈ (UT.upow (UT.tau b) k).nodes, r = UT.kap ∨ r = UT.tau b ∨ r ∈ b.nodes :=
    fun r hr ↦ tau_nodes b r (UT.upow_nodes _ k r hr)
  simp only [UTN.sinR, UE.nodes, List.mem_append, List.not_mem_nil, false_or] at hs
  rcases hs with (h | h) | h
  · exact hP s h
  · exact hP s h
  · exact Or.inl (kap_nodes s h)

lemma cosR_nodes (b : UE) (k : ℕ) (s : UE) (hs : s ∈ (UTN.cosR (UT.tau b) k).nodes) :
    s = UT.kap ∨ s = UT.tau b ∨ s ∈ b.nodes := by
  have hP : ∀ r ∈ (UT.upow (UT.tau b) k).nodes, r = UT.kap ∨ r = UT.tau b ∨ r ∈ b.nodes :=
    fun r hr ↦ tau_nodes b r (UT.upow_nodes _ k r hr)
  simp only [UTN.cosR, UE.nodes, List.mem_append, List.not_mem_nil, or_false] at hs
  rcases hs with h | h
  · exact hP s h
  · exact hP s h

lemma read_nodesN (bs : List UE) : ∀ (e : UTN), e.idxOK bs.length = true →
    ∀ s ∈ (e.read bs).nodes, s = UT.kap ∨
      (∃ j < bs.length, s = UT.tau (UTN.arg bs j) ∨ s ∈ (UTN.arg bs j).nodes) ∨
      s ∈ (e.core).nodes
  | .u _, _, s, hs => Or.inr (Or.inr hs)
  | .add a c, hi, s, hs => by
    simp only [UTN.idxOK, Bool.and_eq_true] at hi
    rcases List.mem_append.mp hs with h | h
    · rcases read_nodesN bs a hi.1 s h with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_append_left _ h1))
    · rcases read_nodesN bs c hi.2 s h with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_append_right _ h1))
  | .mul a c, hi, s, hs => by
    simp only [UTN.idxOK, Bool.and_eq_true] at hi
    rcases List.mem_append.mp hs with h | h
    · rcases read_nodesN bs a hi.1 s h with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_append_left _ h1))
    · rcases read_nodesN bs c hi.2 s h with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_append_right _ h1))
  | .neg a, hi, s, hs => read_nodesN bs a hi s hs
  | .inv a, hi, s, hs => read_nodesN bs a hi s hs
  | .sinK j k, hi, s, hs => by
    simp only [UTN.idxOK, decide_eq_true_eq] at hi
    rcases sinR_nodes _ k s hs with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨j, hi, Or.inl h1⟩)
    · exact Or.inr (Or.inl ⟨j, hi, Or.inr h1⟩)
  | .cosK j k, hi, s, hs => by
    simp only [UTN.idxOK, decide_eq_true_eq] at hi
    rcases cosR_nodes _ k s hs with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨j, hi, Or.inl h1⟩)
    · exact Or.inr (Or.inl ⟨j, hi, Or.inr h1⟩)

/-- **The run for an expression with the sines and the cosines of several arguments**: `D` on
the reading. The arguments are distinct, the indices are those of arguments, the nodes `i` and
`exp(i bⱼ)` of the reading are not nodes of the expression itself, and every `exp(i bⱼ)` occurs
in the reading. -/
def runTrigN (D : UE → Option Bool) (bs : List UE) (e : UTN) : Option Bool :=
  if e.idxOK bs.length && decide bs.Nodup && decide (UT.kap ∉ (e.shadow bs).nodes) &&
      bs.all (fun b ↦ decide (UT.tau b ∉ (e.shadow bs).nodes) &&
        decide (UT.tau b ∈ (e.read bs).nodes)) then D (e.read bs)
  else none

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the finite extension E(i)
/-- **Sines and cosines of several arguments.** An answer of `runTrigN D` (`D` correct) is the
decision for the value of `e`, in every differential field generated over its constants by `x`,
the values `S j`, `C j` of the sines and of the cosines of the arguments `bⱼ`
(`Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`) and the values of the other nodes. -/
theorem runTrigN_spec (D : UE → Option Bool) (hD : UOK D)
    (bs : List UE) (e : UTN) (ans : Bool)
    (h : runTrigN D bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  classical
  unfold runTrigN at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨hidx, hnd⟩, hκn⟩, hτ⟩ := hchk
  set n := bs.length with hndef
  have hτn : ∀ j < n, UT.tau (UTN.arg bs j) ∉ (e.shadow bs).nodes :=
    fun j hj ↦ (hτ _ (UTN.arg_mem bs j hj)).1
  have hτm : ∀ j < n, UT.tau (UTN.arg bs j) ∈ (e.read bs).nodes :=
    fun j hj ↦ (hτ _ (UTN.arg_mem bs j hj)).2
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
  obtain ⟨tM, htMdef⟩ : ∃ tM : ℕ → M, tM = fun j ↦ φ (C j) + iM * φ (S j) := ⟨_, rfl⟩
  have htM1 : ∀ j < n, tM j * (φ (C j) - iM * φ (S j)) = 1 := fun j hj ↦ by
    have hSCM : φ (S j) ^ 2 + φ (C j) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, hSC j hj, map_one]
    rw [htMdef]
    linear_combination hSCM - φ (S j) ^ 2 * hiM2
  have htM0 : ∀ j < n, tM j ≠ 0 := fun j hj ↦ left_ne_zero_of_mul_eq_one (htM1 j hj)
  have htinv : ∀ j < n, (tM j)⁻¹ = φ (C j) - iM * φ (S j) := fun j hj ↦
    (eq_inv_of_mul_eq_one_right (htM1 j hj)).symm
  have htM' : ∀ j < n, (tM j)′ = iM * φ ((UE.val x ρ (UTN.arg bs j))′) * tM j := fun j hj ↦ by
    rw [htMdef]
    simp only
    rw [map_add, Derivation.leibniz, hiM', smul_zero, add_zero, smul_eq_mul, hφd, hφd,
      hS j hj, hCd j hj, map_neg, map_mul, map_mul]
    linear_combination (-(φ ((UE.val x ρ (UTN.arg bs j))′) * φ (S j))) * hiM2
  -- the values of the nodes in `M`
  have htsnd : (bs.map UT.tau).Nodup := hnd.map tau_inj
  obtain ⟨ρ', hρ'def⟩ : ∃ ρ' : UE → M, ρ' = fun s ↦
      if s = UT.kap then iM else if s ∈ bs.map UT.tau then tM ((bs.map UT.tau).idxOf s)
      else φ (ρ s) := ⟨_, rfl⟩
  have hρ'κ : ρ' (.root 2 (.cst (-1))) = iM := by
    rw [hρ'def]
    exact if_pos rfl
  have hρ'τ : ∀ j < n, ρ' (UT.tau (UTN.arg bs j)) = tM j := fun j hj ↦ by
    have hts : (bs.map UT.tau)[j]'(by rw [List.length_map]; exact hj) =
        UT.tau (UTN.arg bs j) := by
      rw [List.getElem_map, UTN.arg, List.getD_eq_getElem _ _ hj]
    have hmem : UT.tau (UTN.arg bs j) ∈ bs.map UT.tau := by
      rw [← hts]
      exact List.getElem_mem _
    have hidx : (bs.map UT.tau).idxOf (UT.tau (UTN.arg bs j)) = j := by
      rw [← hts]
      exact htsnd.idxOf_getElem j _
    rw [hρ'def]
    simp only
    rw [if_neg (fun h0 ↦ kap_ne_tau _ h0.symm), if_pos hmem, hidx]
  have hρ'sh : ∀ s ∈ (e.shadow bs).nodes, ρ' s = φ (ρ s) := fun s hs ↦ by
    rw [hρ'def]
    simp only
    have h1 : s ≠ UT.kap := fun h0 ↦ hκn (h0 ▸ hs)
    have h2 : s ∉ bs.map UT.tau := by
      intro h0
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h0
      exact (hτ b hb).1 hs
    rw [if_neg h1, if_neg h2]
  have hvalmap : ∀ w : UE, (∀ s ∈ w.nodes, s ∈ (e.shadow bs).nodes) →
      UE.val (φ x) ρ' w = φ (UE.val x ρ w) :=
    fun w hw ↦ val_map φ x ρ ρ' w (fun s hs ↦ hρ'sh s (hw s hs))
  have hbsub : ∀ j < n, ∀ s ∈ (UTN.arg bs j).nodes, s ∈ (e.shadow bs).nodes :=
    fun j hj s hs ↦ List.mem_append_left _ (UTN.nodes_sumL bs _ (UTN.arg_mem bs j hj) s hs)
  have hcsub : ∀ s ∈ (e.core).nodes, s ∈ (e.shadow bs).nodes :=
    fun s hs ↦ List.mem_append_right _ hs
  have hrn : ∀ s ∈ (e.read bs).nodes, s = UT.kap ∨ (∃ j < n, s = UT.tau (UTN.arg bs j)) ∨
      s ∈ (e.shadow bs).nodes := fun s hs ↦ by
    rcases read_nodesN bs e hidx s hs with h1 | ⟨j, hj, h1 | h1⟩ | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨j, hj, h1⟩)
    · exact Or.inr (Or.inr (hbsub j hj s h1))
    · exact Or.inr (Or.inr (hcsub s h1))
  have hsubn : ∀ s ∈ (e.shadow bs).nodes, ∀ r ∈ s.nodes, r ∈ (e.shadow bs).nodes :=
    fun s hs r hr ↦ nodes_sub _ s hs r hr
  have hshr : ∀ s ∈ (e.shadow bs).nodes, s ∈ (e.read bs).nodes := fun s hs ↦ by
    rcases List.mem_append.mp hs with h1 | h1
    · obtain ⟨b, hb, h2⟩ := UTN.sumL_nodes bs s h1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      have hbj : UTN.arg bs j = bs[j] := by rw [UTN.arg, List.getD_eq_getElem _ _ hj]
      refine nodes_sub _ (UT.tau (UTN.arg bs j)) (hτm j hj) s ?_
      simp only [UT.tau, UE.nodes, List.mem_append]
      rw [hbj]
      exact Or.inl (Or.inr h2)
    · exact core_nodes_readN bs e s h1
  -- the reading is realized in `M`
  have hR' : Realizes (φ x) ρ' (e.read bs) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro m a hmem
      rcases hrn _ hmem with h1 | ⟨j, hj, h1⟩ | h1
      · obtain ⟨rfl, rfl⟩ : m = 2 ∧ a = .cst (-1) := by
          simpa [UT.kap] using h1
        rw [hρ'κ, hiM2]
        simp [UE.val]
      · cases h1
      · rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr)),
          ← map_pow, hR.1 m a h1]
    · intro a hmem
      rcases hrn _ hmem with h1 | ⟨j, hj, h1⟩ | h1
      · cases h1
      · obtain rfl : a = .mul (.root 2 (.cst (-1))) (UTN.arg bs j) := by
          simpa [UT.tau, UT.kap] using h1
        have e2 : UE.val (φ x) ρ' (.mul (.root 2 (.cst (-1))) (UTN.arg bs j)) =
            iM * φ (UE.val x ρ (UTN.arg bs j)) := by
          rw [UE.val, hvalmap _ (hbsub j hj)]
          change ρ' (.root 2 (.cst (-1))) * _ = _
          rw [hρ'κ]
        rw [show UE.exp (.mul (.root 2 (.cst (-1))) (UTN.arg bs j)) = UT.tau (UTN.arg bs j)
          from rfl, hρ'τ j hj, e2]
        refine ⟨?_, htM0 j hj⟩
        rw [Derivation.leibniz, hiM', smul_zero, add_zero, smul_eq_mul, hφd, htM' j hj]
      · obtain ⟨hd, hne⟩ := hR.2.1 a h1
        rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr))]
        exact ⟨by rw [hφd, hφd, hd, map_mul],
          fun h0 ↦ hne (φ.injective (by rw [h0, map_zero]))⟩
    · intro a hmem
      rcases hrn _ hmem with h1 | ⟨j, hj, h1⟩ | h1
      · cases h1
      · cases h1
      · obtain ⟨hd, hne⟩ := hR.2.2.1 a h1
        rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr))]
        exact ⟨by rw [hφd, hφd, hd, map_div₀],
          fun h0 ↦ hne (φ.injective (by rw [h0, map_zero]))⟩
    · intro a hmem
      rcases hrn _ hmem with h1 | ⟨j, hj, h1⟩ | h1
      · cases h1
      · cases h1
      · obtain ⟨hd, hne⟩ := hR.2.2.2.1 a h1
        rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr))]
        refine ⟨by rw [hφd, hφd, hd, map_div₀, map_add, map_one, map_pow], fun h0 ↦ hne ?_⟩
        apply φ.injective
        rw [map_zero, map_add, map_one, map_pow]
        exact h0
    · intro q hmem hq1 P hP
      rcases hrn _ hmem with h1 | ⟨j, hj, h1⟩ | h1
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
  have hG' : Gen (constants M) (φ x) ρ' (e.read bs) := by
    obtain ⟨Ts, hTs⟩ : ∃ Ts : Subfield M, Ts = (adjoin (constants M)
        (insert (φ x) (ρ' '' {s | s ∈ (e.read bs).nodes}))).toSubfield := ⟨_, rfl⟩
    have hcT : ∀ c : M, c′ = 0 → c ∈ Ts := fun c hc ↦ by
      rw [hTs]
      exact (adjoin (constants M) _).algebraMap_mem (⟨c, hc⟩ : constants M)
    have hxT : φ x ∈ Ts := by
      rw [hTs]
      exact subset_adjoin (constants M) _ (Set.mem_insert _ _)
    have hnT : ∀ s ∈ (e.read bs).nodes, ρ' s ∈ Ts := fun s hs ↦ by
      rw [hTs]
      exact subset_adjoin (constants M) _ (Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩)
    have hiT : iM ∈ Ts := hcT _ hiM'
    have htT : ∀ j < n, tM j ∈ Ts := fun j hj ↦ by
      have := hnT _ (hτm j hj)
      rwa [hρ'τ j hj] at this
    have hSM : ∀ j < n, φ (S j) ∈ Ts := fun j hj ↦ by
      have hne : iM + iM ≠ 0 := by
        intro h0
        have : (2 : M) * iM = 0 := by linear_combination h0
        exact hiM0 ((mul_eq_zero.mp this).resolve_left two_ne_zero)
      have hSe : φ (S j) = (tM j - (tM j)⁻¹) / (iM + iM) := by
        rw [eq_div_iff hne, htinv j hj, htMdef]
        ring
      rw [hSe]
      exact div_mem (sub_mem (htT j hj) (inv_mem (htT j hj))) (add_mem hiT hiT)
    have hCM : ∀ j < n, φ (C j) ∈ Ts := fun j hj ↦ by
      have hCe : φ (C j) = tM j - iM * φ (S j) := by rw [htMdef]; ring
      rw [hCe]
      exact sub_mem (htT j hj) (mul_mem hiT (hSM j hj))
    have hET : ∀ z : E, φ z ∈ Ts := by
      intro z
      have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
          (insert x ((S '' {j | j < bs.length} ∪ C '' {j | j < bs.length}) ∪
            ρ '' {s | s ∈ (e.shadow bs).nodes}))) := hG z
      have hle : Subfield.closure (Set.range (algebraMap Kc E) ∪
          (insert x ((S '' {j | j < bs.length} ∪ C '' {j | j < bs.length}) ∪
            ρ '' {s | s ∈ (e.shadow bs).nodes}))) ≤ Ts.comap φ := by
        rw [Subfield.closure_le]
        rintro w (⟨k, rfl⟩ | hw)
        · exact hcT _ (by rw [hφd, deriv_algebraMap, hC, map_zero, map_zero])
        · rcases hw with hw | ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨s, hs, rfl⟩)
          · rw [hw]; exact hxT
          · exact hSM j hj
          · exact hCM j hj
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
  have key := hD (e.read bs) ans h _ _ hC' hconst' (φ x) ρ' hx' hR' hG'
  -- the multiples of the arguments
  have hcs1 : ∀ j < n, ∀ k : ℕ,
      (UT.csK (S j) (C j) k).2 ^ 2 + (UT.csK (S j) (C j) k).1 ^ 2 = 1 := by
    intro j hj k
    induction k with
    | zero => simp [UT.csK]
    | succ k ih =>
      simp only [UT.csK]
      linear_combination (S j ^ 2 + C j ^ 2) * ih + hSC j hj
  have hpow : ∀ j < n, ∀ k : ℕ,
      tM j ^ k = φ (UT.csK (S j) (C j) k).1 + iM * φ (UT.csK (S j) (C j) k).2 := by
    intro j hj k
    induction k with
    | zero => simp [UT.csK]
    | succ k ih =>
      rw [pow_succ, ih, htMdef]
      simp only [UT.csK, map_sub, map_add, map_mul]
      linear_combination (φ (UT.csK (S j) (C j) k).2 * φ (S j)) * hiM2
  have hpowinv : ∀ j < n, ∀ k : ℕ,
      (tM j ^ k)⁻¹ = φ (UT.csK (S j) (C j) k).1 - iM * φ (UT.csK (S j) (C j) k).2 := by
    intro j hj k
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    have h1 : φ (UT.csK (S j) (C j) k).2 ^ 2 + φ (UT.csK (S j) (C j) k).1 ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, hcs1 j hj k, map_one]
    rw [hpow j hj k]
    linear_combination h1 - φ (UT.csK (S j) (C j) k).2 ^ 2 * hiM2
  -- the value of the reading
  have hv : ∀ e' : UTN, e'.idxOK n = true → (∀ s ∈ (e'.core).nodes, s ∈ (e.shadow bs).nodes) →
      UE.val (φ x) ρ' (e'.read bs) = φ (e'.val x ρ S C) := by
    intro e'
    induction e' with
    | u w => intro _ hw; exact hvalmap w hw
    | add a c iha ihc =>
      intro hi hw
      simp only [UTN.idxOK, Bool.and_eq_true] at hi
      simp only [UTN.read, UTN.val, UE.val, map_add]
      rw [iha hi.1 (fun s hs ↦ hw s (List.mem_append_left _ hs)),
        ihc hi.2 (fun s hs ↦ hw s (List.mem_append_right _ hs))]
    | mul a c iha ihc =>
      intro hi hw
      simp only [UTN.idxOK, Bool.and_eq_true] at hi
      simp only [UTN.read, UTN.val, UE.val, map_mul]
      rw [iha hi.1 (fun s hs ↦ hw s (List.mem_append_left _ hs)),
        ihc hi.2 (fun s hs ↦ hw s (List.mem_append_right _ hs))]
    | neg a iha =>
      intro hi hw
      simp only [UTN.read, UTN.val, UE.val, map_neg]
      rw [iha hi hw]
    | inv a iha =>
      intro hi hw
      simp only [UTN.read, UTN.val, UE.val, map_inv₀]
      rw [iha hi hw]
    | sinK j k =>
      intro hi _
      simp only [UTN.idxOK, decide_eq_true_eq] at hi
      have hτv : UE.val (φ x) ρ' (UT.tau (UTN.arg bs j)) = tM j := hρ'τ j hi
      have hκv : UE.val (φ x) ρ' UT.kap = iM := hρ'κ
      simp only [UTN.read, UTN.sinR, UE.val, UTN.val, UT.upow_val]
      rw [hτv, hκv]
      have h2 : ((2 : ℚ) : M) * iM ≠ 0 := mul_ne_zero (by norm_num) hiM0
      rw [hpowinv j hi, hpow j hi, mul_inv_eq_iff_eq_mul₀ h2]
      push_cast
      ring
    | cosK j k =>
      intro hi _
      simp only [UTN.idxOK, decide_eq_true_eq] at hi
      have hτv : UE.val (φ x) ρ' (UT.tau (UTN.arg bs j)) = tM j := hρ'τ j hi
      simp only [UTN.read, UTN.cosR, UE.val, UTN.val, UT.upow_val]
      rw [hτv]
      rw [hpowinv j hi, hpow j hi]
      push_cast
      ring
  rw [hv e hidx hcsub] at key
  rw [hφ] at key
  exact key.trans
    (hasElementaryIntegral_elementary_iff isElementaryExtension_of_finiteDimensional _)

/-! ### The decision after the reading -/

/-- `κ = root(−1, 2)` and two exponentials: the certificate `expExpK` (the factorisation of
`k² + 1` by `autoK`) with the given order of the exponentials. -/
def expExpI (a₁ a₂ : UE) : UCert0 :=
  .expExpK (autoK 2 (-1)).1 (autoK 2 (-1)).2 2 (-1) a₁ a₂

/-- **The decision function**: `uDecide0`, then `expExpK` with the two orders of the first two
exponentials of the reading. -/
def dTrigN (bs : List UE) (e : UE) : Option Bool :=
  (uDecide0 e).orElse fun _ ↦
    match bs with
    | b₁ :: b₂ :: _ =>
      (uRun0 (expExpI (.mul UT.kap b₁) (.mul UT.kap b₂)) e).orElse fun _ ↦
        uRun0 (expExpI (.mul UT.kap b₂) (.mul UT.kap b₁)) e
    | _ => none

lemma dTrigN_ok (bs : List UE) : UOK (dTrigN bs) := by
  have h0 : UOK uDecide0 := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecide0_spec e ans h hC hc x ρ hx hR hG
  have hr : ∀ c : UCert0, UOK (uRun0 c) := fun c e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uRun0_spec c e ans h hC hc x ρ hx hR hG
  intro e ans h
  unfold dTrigN at h
  rcases orElse_some_T h with h | h
  · exact h0 e ans h
  · split at h
    · rcases orElse_some_T h with h | h
      · exact hr _ e ans h
      · exact hr _ e ans h
    · cases h

/-- **The decision of an expression with the sines and the cosines of several arguments.** -/
def tDecideN (bs : List UE) (e : UTN) : Option Bool := runTrigN (dTrigN bs) bs e

/-- **`tDecideN` is correct.** -/
theorem tDecideN_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideN bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigN_spec (dTrigN bs) (dTrigN_ok bs) bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
