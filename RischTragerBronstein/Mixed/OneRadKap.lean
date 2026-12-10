import RischTragerBronstein.Mixed.ConstQuartKap

/-!
# An `n`-th root rescaled by a rational constant: `ⁿ√a = ⁿ√κ · ⁿ√(a/κ)` (a124)

a88's `kapRun` (`UnifiedKappa.lean`) for every index `n ≥ 1`: in any realization the field is
extended by a root `γ` of an irreducible factor of `Xⁿ − κ` (a finite extension, `γ′ = 0`),
`θ̂ = θ/γ` realizes `ⁿ√(a/κ)`, and when `e[θ ↦ γ θ̂] = c γʲ · e[θ ↦ θ̂]` (checked in normal forms:
`e` is homogeneous of degree `j` in `θ` up to the factor `c`) the decision on `ê = e[θ ↦ θ̂]` is
the decision on `e`. Used with `κ` the part of the leading coefficient of the radicand that is
not an `n`-th power, so that the points at infinity of the new curve are rational over `ℚ`
(square roots: a116's `ConstQuartKap` in the variable `x`; cube roots: the projection of
`OneRadCube.lean` from the rational point at infinity).

* `sqKn`, `rtKn`, `powKU`, `kapNRun2`, `kapNRun`; **`kapN_core`**, **`kapNRun_ok`** (`UOK`).
-/

set_option linter.unusedSectionVars false

open Polynomial Differential IntermediateField

namespace Uni

open UE

/-- The node `ⁿ√κ`. -/
def sqKn (n : ℕ) (κ : ℚ) : UE := .root n (.cst κ)

/-- The node `ⁿ√(a/κ)`. -/
def rtKn (n : ℕ) (κ : ℚ) (a : UE) : UE := .root n (.mul (.cst κ⁻¹) a)

/-- `uʲ` as an expression. -/
def powKU (u : UE) : ℕ → UE
  | 0 => .cst 1
  | k + 1 => .mul u (powKU u k)

lemma val_powKU {E : Type*} [Field E] (x : E) (ρ : UE → E) (u : UE) :
    ∀ k : ℕ, UE.val x ρ (powKU u k) = UE.val x ρ u ^ k
  | 0 => by simp [powKU, UE.val]
  | k + 1 => by rw [powKU, UE.val, val_powKU x ρ u k, pow_succ, mul_comm]

lemma nodes_powKU (u : UE) : ∀ k : ℕ, ∀ m ∈ (powKU u k).nodes, m ∈ u.nodes
  | 0 => by simp [powKU, UE.nodes]
  | k + 1 => by
    intro m hm
    simp only [powKU, UE.nodes, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hm
    · exact nodes_powKU u k m hm

/-- **The decision after the rescaling `ⁿ√a = ⁿ√κ ⁿ√(a/κ)`**: `ê = e[ⁿ√a ↦ ⁿ√(a/κ)]`, the
check `e[ⁿ√a ↦ ⁿ√κ ⁿ√(a/κ)] = c (ⁿ√κ)ʲ ê` in normal forms, then `D` on `ê`. -/
def kapNRun2 (D : UE → Option Bool) (n j : ℕ) (c κ : ℚ) (a e : UE) : Option Bool :=
  if decide (0 < n) && decide (κ ≠ 0) && decide (c ≠ 0) && decide (UE.root n a ∈ e.nodes) &&
      decide (sqKn n κ ∉ e.nodes) && decide (rtKn n κ a ∉ e.nodes) &&
      decide (rtKn n κ a ∈ (UE.subR (.root n a) (rtKn n κ a) e).nodes) &&
      e.nodes.all (fun m ↦ decide (m = .root n a) ||
        decide (m ∈ (UE.subR (.root n a) (rtKn n κ a) e).nodes)) &&
      REL.zeroNF (UE.subR (.root n a) (.mul (sqKn n κ) (rtKn n κ a)) e)
        (.add (UE.subR (.root n a) (.mul (sqKn n κ) (rtKn n κ a)) e)
          (.neg (.mul (.cst c) (.mul (powKU (sqKn n κ) j)
            (UE.subR (.root n a) (rtKn n κ a) e))))) then
    D (UE.subR (.root n a) (rtKn n κ a) e)
  else none

/-- **The decision after the rescaling**, the root node of `e` read from its nodes; the
exponents `j < n` and the factors `c ∈ {1, κ⁻¹}` tried in turn. -/
def kapNRun (D : UE → Option Bool) (κ : ℚ) (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root n a] =>
    ((List.range n).flatMap fun j ↦ [(j, (1 : ℚ)), (j, κ⁻¹)]).findSome? fun jc ↦
      kapNRun2 D n jc.1 jc.2 κ a e
  | _ => none

set_option maxHeartbeats 3200000 in
-- the extension, the realizations and the generation
/-- **The core of `kapNRun`**: under the checks, the decision of a correct `D` on `ê` is the
decision on `e` (a88's `kap_core` for an index `n` and a factor `c γʲ`). -/
theorem kapN_core (D : UE → Option Bool) (hD : UOK D) (n j : ℕ) (c κ : ℚ) (a e : UE)
    (hn : 0 < n) (hκ : κ ≠ 0) (hc0 : c ≠ 0)
    (hr : UE.root n a ∈ e.nodes) (hsK : sqKn n κ ∉ e.nodes) (hrH : rtKn n κ a ∉ e.nodes)
    (hrHe : rtKn n κ a ∈ (UE.subR (.root n a) (rtKn n κ a) e).nodes)
    (hall : ∀ m ∈ e.nodes, m = .root n a ∨ m ∈ (UE.subR (.root n a) (rtKn n κ a) e).nodes)
    (hz : REL.zeroNF (UE.subR (.root n a) (.mul (sqKn n κ) (rtKn n κ a)) e)
        (.add (UE.subR (.root n a) (.mul (sqKn n κ) (rtKn n κ a)) e)
          (.neg (.mul (.cst c) (.mul (powKU (sqKn n κ) j)
            (UE.subR (.root n a) (rtKn n κ a) e))))) = true)
    (ans : Bool) (h : D (UE.subR (.root n a) (rtKn n κ a) e) = some ans)
    (K F : Type) [Field K] [Field F] [Algebra K F] [Differential K] [Differential F]
    [DifferentialAlgebra K F] [CharZero K] [CharZero F]
    (hC : ∀ c : K, c′ = 0) (_hconst : ∀ z : F, z′ = 0 → z ∈ Set.range (algebraMap K F))
    (x : F) (ρ : UE → F) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  set r : UE := UE.root n a with hrdef
  set sK := sqKn n κ with hsKdef
  set rH := rtKn n κ a with hrHdef
  set eh := UE.subR r rH e with hehdef
  set et := UE.subR r (.mul sK rH) e with hetdef
  -- the extension `F(γ)`, `γⁿ = κ`
  set P : F[X] := X ^ n - Polynomial.C ((κ : ℚ) : F) with hP
  have hPdeg : P.natDegree = n := by
    rw [hP]; exact natDegree_X_pow_sub_C
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hPdeg; omega
  have hPu : ¬IsUnit P := fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨g, hg, hgP⟩ := WfDvdMonoid.exists_irreducible_factor hPu hP0
  haveI : Fact (Irreducible g) := ⟨hg⟩
  haveI : FiniteDimensional F (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  letI : Differential (AdjoinRoot g) := differentialFiniteDimensional F (AdjoinRoot g)
  haveI hDA : DifferentialAlgebra F (AdjoinRoot g) := differentialAlgebraFiniteDimensional
  haveI hCZ : CharZero (AdjoinRoot g) :=
    charZero_of_injective_algebraMap (algebraMap F (AdjoinRoot g)).injective
  set φ : F →+* AdjoinRoot g := algebraMap F (AdjoinRoot g) with hφ
  have hφd : ∀ z : F, (φ z)′ = φ z′ := fun z ↦ deriv_algebraMap z
  set γ : AdjoinRoot g := AdjoinRoot.root g with hγ
  have hγP : aeval γ P = 0 := by
    obtain ⟨q, hq⟩ := hgP
    rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hγ2 : γ ^ n = ((κ : ℚ) : AdjoinRoot g) := by
    have e1 : aeval γ P = γ ^ n - φ ((κ : ℚ) : F) := by
      rw [hP, map_sub, map_pow, aeval_X, aeval_C]
    rw [e1, map_ratCast, sub_eq_zero] at hγP
    exact hγP
  have hκE : ((κ : ℚ) : AdjoinRoot g) ≠ 0 := by exact_mod_cast hκ
  have hγ0 : γ ≠ 0 := fun h0 ↦ hκE (by rw [← hγ2, h0, zero_pow (Nat.pos_iff_ne_zero.mp hn)])
  have hγ' : γ′ = 0 := by
    apply deriv_eq_zero_of_isAlgebraic
    refine ⟨X ^ n - Polynomial.C κ, fun h0 ↦ ?_, ?_⟩
    · have := congrArg natDegree h0
      rw [natDegree_X_pow_sub_C, natDegree_zero] at this
      omega
    · rw [map_sub, map_pow, aeval_X, aeval_C, hγ2, eq_ratCast, sub_self]
  -- the realization in `F(γ)`
  set ρ' : UE → AdjoinRoot g := fun m ↦
    if m = sK then γ else if m = rH then φ (ρ r) * γ⁻¹ else φ (ρ m) with hρ'
  have hsKrH : sK ≠ rH := by simp [hsKdef, hrHdef, sqKn, rtKn]
  have hρsK : ρ' sK = γ := by simp [hρ']
  have hρrH : ρ' rH = φ (ρ r) * γ⁻¹ := by simp [hρ', hsKrH.symm]
  have hnod : ∀ m ∈ e.nodes, ρ' m = φ (ρ m) := fun m hm ↦ by
    have h1 : m ≠ sK := fun h' ↦ hsK (h' ▸ hm)
    have h2 : m ≠ rH := fun h' ↦ hrH (h' ▸ hm)
    simp [hρ', h1, h2]
  set x' : AdjoinRoot g := φ x with hx'def
  have hx' : x'′ = 1 := by rw [hx'def, hφd, hx, map_one]
  have hrnodes : ∀ m ∈ a.nodes, m ∈ e.nodes := fun m hm ↦
    nodes_sub e r hr m (by simp [hrdef, nodes, hm])
  have hva : val x' ρ' a = φ (val x ρ a) :=
    UE.val_hom φ x ρ ρ' a fun m hm ↦ hnod m (hrnodes m hm)
  have hr2 : ρ r ^ n = val x ρ a := hR.1 n a hr
  -- the clauses of the new roots
  have hcl : ∀ m ∈ (UE.mul sK rH).nodes, m ∈ e.nodes ∨
      ∃ k b, m = UE.root k b ∧ ρ' (UE.root k b) ^ k = val x' ρ' b := by
    intro m hm
    simp only [hsKdef, hrHdef, sqKn, rtKn, nodes, List.mem_append, List.mem_singleton,
      List.nil_append] at hm
    rcases hm with rfl | (hm | rfl)
    · exact Or.inr ⟨n, .cst κ, rfl, by
        rw [show UE.root n (.cst κ) = sK from rfl, hρsK, hγ2]; rfl⟩
    · exact Or.inl (hrnodes m hm)
    · refine Or.inr ⟨n, .mul (.cst κ⁻¹) a, rfl, ?_⟩
      rw [show UE.root n (.mul (.cst κ⁻¹) a) = rH from rfl, hρrH]
      simp only [UE.val, hva]
      rw [mul_pow, ← map_pow, hr2, inv_pow, hγ2]
      push_cast
      ring
  have hclH : ∀ m ∈ rH.nodes, m ∈ e.nodes ∨
      ∃ k b, m = UE.root k b ∧ ρ' (UE.root k b) ^ k = val x' ρ' b := fun m hm ↦
    hcl m (by simp only [nodes, List.mem_append]; exact Or.inr hm)
  have hRt : Realizes x' ρ' et := UE.realizes_hom φ hφd x ρ ρ' e et hR hnod fun m hm ↦ by
    rcases UE.nodes_subR r _ e m hm with h' | h'
    · exact Or.inl h'
    · exact hcl m h'
  have hRh : Realizes x' ρ' eh := UE.realizes_hom φ hφd x ρ ρ' e eh hR hnod fun m hm ↦ by
    rcases UE.nodes_subR r _ e m hm with h' | h'
    · exact Or.inl h'
    · exact hclH m h'
  -- `e = c γʲ ê`
  have hvt : val x' ρ' et = φ (val x ρ e) := by
    refine UE.val_subR φ x ρ ρ' r _ ?_ e fun m hm _ ↦ hnod m hm
    have hvsK : UE.val (φ x) ρ' sK = γ := hρsK
    have hvrH : UE.val (φ x) ρ' rH = φ (ρ r) * γ⁻¹ := hρrH
    simp only [UE.val]
    rw [hvsK, hvrH]
    field_simp
  have hz' := REL.zeroNF_val x' ρ' et _ hRt hx' hz
  have hvsK : UE.val x' ρ' sK = γ := hρsK
  simp only [UE.val] at hz'
  rw [val_powKU, hvsK, hvt] at hz'
  have hve : φ (val x ρ e) = ((c : ℚ) : AdjoinRoot g) * γ ^ j * val x' ρ' eh := by
    linear_combination hz'
  -- the constants of `F(γ)` and the generation
  letI : Differential (constants (AdjoinRoot g)) := ⟨0⟩
  haveI hDAc : DifferentialAlgebra (constants (AdjoinRoot g)) (AdjoinRoot g) := ⟨fun c ↦ c.2⟩
  have hCc : ∀ c : (constants (AdjoinRoot g)), c′ = 0 := fun _ ↦ rfl
  haveI hcharC : CharZero (constants (AdjoinRoot g)) := ⟨fun a b h ↦ by
    have := congrArg (fun z : (constants (AdjoinRoot g)) ↦ (z : AdjoinRoot g)) h
    simpa using this⟩
  have hconstc : ∀ z : AdjoinRoot g, z′ = 0 →
      z ∈ Set.range (algebraMap (constants (AdjoinRoot g)) (AdjoinRoot g)) :=
    fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
  have hGh : Gen (constants (AdjoinRoot g)) x' ρ' eh := by
    intro z
    set M := adjoin (constants (AdjoinRoot g)) (insert x' (ρ' '' {t | t ∈ eh.nodes})) with hM
    have hconstM : ∀ c : AdjoinRoot g, c′ = 0 → c ∈ M := fun c hc ↦ by
      obtain ⟨c', rfl⟩ := hconstc c hc
      exact M.algebraMap_mem c'
    have hγM : γ ∈ M := hconstM γ hγ'
    have hnM : ∀ m ∈ eh.nodes, ρ' m ∈ M := fun m hm ↦
      subset_adjoin _ _ (Or.inr ⟨m, hm, rfl⟩)
    -- the image of `F`
    let M₀ : IntermediateField K F :=
      (M.toSubfield.comap φ).toIntermediateField fun c ↦ by
        change φ (algebraMap K F c) ∈ M
        apply hconstM
        rw [hφd, deriv_algebraMap, hC c, map_zero, map_zero]
    have hFM : ∀ w : F, φ w ∈ M := by
      intro w
      have hle : adjoin K (insert x (ρ '' {t | t ∈ e.nodes})) ≤ M₀ := by
        rw [adjoin_le_iff]
        rintro w (hw | ⟨m, hm, rfl⟩)
        · rw [hw]
          change φ x ∈ M
          exact subset_adjoin _ _ (Or.inl rfl)
        · change φ (ρ m) ∈ M
          rcases hall m hm with rfl | hm'
          · have : φ (ρ r) = γ * ρ' rH := by rw [hρrH]; field_simp
            rw [this]
            exact mul_mem hγM (hnM rH hrHe)
          · rw [← hnod m hm]
            exact hnM m hm'
      exact hle (hG w)
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq]
    induction q using Polynomial.induction_on with
    | C c => rw [aeval_C]; exact hFM c
    | add q s hq hs => rw [map_add]; exact add_mem hq hs
    | monomial k c ih =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
      exact mul_mem ih hγM
  -- the decision
  have key := hD eh ans h (constants (AdjoinRoot g)) (AdjoinRoot g) hCc hconstc x' ρ' hx' hRh hGh
  rw [key, ← hasElementaryIntegral_elementary_iff (K := AdjoinRoot g)
    isElementaryExtension_of_finiteDimensional (UE.val x ρ e)]
  change HasElementaryIntegral (UE.val x' ρ' eh) ↔ HasElementaryIntegral (φ (UE.val x ρ e))
  rw [hve]
  set k : AdjoinRoot g := ((c : ℚ) : AdjoinRoot g) * γ ^ j with hkdef
  have hcE : ((c : ℚ) : AdjoinRoot g) ≠ 0 := by exact_mod_cast hc0
  have hk0 : k ≠ 0 := mul_ne_zero hcE (pow_ne_zero _ hγ0)
  have hk' : k′ = 0 := by
    rw [hkdef, Derivation.leibniz, Derivation.leibniz_pow, hγ']
    have : ((c : ℚ) : AdjoinRoot g)′ = 0 := by
      rw [← map_ratCast (algebraMap F (AdjoinRoot g)), hφd]
      rw [show ((c : ℚ) : F)′ = 0 from by
        rw [← map_ratCast (algebraMap K F), deriv_algebraMap, hC, map_zero]]
      exact map_zero _
    rw [this]; simp
  constructor
  · intro h1
    exact h1.const_mul k hk'
  · intro h1
    have h2 := h1.const_mul k⁻¹ (by rw [Derivation.leibniz_inv, hk']; simp)
    rwa [← mul_assoc, inv_mul_cancel₀ hk0, one_mul] at h2

/-- **`kapNRun` is correct** for every correct decider `D` and every `κ`. -/
theorem kapNRun_ok (D : UE → Option Bool) (hD : UOK D) (κ : ℚ) : UOK (kapNRun D κ) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold kapNRun at h
  split at h
  · rename_i n a _
    obtain ⟨jc, -, h⟩ := List.exists_of_findSome?_eq_some h
    unfold kapNRun2 at h
    split_ifs at h with hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hg
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hκ⟩, hc0⟩, hr⟩, hsK⟩, hrH⟩, hrHe⟩, hall⟩, hz⟩ := hg
    exact kapN_core D hD n jc.1 jc.2 κ a e hn hκ hc0 hr hsK hrH hrHe hall hz ans h K F hC hconst
      x ρ hx hR hG
  · cases h

end Uni
