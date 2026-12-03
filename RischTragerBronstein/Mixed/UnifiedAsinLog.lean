import RischTragerBronstein.Mixed.AsinLogCore
import RischTragerBronstein.Mixed.UnifiedAsinRS

/-!
# `log θ` integrated by parts, then a pole at `θ = 0` over radicals (#581)

`(G log θ)′ + g/θ + h`, `θ = acos(x/4)`, `G = (2/3)(3x − 1)^{1/4}`, `g, h` in the field of the
radicals `√(16 − x²)`, `(3x − 1)^{1/4}`, `(2x − 1)^{1/4}`.

* **The integration by parts** (`LG.lgSplit`): the terms of `e` containing the node `L = log u`
  (once) give `A` (`e = A L + C`); `G` with `G′ = A` proposed for `A = c · root(n, p)ᵏ`, `p` of
  degree `1` (`G = c n/((k + n) p′) · root(n, p)^(k + n)`, untrusted); `e₁ = C − G L′`;
  `e = (q G L)′ + e₁` checked in normal forms (`tpChk`), and `e₁` decided in its own field, the
  nodes of `e` put back (`tpRem_ok`).
* **The pole at `θ = 0`** (`LG.acD`, after the conic on a line, `asnDC`): one arctangent
  `θ = atan u` with `θ′ = r_e/s_e ∈ ℚ(w)` (`primChk`, `s_e` squarefree, `deg r_e < deg s_e`), the
  other nodes roots of rational functions; `e₁ ≡ g/θ + h` (zero test), `(g/θ′)′ ≠ 0` (its normal
  form has a numerator known nonzero: `nzTK`); `ACC.ac_not_elem`: not elementary (`acCore_spec`).
* `lgB`: the real branch of `brFind`, then `lgSplit` with `asnDC (RNG.rnRun (dzRun acD))`
  (`lgB_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace LG

open UE TP CPoly

/-! ### A nonzero test -/

/-- The normal form of `u` has a numerator known nonzero (`k` levels of elimination). -/
def nzTK (k : ℕ) (ctx u : UE) : Bool :=
  match AX.nfK k (AX.fList ctx 2) ctx (sInv u) with
  | some r => AX.nzT ctx (fun j ↦ (AX.fList ctx 2).getD j false) k r.1
  | none => false

lemma nzTK_val {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (k : ℕ) (ctx u : UE) (hR : Realizes x ρ ctx) (hx : x′ = 1) (h : nzTK k ctx u = true) :
    UE.val x ρ u ≠ 0 := by
  unfold nzTK at h
  split at h
  · rename_i r hr
    have hfl := AX.fList_ok x ρ ctx hR hx 2
    have hcl := AX.pev_clE x ρ ctx hR hx
    have hX := AX.nzT_ne x ρ ctx hR hx _ hfl k
    have hsm := AX.smE_ok x ρ ctx hR hx _ hfl
    obtain ⟨⟨n₁, q₁⟩, v⟩ := AX.nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
    rw [val_sInv] at v
    rw [v, AX.ev]
    exact mul_ne_zero (hX _ h) (inv_ne_zero (mul_ne_zero (LD.mev_ne_zero _ _ _ hfl n₁) q₁))
  · cases h

/-! ### The pole at `θ = 0` -/

lemma polyUE_nodes : ∀ p : CPoly ℚ, (polyUE p).nodes = []
  | [] => rfl
  | c :: p => by
    change (UE.add (.cst c) (.mul .x (polyUE p))).nodes = []
    simp [UE.nodes, polyUE_nodes p]

lemma rfUE_nodes (r : RF) : (rfUE r).nodes = [] := by
  unfold rfUE
  split_ifs
  · exact polyUE_nodes _
  · simp [UE.nodes, polyUE_nodes]

/-- A root of a rational function (no node in the radicand), of positive order. -/
def isRootR : UE → Bool
  | .root n a => decide (0 < n) && (a.nodes.isEmpty &&
      match ratOf a with
      | some ND => !isZero ND.1 && !isZero ND.2
      | none => false)
  | _ => false

/-- **The checks**: one arctangent `atan u` with `θ′ = r_e/s_e`, the other nodes roots of rational
functions; `e ≡ g/θ + h`, `g`, `h` with root nodes only; `(g/θ′)′` nonzero. -/
def acCore (e u g h : UE) (re se : CPoly ℚ) (dρ : UE) : Bool :=
  e.nodes.all (fun m ↦ decide (m = UE.atan u) || isRootR m) &&
  (decide (UE.atan u ∈ e.nodes) && (primChk true u re se && (squarefreeCheck se &&
  (!isZero re && (decide ((trim re).length < (trim se).length) &&
  (g.nodes.all (fun m ↦ decide (m ∈ e.nodes) && isRootR m) &&
  (h.nodes.all (fun m ↦ decide (m ∈ e.nodes) && isRootR m) &&
  (RS.zeroTK 1 e (.add e (.neg (.add (.mul g (.inv (.atan u))) h))) &&
  (decide (dUE (.mul g (.inv (rfUE (re, se)))) = some dρ) &&
  nzTK 1 e dρ)))))))))

set_option maxHeartbeats 1600000 in
/-- **The answer *not elementary* is correct**, by `ACC.ac_not_elem`. -/
theorem acCore_spec (e u g h : UE) (re se : CPoly ℚ) (dρ : UE)
    (hc : acCore e u g h re se dρ = true)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) :
    ¬HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold acCore at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    Bool.or_eq_true] at hc
  obtain ⟨hnodes, hmem, hpc, hsesq, hre0, hrese, hgn, hhn, hz, hdρ, hnz⟩ := hc
  set θ := ρ (UE.atan u) with hθdef
  have hnzE : ∀ q : CPoly ℚ, isZero q = false → aeval x (toPoly q) ≠ 0 :=
    fun q hq ↦ Curves.MT.Front.P_ne_zero hC x hx q hq
  have hnz0 : ∀ q : CPoly ℚ, isZero q = false → toPoly q ≠ 0 := fun q hq h0 ↦ by
    rw [(isZero_iff q).mpr h0] at hq
    cases hq
  have hθ : θ′ = aeval x (toPoly re) / aeval x (toPoly se) :=
    prim_deriv true u re se hpc hC x ρ hx e hR hmem
  -- the roots
  set R : Finset E := ((e.nodes.filter isRootR).map ρ).toFinset with hRdef
  have hRm : ∀ m ∈ e.nodes, isRootR m = true → ρ m ∈ R := fun m hm hr ↦
    List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨hm, hr⟩))
  have hRp : ∀ r ∈ R, r ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ r ^ n ∈ adjoin Kc ({x} : Set E) := by
    intro r hr
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    obtain ⟨hm, hrt⟩ := List.mem_filter.mp hm
    cases m with
    | root n a =>
      unfold isRootR at hrt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrt
      obtain ⟨hn, -, hrat⟩ := hrt
      split at hrat
      · next ND hND =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrat
        have hval := ratOf_val x ρ (fun q hq ↦ hnzE q hq) a ND hND
        have hpow : ρ (UE.root n a) ^ n = UE.val x ρ a := hR.1 n a hm
        have ha : UE.val x ρ a = aeval x (toPoly ND.1) / aeval x (toPoly ND.2) := hval
        have ha0 : UE.val x ρ a ≠ 0 := by
          rw [ha]
          exact div_ne_zero (hnzE _ hrat.1) (hnzE _ hrat.2)
        refine ⟨fun h0 ↦ ha0 (by rw [← hpow, h0, zero_pow hn.ne']), n, hn, ?_⟩
        rw [hpow, ha]
        exact div_mem (aeval_mem_adj x _) (aeval_mem_adj x _)
      · cases hrat
    | x => simp [isRootR] at hrt
    | cst _ => simp [isRootR] at hrt
    | add _ _ => simp [isRootR] at hrt
    | mul _ _ => simp [isRootR] at hrt
    | neg _ => simp [isRootR] at hrt
    | inv _ => simp [isRootR] at hrt
    | exp _ => simp [isRootR] at hrt
    | log _ => simp [isRootR] at hrt
    | atan _ => simp [isRootR] at hrt
  have hgen : ∀ z : E, z ∈ adjoin Kc (insert x (insert θ (R : Set E))) := fun z ↦ by
    refine adjoin_le_iff.mpr ?_ (hG z)
    rintro w (rfl | ⟨m, hm, rfl⟩)
    · exact subset_adjoin Kc _ (by simp)
    · rcases hnodes m hm with h1 | h1
      · rw [h1]
        exact subset_adjoin Kc _ (by simp [hθdef])
      · exact subset_adjoin Kc _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Finset.mem_coe.mpr (hRm m hm h1))))
  have hmemR : ∀ v : UE, (∀ m ∈ v.nodes, m ∈ e.nodes ∧ isRootR m = true) →
      UE.val x ρ v ∈ adjoin Kc (insert x (R : Set E)) := fun v hv ↦
    UE.val_mem_of_nodes x ρ _ (subset_adjoin Kc _ (by simp)) _ fun m hm ↦
      subset_adjoin Kc _ (Set.mem_insert_of_mem _
        (Finset.mem_coe.mpr (hRm m (hv m hm).1 (hv m hm).2)))
  have hg := hmemR g hgn
  have hh := hmemR h hhn
  -- the residue is not constant
  have hres : (UE.val x ρ g / θ′)′ ≠ 0 := by
    have h1 := nzTK_val x ρ 1 e dρ hR hx hnz
    have hgn' : ∀ m ∈ (UE.mul g (.inv (rfUE (re, se)))).nodes, m ∈ e.nodes := by
      intro m hm
      simp only [UE.nodes, List.mem_append] at hm
      rcases hm with hm | hm
      · exact (hgn m hm).1
      · rw [rfUE_nodes] at hm
        cases hm
    rw [dUE_val x ρ hR hx _ dρ hgn' hdρ] at h1
    simp only [UE.val, val_rfUE] at h1
    rw [hθ, div_eq_mul_inv]
    exact h1
  -- the integrand
  have hv := RS.zeroTK_val x ρ 1 e _ hR hx hz
  simp only [UE.val] at hv
  have hval : UE.val x ρ e = UE.val x ρ g / θ + UE.val x ρ h := by
    rw [div_eq_mul_inv]
    linear_combination hv
  rw [hval]
  exact ACC.ac_not_elem hC x θ hx (toPoly re) (toPoly se) hθ (squarefreeCheck_sound hsesq)
    (degree_lt_of_trim_length_lt hrese) (hnz0 re hre0) R hRp hgen _ _ hg hh hres

/-- **The decider** (untrusted reading, checked by `acCore`): one arctangent, the terms with
`θ⁻¹` and without `θ`. -/
def acD (e : UE) : Option Bool :=
  let ns := e.nodes.eraseDups
  let atans := ns.filter fun n ↦ match n with
    | .atan _ => true
    | _ => false
  match atans with
  | [.atan u] =>
    match ratOf u with
    | some ND =>
      let r := rfN (sub (mul (deriv ND.1) ND.2) (mul ND.1 (deriv ND.2)),
        add (mul ND.1 ND.1) (mul ND.2 ND.2))
      let θN := UE.atan u
      let ts := SPX.terms e
      let gts := ts.filterMap fun t ↦
        if (t.2.filter fun f ↦ f.1 == θN) == [(θN, -1)] then
          some (t.1, t.2.filter fun f ↦ f.1 != θN) else none
      let hts := ts.filter fun t ↦ t.2.all fun f ↦ f.1 != θN
      if gts.length + hts.length ≠ ts.length || gts.isEmpty then none else
      let g := SPX.sumUE gts
      let h := SPX.sumUE hts
      match dUE (.mul g (.inv (rfUE (r.1, r.2)))) with
      | some dρ => if acCore e u g h r.1 r.2 dρ then some false else none
      | none => none
    | none => none
  | _ => none

lemma acD_ok : UOK acD := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  unfold acD at h
  try dsimp only at h
  split at h
  · split at h
    · try dsimp only at h
      split_ifs at h with h1
      split at h
      · split_ifs at h with h2
        obtain rfl := (Option.some.inj h).symm
        simp only [Bool.false_eq_true, false_iff]
        exact acCore_spec e _ _ _ _ _ _ h2 hC x ρ hx hR hG
      · cases h
    · cases h
  · cases h

/-- `acD` after the first conic on a line and the radicals normalized (as `asnTX`). -/
def acD₁ (e : UE) : Option Bool := asnDC (RNG.rnRun (dzRun acD)) e

lemma acD₁_ok : UOK acD₁ := asnDC_ok _ (RNG.rnRun_ok _ (dzRun_ok _ acD_ok))

/-! ### The integration by parts against `log u` -/

/-- **The proposal** (untrusted): the node `L`, `G` with `G′ = A`, and `e₁ = C − G L′`. -/
def lgPrep (e : UE) : Option (UE × UE × UE) :=
  match e.nodes.eraseDups.find? fun n ↦ match n with
    | .log _ => true
    | _ => false with
  | none => none
  | some L =>
    let ts := SPX.terms e
    let lts := ts.filter fun t ↦ t.2.any fun f ↦ f.1 == L
    if !(lts.all fun t ↦ t.2.all fun f ↦ f.1 != L || f.2 == 1) then none else
    let ats := SPX.mergeTerms (lts.map fun t ↦ (t.1, t.2.filter fun f ↦ f.1 != L))
    let cts := ts.filter fun t ↦ t.2.all fun f ↦ f.1 != L
    match ats with
    | [(c, [(.root n p, k)])] =>
      match polyOf p, dUE L with
      | some pp, some dL =>
        if (trim pp).length ≠ 2 then none else
        let p1 := (trim pp).getD 1 0
        let j : Int := k + n
        if j = 0 || p1 = 0 then none else
        let κ : ℚ := c * n / (j * p1)
        let G := UE.mul (.cst κ) (SPX.pwI (.root n p) j)
        some (L, G, .add (SPX.sumUE cts) (.neg (.mul G dL)))
      | _, _ => none
    | _ => none

/-- **`e = (q G L)′ + e₁` checked, `e₁` decided by `D₀`** in its own field (`tpRem_ok`). -/
def lgSplit (D0 : UE → Option Bool) (e : UE) : Option Bool :=
  match lgPrep e with
  | some (L, G, e₁) =>
    if tpChk (AX.fList e 2) e (.mul G L) e₁ && zOK e₁ (tpR e e₁) then
      -- `e₁ ≡ 0` (an exact derivative): nothing to decide here (the tool's choice)
      if MG.zeroT e e₁ then none else D0 e₁
    else none
  | none => none

lemma lgSplit_ok (D0 : UE → Option Bool) (hD0 : UOK D0) : UOK (lgSplit D0) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold lgSplit at h
  split at h
  · split_ifs at h with h1 h2
    simp only [Bool.and_eq_true] at h1
    exact tpRem_ok D0 hD0 e _ _ ans h1.1 h1.2 h hC hconst x ρ hx hR hG
  · cases h

/-- **The route**: the real branch of `brFind`, then `lgSplit acD₁`. -/
def lgB (e : UE) : Option Bool :=
  match brFind e with
  | some pl => brRun (lgSplit acD₁) pl e
  | none => lgSplit acD₁ e

/-- **`lgB` is correct**, under `RealBranch` for the plan of `brFind`. -/
theorem lgB_spec (e : UE) (ans : Bool) (h : lgB e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB1 : ∀ pl, brFind e = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  have hD := lgSplit_ok acD₁ acD₁_ok
  unfold lgB at h
  split at h
  next pl hpl => exact brRun_spec _ hD pl e ans h hC hconst x ρ hx hR hG (hB1 pl hpl)
  next => exact hD e ans h K' F' hC hconst x ρ hx hR hG

/-- **When to try `lgB`** (the tool's choice): the logarithm of an arcsine. -/
def lgGate (e : UE) : Bool :=
  e.nodes.any fun n ↦ match n with
    | .log (.atan a) => a.nodes.any fun m ↦ match m with
      | .root 2 _ => true
      | _ => false
    | _ => false

end LG

end Uni
