import RischTragerBronstein.Mixed.UnifiedAsinLog
import RischTragerBronstein.Mixed.UnifiedMonoLD

/-!
# #581 fast: the residue at `θ = 0` read as one monomial

a103's `LG.acCore` decides `∫ (g/θ + h)` not elementary when `(g/θ′)′ ≠ 0`, and proves the latter
by a normal form of the derivative of the residue (`nzTK`): for #581 the residue is a sum of 44
terms after the conic is read on a line, and that test costs most of the 7–10 s.

Here the terms of `g` are regrouped by their root factors (untrusted, `LGM.monoG`): every term is
`c · ∏ fᵏ · ∏ yᵢ^{kᵢ + nᵢ jᵢ}` with rational factors `f` and roots `yᵢ = root(nᵢ, aᵢ)` of rational
functions; with the exponents `kᵢ` of the first term, `g = R · ∏ yᵢ^{kᵢ}` with
`R = ∑ c · ∏ fᵏ · ∏ aᵢ^{jᵢ}` a rational function. The proposal `g₁ = R · ∏ yᵢ^{kᵢ}` replaces `g` in
the one zero test `e ≡ g₁/θ + h` (`acCoreM`), and the residue `ρ = g₁ /(r_e/s_e)` is a monomial in
rational functions and roots: `ρ′ = (N/D) ρ` (`ML.monoLD_spec`), so `N ≠ 0` as a polynomial makes
`ρ′ ≠ 0` (`acCoreM_spec`). Without the regrouping (`monoG = none`) `acDM` falls back to a103's
`acCore` (`acDM_ok`). `lgBM`, `lgBM_spec`: a103's route `lgB` with `acDM`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace LG

open UE TP CPoly

/-! ### The regrouping (untrusted) -/

/-- `aᵏ` for a rational function. -/
def rfPowN (a : RF) : ℕ → RF
  | 0 => rfC 1
  | k + 1 => rfMul a (rfPowN a k)

/-- `aᵏ`, `k ∈ ℤ`. -/
def rfPowI (a : RF) (k : Int) : RF :=
  if 0 ≤ k then rfPowN a k.toNat else rfInv (rfPowN a (-k).toNat)

/-- The exponent of `r` in a product. -/
def expOf (fs : SPX.Fac) (r : UE) : Int := (fs.filter fun f ↦ f.1 == r).foldl (fun s f ↦ s + f.2) 0

/-- The rational part of one term `c · ∏ fᵏ · ∏ yᵢ^{kᵢ + nᵢ jᵢ}`: `c · ∏ fᵏ · ∏ aᵢ^{jᵢ}`. -/
def termRat (base : List (UE × Int)) (t : ℚ × SPX.Fac) : Option RF := do
  let rat ← t.2.foldlM (fun (acc : RF) f ↦
    if isRootR f.1 then
      if base.any (fun b ↦ b.1 == f.1) then some acc else none
    else (ratOf (SPX.pwI f.1 f.2)).map fun r ↦ rfMul acc r) (rfC t.1)
  base.foldlM (fun (acc : RF) b ↦
    match b.1 with
    | .root n a =>
      let d := expOf t.2 b.1 - b.2
      if n = 0 || d % (n : Int) ≠ 0 then none else
      (ratOf a).map fun r ↦ rfMul acc (rfPowI r (d / (n : Int)))
    | _ => none) rat

/-- `∏ yᵢ^{kᵢ}`. -/
def prodUE : List (UE × Int) → UE
  | [] => .cst 1
  | [b] => SPX.pwI b.1 b.2
  | b :: bs => .mul (SPX.pwI b.1 b.2) (prodUE bs)

/-- **The proposal** `g₁ = R · ∏ yᵢ^{kᵢ}` for the sum of the terms `ts`. -/
def monoG (ts : List (ℚ × SPX.Fac)) : Option UE := do
  let t0 ← ts.head?
  let rts : List UE := (ts.flatMap fun t ↦ t.2.filterMap fun f ↦
    if isRootR f.1 then some f.1 else none).eraseDups
  let base : List (UE × Int) := (rts.map fun r ↦ (r, expOf t0.2 r)).filter fun b ↦ b.2 != 0 ||
    ts.any fun t ↦ expOf t.2 b.1 != 0
  let parts ← ts.mapM (termRat base)
  let R := rfN (parts.foldl rfAdd (rfC 0))
  if rfZ R then none else
  pure (.mul (rfUE R) (prodUE base))

/-! ### The check with a monomial residue -/

/-- The residue `g/θ′` a monomial with a nonzero logarithmic derivative. -/
def monoOK (g : UE) (re se : CPoly ℚ) : Bool :=
  match ML.monoLD (.mul g (.inv (rfUE (re, se)))) with
  | some ND => !isZero ND.1
  | none => false

/-- **The checks**: as `acCore`, the residue `g/θ′` a monomial with a nonzero logarithmic
derivative `N/D` (`ML.monoLD`) in place of the normal form of its derivative. -/
def acCoreM (e u g h : UE) (re se : CPoly ℚ) : Bool :=
  e.nodes.all (fun m ↦ decide (m = UE.atan u) || isRootR m) &&
  (decide (UE.atan u ∈ e.nodes) && (primChk true u re se && (squarefreeCheck se &&
  (!isZero re && (decide ((trim re).length < (trim se).length) &&
  (g.nodes.all (fun m ↦ decide (m ∈ e.nodes) && isRootR m) &&
  (h.nodes.all (fun m ↦ decide (m ∈ e.nodes) && isRootR m) &&
  (monoOK g re se &&
  RS.zeroTK 1 e (.add e (.neg (.add (.mul g (.inv (.atan u))) h)))))))))))

set_option maxHeartbeats 1600000 in
/-- **The answer *not elementary* is correct**, by `ACC.ac_not_elem` (the residue's derivative
nonzero by `ML.monoLD_spec`). -/
theorem acCoreM_spec (e u g h : UE) (re se : CPoly ℚ)
    (hc : acCoreM e u g h re se = true)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) :
    ¬HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold acCoreM at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    Bool.or_eq_true] at hc
  obtain ⟨hnodes, hmem, hpc, hsesq, hre0, hrese, hgn, hhn, hmono, hz⟩ := hc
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
  -- the residue is not constant: a monomial with a nonzero logarithmic derivative
  have hres : (UE.val x ρ g / θ′)′ ≠ 0 := by
    unfold monoOK at hmono
    split at hmono
    · next ND hND =>
      simp only [Bool.not_eq_true'] at hmono
      have hgn' : ∀ m ∈ (UE.mul g (.inv (rfUE (re, se)))).nodes, m ∈ e.nodes := by
        intro m hm
        simp only [UE.nodes, List.mem_append] at hm
        rcases hm with hm | hm
        · exact (hgn m hm).1
        · rw [rfUE_nodes] at hm
          cases hm
      obtain ⟨h0, hD, hd⟩ := ML.monoLD_spec x ρ e hR hx hnzE _ ND.1 ND.2 hND hgn'
      have hv : UE.val x ρ (UE.mul g (.inv (rfUE (re, se)))) = UE.val x ρ g / θ′ := by
        simp only [UE.val, val_rfUE]
        rw [hθ, ← div_eq_mul_inv]
      rw [hv] at h0 hd
      rw [hd]
      exact mul_ne_zero (div_ne_zero (hnzE _ hmono) hD) h0
    · cases hmono
  -- the integrand
  have hv := RS.zeroTK_val x ρ 1 e _ hR hx hz
  simp only [UE.val] at hv
  have hval : UE.val x ρ e = UE.val x ρ g / θ + UE.val x ρ h := by
    rw [div_eq_mul_inv]
    linear_combination hv
  rw [hval]
  exact ACC.ac_not_elem hC x θ hx (toPoly re) (toPoly se) hθ (squarefreeCheck_sound hsesq)
    (degree_lt_of_trim_length_lt hrese) (hnz0 re hre0) R hRp hgen _ _ hg hh hres

/-- **The decider**: a103's `acD` reading; the terms with `θ⁻¹` regrouped into one monomial
(`monoG`, then `acCoreM`), else a103's check `acCore`. -/
def acDM (e : UE) : Option Bool :=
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
      let h := SPX.sumUE hts
      match monoG gts with
      | some g₁ => if acCoreM e u g₁ h r.1 r.2 then some false else none
      | none =>
        let g := SPX.sumUE gts
        match dUE (.mul g (.inv (rfUE (r.1, r.2)))) with
        | some dρ => if acCore e u g h r.1 r.2 dρ then some false else none
        | none => none
    | none => none
  | _ => none

lemma acDM_ok : UOK acDM := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  unfold acDM at h
  try dsimp only at h
  split at h
  · split at h
    · try dsimp only at h
      split_ifs at h with h1
      split at h
      · split_ifs at h with h2
        obtain rfl := (Option.some.inj h).symm
        simp only [Bool.false_eq_true, false_iff]
        exact acCoreM_spec e _ _ _ _ _ h2 hC x ρ hx hR hG
      · split at h
        · split_ifs at h with h2
          obtain rfl := (Option.some.inj h).symm
          simp only [Bool.false_eq_true, false_iff]
          exact acCore_spec e _ _ _ _ _ _ h2 hC x ρ hx hR hG
        · cases h
    · cases h
  · cases h

/-- `acDM` after the first conic on a line and the radicals normalized. -/
def acDM₁ (e : UE) : Option Bool := asnDC (RNG.rnRun (dzRun acDM)) e

lemma acDM₁_ok : UOK acDM₁ := asnDC_ok _ (RNG.rnRun_ok _ (dzRun_ok _ acDM_ok))

/-- **The route**: the real branch of `brFind`, then `lgSplit acDM₁`. -/
def lgBM (e : UE) : Option Bool :=
  match brFind e with
  | some pl => brRun (lgSplit acDM₁) pl e
  | none => lgSplit acDM₁ e

/-- **`lgBM` is correct**, under `RealBranch` for the plan of `brFind`. -/
theorem lgBM_spec (e : UE) (ans : Bool) (h : lgBM e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB1 : ∀ pl, brFind e = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  have hD := lgSplit_ok acDM₁ acDM₁_ok
  unfold lgBM at h
  split at h
  next pl hpl => exact brRun_spec _ hD pl e ans h hC hconst x ρ hx hR hG (hB1 pl hpl)
  next => exact hD e ans h K' F' hC hconst x ρ hx hR hG

end LG

end Uni
