import RischTragerBronstein.Mixed.Read196
import RischTragerBronstein.Mixed.ProdBranch

/-!
# The branch hypotheses hold in the field of the functions (a228)

The deciders that read a radical on its real branch (`Mixed/RealBranch.lean`,
`Mixed/ProdBranch.lean`) are proved correct in every realization of the nodes satisfying a named
hypothesis: `RealBranch x ρ pl` (`root(n, rⁿ s) = σ r root(n, s)`), `ProdBranch x ρ pl`
(`root(2, a) root(2, b) = σ r root(2, c)`), `ExpInv x ρ b` (`exp(−b) = 1/exp(b)`). Here each
hypothesis is proved for the realization by the functions themselves: the differential field
`RF z₀ ov0 e` generated over `ℂ` by the germs at `z₀` of `z` and of the node functions of `e`
(`Mixed/RealModel.lean`), with the node values `ρR z₀ ov0 e` (the germ of the node function of
every node whose germ lies in the field).

* `val_R_eq`: two expressions `A`, `B` whose functions agree near `z₀` have the same value in
  `RF z₀ ov0 e`, when the nodes of `A` are nodes of `e` and the germs of the nodes of `B` lie in
  the field (`mem_DS_of_eq`: a node whose function is, near `z₀`, that of an expression over the
  nodes of `e`).
* `expInv_R`: **`ExpInv` holds** at every point good for `e` (no other condition).
* `realBranch_fv`: **`root(n, a) = σ r root(n, s)` as complex functions near a rational point
  `t`** where the checks `brChk t pl` pass: `BRPlan.realOK` (`a = rⁿ s` as rational functions of
  one subterm, `n` even), `σ r > 0` and `s > 0` at `t` (`rposChk`: the enclosures of
  `Uni.RM.gk`), the denominators of `a` and `s` nonzero at `t` (`nzChk`).
* `realBranch_R`: **`RealBranch` holds** in `RF t ov0 e` when `brOK t pl e` passes;
  `prodBranch_R`: **`ProdBranch` holds** when `pbOK t pl e` passes (`a, b > 0` at `t` besides).
* `hei_brRead`, `hei_prodRead`, `hei_expInv`: the three readings as readings of the functions
  (`hei_repl`): the input and the read expression have an elementary integral together at the
  point, each over the differential field of its own node functions.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound` (the composed theorems, which use the
transcendence clause of `Realizes` in the field of the functions, are in
`Mixed/HypRealModel228.lean`).
-/

open Filter Topology Set Polynomial Differential IntermediateField
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.style.longLine false

noncomputable section

namespace Uni.HR

open Uni.RM Uni.GE Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE Sup

variable {z₀ : ℂ}

/-! ### Values in the field of the functions -/

/-- An expression is good where its nodes are. -/
lemma good_of_nodes : ∀ a : UE, (∀ s ∈ a.nodes, Good z₀ ov0 s) → Good z₀ ov0 a
  | .x, _ => trivial
  | .cst _, _ => trivial
  | .add a b, h =>
    ⟨good_of_nodes a fun s hs ↦ h s (List.mem_append_left _ hs),
      good_of_nodes b fun s hs ↦ h s (List.mem_append_right _ hs)⟩
  | .mul a b, h =>
    ⟨good_of_nodes a fun s hs ↦ h s (List.mem_append_left _ hs),
      good_of_nodes b fun s hs ↦ h s (List.mem_append_right _ hs)⟩
  | .neg a, h => good_of_nodes a h
  | .inv a, h => good_of_nodes a h
  | .root _ _, h => h _ (List.mem_append_right _ (List.mem_singleton_self _))
  | .exp _, h => h _ (List.mem_append_right _ (List.mem_singleton_self _))
  | .log _, h => h _ (List.mem_append_right _ (List.mem_singleton_self _))
  | .atan _, h => h _ (List.mem_append_right _ (List.mem_singleton_self _))

lemma ρR_coe' {e s : UE} (h : ρM z₀ ov0 s ∈ DS (T z₀ ov0 e)) :
    (ρR z₀ ov0 e s : Mer z₀) = ρM z₀ ov0 s := by
  simp [ρR, h]

lemma val_R_coe' (e a : UE) (ha : ∀ s ∈ a.nodes, ρM z₀ ov0 s ∈ DS (T z₀ ov0 e)) :
    ((UE.val (xR z₀ ov0 e) (ρR z₀ ov0 e) a : Uni.RM.RF z₀ ov0 e) : Mer z₀) =
      UE.val (xM z₀) (ρM z₀ ov0) a := by
  have := val_map (DS (T z₀ ov0 e)).val.toRingHom (xR z₀ ov0 e) (ρR z₀ ov0 e) (ρM z₀ ov0) a
    (fun s hs ↦ (ρR_coe' (ha s hs)).symm)
  exact this.symm

lemma node_mem {e s : UE} (hs : s ∈ e.nodes) : ρM z₀ ov0 s ∈ DS (T z₀ ov0 e) :=
  subset_DS _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hs))

/-- **A node whose function is, near `z₀`, the function of an expression over the nodes of `e`**
has its germ in the field of the functions of `e`. -/
lemma mem_DS_of_eq {e s C : UE} (hg : Good z₀ ov0 e) (hs : Good z₀ ov0 s)
    (hC : ∀ u ∈ C.nodes, u ∈ e.nodes) (h : fv ov0 s =ᶠ[𝓝 z₀] fv ov0 C) :
    ρM z₀ ov0 s ∈ DS (T z₀ ov0 e) := by
  have hgC : Good z₀ ov0 C := good_of_nodes C fun u hu ↦ good_of_node e hg u (hC u hu)
  have h1 : ρM z₀ ov0 s = UE.val (xM z₀) (ρM z₀ ov0) C := by
    rw [ρM_eq (mer s hs), val_M C hgC, mk_eq_mk]
    exact h.filter_mono nhdsWithin_le_nhds
  rw [h1, ← val_R_coe e C hC]
  exact (UE.val (xR z₀ ov0 e) (ρR z₀ ov0 e) C).2

/-- **Two expressions with the same function near `z₀` have the same value in the field of the
functions of `e`**: the nodes of `A` nodes of `e`, the germs of the nodes of `B` in the field. -/
theorem val_R_eq {e A B : UE} (hg : Good z₀ ov0 e) (hA : ∀ s ∈ A.nodes, s ∈ e.nodes)
    (hgB : Good z₀ ov0 B) (hB : ∀ s ∈ B.nodes, ρM z₀ ov0 s ∈ DS (T z₀ ov0 e))
    (h : fv ov0 A =ᶠ[𝓝 z₀] fv ov0 B) :
    UE.val (xR z₀ ov0 e) (ρR z₀ ov0 e) A = UE.val (xR z₀ ov0 e) (ρR z₀ ov0 e) B := by
  have hgA : Good z₀ ov0 A := good_of_nodes A fun u hu ↦ good_of_node e hg u (hA u hu)
  apply Subtype.ext
  rw [val_R_coe e A hA, val_R_coe' e B hB, val_M A hgA, val_M B hgB, mk_eq_mk]
  exact h.filter_mono nhdsWithin_le_nhds

/-! ### `exp(−b) = 1/exp(b)` -/

/-- **`ExpInv` holds in the field of the functions** of `e`, at every point good for `e`. -/
theorem expInv_R {e b : UE} (hg : Good z₀ ov0 e) (hn : UE.exp (.neg b) ∈ e.nodes) :
    ExpInv (xR z₀ ov0 e) (ρR z₀ ov0 e) b := by
  have hsub : ∀ s ∈ (UE.exp (.neg b)).nodes, s ∈ e.nodes := nodes_nodes e _ hn
  have hgn : Good z₀ ov0 (.exp (.neg b)) := good_of_node e hg _ hn
  have hgb : Good z₀ ov0 (.exp b) := by
    obtain ⟨h1, -, h3⟩ := hgn
    refine ⟨h1, ?_, fun _ ↦ ?_⟩
    · intro c hc
      cases hc
    have h4 := (h3 rfl).neg
    have e1 : -fv ov0 (.neg b) = fv ov0 b := by funext z; simp [fv]
    rwa [e1] at h4
  unfold ExpInv
  refine val_R_eq hg (A := .exp (.neg b)) hsub (B := .inv (.exp b)) hgb (fun s hs ↦ ?_)
    (Eventually.of_forall fun z ↦ ?_)
  · have hs' : s ∈ b.nodes ∨ s = .exp b := by simpa [UE.nodes] using hs
    rcases hs' with hs' | rfl
    · exact node_mem (hsub s (by simp [UE.nodes, hs']))
    · refine mem_DS_of_eq hg hgb (C := .inv (.exp (.neg b)))
        (fun u hu ↦ hsub u (by simpa [UE.nodes] using hu)) (Eventually.of_forall fun z ↦ ?_)
      show Complex.exp (fv ov0 b z) = (Complex.exp (-(fv ov0 b z)))⁻¹
      rw [Complex.exp_neg, inv_inv]
  · show Complex.exp (-(fv ov0 b z)) = (Complex.exp (fv ov0 b z))⁻¹
    exact Complex.exp_neg _

/-! ### `root(n, rⁿ s) = σ r root(n, s)` near a point where `σ r > 0`, `s > 0` -/

/-- The values of the nodes at a complex point. -/
def ρz (z : ℂ) : UE → ℂ := fun s ↦ fv ov0 s z

lemma fv_val (z : ℂ) : ∀ u : UE, UE.val z (ρz z) u = fv ov0 u z
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by rw [UE.val, fv_val z a, fv_val z b]; rfl
  | .mul a b => by rw [UE.val, fv_val z a, fv_val z b]; rfl
  | .neg a => by rw [UE.val, fv_val z a]; rfl
  | .inv a => by rw [UE.val, fv_val z a]; rfl
  | .root _ _ => rfl
  | .exp _ => rfl
  | .log _ => rfl
  | .atan _ => rfl

/-- The check that the function of `a` is continuous at the rational point `t` with a nonzero
real value: the enclosure of `Uni.RM.gk` does not contain `0`. -/
def nzChk (t : ℚ) (a : UE) : Bool :=
  match gk [] t a with
  | some (some (lo, hi)) => decide (0 < lo) || decide (hi < 0)
  | _ => false

theorem nzChk_spec {t : ℚ} {a : UE} (h : nzChk t a = true) :
    ∀ᶠ z in 𝓝 (t : ℂ), fv ov0 a z ≠ 0 := by
  unfold nzChk at h
  split at h
  · next lo hi hgk =>
    obtain ⟨-, han, v, hv, hlov, hvhi⟩ :=
      gk_good (ov := ov0) (ovs := []) (t := t) (fun _ _ h ↦ by cases h) a _ hgk
    have hv0 : v ≠ 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · have h' : (0 : ℝ) < lo := by exact_mod_cast h
        exact (lt_of_lt_of_le h' hlov).ne'
      · have h' : (hi : ℝ) < 0 := by exact_mod_cast h
        exact (lt_of_le_of_lt hvhi h').ne
    exact han.continuousAt.eventually_ne (by rw [hv]; exact_mod_cast hv0)
  · cases h

/-- `σ r`, as an expression. -/
def sr (pl : BRPlan) : UE := .mul (.cst pl.sg) pl.rT

lemma fv_sr (pl : BRPlan) (z : ℂ) : fv ov0 (sr pl) z = (pl.sg : ℂ) * fv ov0 pl.rT z := rfl

/-- **The checks of a branch plan at the rational point `t`**: `BRPlan.realOK`, `σ r > 0` and
`s > 0` at `t`, the denominators of `a` and of `s` (as rational functions of the subterm) nonzero
at `t`. -/
def brChk (t : ℚ) (pl : BRPlan) : Bool :=
  pl.realOK && rposChk t (sr pl) && rposChk t pl.s &&
    match ratIn pl.t pl.a, ratIn pl.t pl.s with
    | some (_, qa), some (_, qs) => nzChk t (hornerB pl.t qa) && nzChk t (hornerB pl.t qs)
    | _, _ => false

lemma rpos_ne {a : UE} (h : RPos z₀ a) : ∀ᶠ z in 𝓝 z₀, fv ov0 a z ≠ 0 := by
  obtain ⟨hc, r, hr0, hrv⟩ := h
  exact hc.eventually_ne (by rw [hrv]; exact_mod_cast hr0.ne')

set_option maxHeartbeats 800000 in
-- the rational identity at each point, then the root of a product
/-- **`root(n, a) = σ r root(n, s)` as complex functions near `t`** (principal branches), when
the checks `brChk` pass at `t`. -/
theorem realBranch_fv {t : ℚ} {pl : BRPlan} (h : brChk t pl = true) :
    fv ov0 (.root pl.n pl.a) =ᶠ[𝓝 (t : ℂ)] fv ov0 pl.term := by
  unfold brChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hok, hr⟩, hs⟩, hq⟩ := h
  obtain ⟨pa, qa, ps, qs, hn2, hev, -, hra, hrs, hid, -⟩ := BRPlan.realOK_spec hok
  rw [hra, hrs] at hq
  simp only [Bool.and_eq_true] at hq
  have hR := rposChk_spec hr
  have hS := rposChk_spec hs
  have hn0 : pl.n ≠ 0 := by omega
  have hsg : (pl.sg : ℂ) ^ pl.n = 1 := by
    unfold BRPlan.sg
    split_ifs
    · simp
    · push_cast; exact (Nat.even_iff.mpr hev).neg_one_pow
  have hpos : ∀ ak ∈ [(sr pl, (pl.n : ℤ)), (pl.s, (1 : ℤ))], RPos (t : ℂ) ak.1 := by
    intro ak hak
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hak
    rcases hak with rfl | rfl
    · exact hR
    · exact hS
  have hp : ∀ᶠ z in 𝓝 (t : ℂ),
      fv ov0 pl.a z = lprod [(sr pl, (pl.n : ℤ)), (pl.s, (1 : ℤ))] z := by
    filter_upwards [nzChk_spec hq.1, nzChk_spec hq.2, rpos_ne hR] with z h1 h2 h3
    have hpow : ∀ u k, expPow pl.t u = some k →
        UE.val z (ρz z) u = UE.val z (ρz z) pl.t ^ k := by
      intro u k hk
      obtain ⟨b, b', ht, rfl, hv⟩ := expPow_spec z (ρz z) hk
      rw [ht, fv_val, fv_val]
      rw [fv_val, fv_val] at hv
      show Complex.exp (fv ov0 b' z) = Complex.exp (fv ov0 b z) ^ k
      rw [hv, Complex.exp_nat_mul]
    have hqa : P (UE.val z (ρz z) pl.t) qa ≠ 0 := by
      rw [← hornerB_val, fv_val]; exact h1
    have hqs : P (UE.val z (ρz z) pl.t) qs ≠ 0 := by
      rw [← hornerB_val, fv_val]; exact h2
    have hA := ratIn_val z (ρz z) pl.t hpow pl.a pa qa hra hqa
    have hS' := ratIn_val z (ρz z) pl.t hpow pl.s ps qs hrs hqs
    have hrT := BRPlan.val_rT z (ρz z) pl
    have hrT0 : UE.val z (ρz z) pl.rT ≠ 0 := by
      intro h0
      apply h3
      rw [fv_sr, ← fv_val z pl.rT, h0, mul_zero]
    have hrd : P (UE.val z (ρz z) pl.t) pl.rd ≠ 0 := by
      intro h0
      apply hrT0
      rw [hrT, h0, div_zero]
    have hidv : P (UE.val z (ρz z) pl.t) pa * P (UE.val z (ρz z) pl.t) qs *
          P (UE.val z (ρz z) pl.t) pl.rd ^ pl.n =
        P (UE.val z (ρz z) pl.t) qa * P (UE.val z (ρz z) pl.t) ps *
          P (UE.val z (ρz z) pl.t) pl.rn ^ pl.n := by
      have := congrArg (P (UE.val z (ρz z) pl.t)) hid
      rwa [P_trimQ, P_trimQ, P_mul, P_mul, P_mul, P_mul, P_brPow, P_brPow] at this
    have hArv : UE.val z (ρz z) pl.a = UE.val z (ρz z) pl.rT ^ pl.n * UE.val z (ρz z) pl.s := by
      rw [hA, hS', hrT, div_pow, div_mul_div_comm,
        div_eq_div_iff hqa (mul_ne_zero (pow_ne_zero _ hrd) hqs)]
      linear_combination hidv
    rw [fv_val, fv_val, fv_val] at hArv
    rw [hArv]
    simp only [lprod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      zpow_natCast, zpow_one]
    rw [fv_sr, mul_pow, hsg, one_mul]
  filter_upwards [rootProd_fv pl.n _ hpos hp] with z hz
  rw [hz]
  simp only [lprodC, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    zpow_natCast, zpow_one]
  rw [Complex.cpow_nat_inv_pow _ hn0, fv_sr]
  show _ = (pl.sg : ℂ) * (fv ov0 pl.rT z * fv ov0 pl.sT z)
  rw [mul_assoc]
  congr 2
  unfold BRPlan.sT
  split_ifs with h1
  · rw [h1]
    show ((1 : ℚ) : ℂ) ^ ((pl.n : ℂ)⁻¹) = ((1 : ℚ) : ℂ)
    simp
  · rfl

/-- The nodes of `r` are nodes of `e`; the nodes of the term are nodes of `e`, except
`root(n, s)` itself (`s ≠ 1`). -/
def brNodes (pl : BRPlan) (e : UE) : Bool :=
  pl.rT.nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
    pl.term.nodes.all (fun s ↦ decide (s ∈ e.nodes) ||
      (decide (s = .root pl.n pl.s) && decide (pl.s ≠ .cst 1)))

/-- **An expression over the nodes of `e` whose function is `σ r root(n, s)` near `t`** has the
value of the term in the field of the functions of `e` (the germ of `root(n, s)` is that of the
expression divided by `σ r`, in the field). -/
theorem branch_R {t : ℚ} {pl : BRPlan} {e A : UE} (hg : Good (t : ℂ) ov0 e)
    (hA : ∀ s ∈ A.nodes, s ∈ e.nodes) (hAf : fv ov0 A =ᶠ[𝓝 (t : ℂ)] fv ov0 pl.term)
    (hR : RPos (t : ℂ) (sr pl)) (hN : brNodes pl e = true)
    (hgT : goodChk [] t pl.term = true) :
    UE.val (xR (t : ℂ) ov0 e) (ρR (t : ℂ) ov0 e) A =
      UE.val (xR (t : ℂ) ov0 e) (ρR (t : ℂ) ov0 e) pl.term := by
  have hgT' : Good (t : ℂ) ov0 pl.term := goodChk_spec (fun _ _ h ↦ by cases h) hgT
  have hN' : (∀ s ∈ pl.rT.nodes, s ∈ e.nodes) ∧ ∀ s ∈ pl.term.nodes,
      s ∈ e.nodes ∨ (s = .root pl.n pl.s ∧ pl.s ≠ .cst 1) := by
    simpa [brNodes, List.all_eq_true] using hN
  obtain ⟨hN1, hN2⟩ := hN'
  refine val_R_eq hg hA hgT' (fun s hs ↦ ?_) hAf
  rcases hN2 s hs with h1 | ⟨rfl, hs1⟩
  · exact node_mem h1
  · refine mem_DS_of_eq hg (good_of_node _ hgT' _ hs) (C := .mul A (.inv (sr pl))) ?_ ?_
    · intro u hu
      have hu' : u ∈ A.nodes ∨ u ∈ pl.rT.nodes := by simpa [UE.nodes, sr] using hu
      rcases hu' with hu' | hu'
      · exact hA u hu'
      · exact hN1 u hu'
    · filter_upwards [hAf, rpos_ne hR] with z hz h3
      show fv ov0 (.root pl.n pl.s) z = fv ov0 A z * (fv ov0 (sr pl) z)⁻¹
      have h4 : fv ov0 pl.term z = fv ov0 (sr pl) z * fv ov0 (.root pl.n pl.s) z := by
        show (pl.sg : ℂ) * (fv ov0 pl.rT z * fv ov0 pl.sT z) =
          (pl.sg : ℂ) * fv ov0 pl.rT z * fv ov0 (.root pl.n pl.s) z
        simp only [BRPlan.sT, hs1, ↓reduceIte]
        ring
      rw [hz, h4]
      field_simp

/-- **The checks for `RealBranch` in the field of the functions of `e` at `t`.** -/
def brOK (t : ℚ) (pl : BRPlan) (e : UE) : Bool :=
  decide (UE.root pl.n pl.a ∈ e.nodes) && brChk t pl && brNodes pl e && goodChk [] t pl.term

lemma brChk_rpos {t : ℚ} {pl : BRPlan} (h : brChk t pl = true) : RPos (t : ℂ) (sr pl) := by
  unfold brChk at h
  simp only [Bool.and_eq_true] at h
  exact rposChk_spec h.1.1.2

/-- **`RealBranch` holds in the field of the functions** of `e` at a rational point `t` good for
`e` where the checks `brOK` pass: the hypothesis of `brRun_spec`, `brRunD_spec` and of the
deciders built on them is a theorem about the functions. -/
theorem realBranch_R {t : ℚ} {pl : BRPlan} {e : UE} (hg : Good (t : ℂ) ov0 e)
    (h : brOK t pl e = true) : RealBranch (xR (t : ℂ) ov0 e) (ρR (t : ℂ) ov0 e) pl := by
  simp only [brOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn, hc⟩, hN⟩, hgT⟩ := h
  exact branch_R hg (A := .root pl.n pl.a) (nodes_nodes e _ hn) (realBranch_fv hc)
    (brChk_rpos hc) hN hgT

/-! ### `root(2, a) root(2, b) = σ r root(2, c)` -/

/-- **The checks of a product plan at the rational point `t`**: `a, b > 0` at `t`, the checks of
the branch plan of `root(2, a b)`. -/
def pbChk (t : ℚ) (pl : PBPlan) : Bool :=
  decide (pl.br.n = 2) && decide (pl.br.a = .mul pl.a pl.b) &&
    rposChk t pl.a && rposChk t pl.b && brChk t pl.br

/-- **`root(2, a) root(2, b) = σ r root(2, c)` as complex functions near `t`**, when the checks
`pbChk` pass at `t`. -/
theorem prodBranch_fv {t : ℚ} {pl : PBPlan} (h : pbChk t pl = true) :
    fv ov0 pl.P =ᶠ[𝓝 (t : ℂ)] fv ov0 pl.T := by
  simp only [pbChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hn2, hab⟩, hpa⟩, hpb⟩, hc⟩ := h
  have hpos : ∀ ak ∈ [(pl.a, (1 : ℤ)), (pl.b, (1 : ℤ))], RPos (t : ℂ) ak.1 := by
    intro ak hak
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hak
    rcases hak with rfl | rfl
    · exact rposChk_spec hpa
    · exact rposChk_spec hpb
  have h1 := rootProd_fv (p := .mul pl.a pl.b) 2 [(pl.a, 1), (pl.b, 1)] hpos
    (Eventually.of_forall fun z ↦ by
      show fv ov0 pl.a z * fv ov0 pl.b z = _
      simp [lprod])
  have h2 := realBranch_fv hc
  rw [hn2, hab] at h2
  filter_upwards [h1, h2] with z hz1 hz2
  show fv ov0 (.mul (.root 2 pl.a) (.root 2 pl.b)) z = fv ov0 pl.br.term z
  rw [← hz2, hz1]
  show fv ov0 pl.a z ^ (((2 : ℕ) : ℂ)⁻¹) * fv ov0 pl.b z ^ (((2 : ℕ) : ℂ)⁻¹) = _
  simp [lprodC]

/-- **The checks for `ProdBranch` in the field of the functions of `e` at `t`**: the two roots
are nodes, `pbChk`, the nodes of the term. -/
def pbOK (t : ℚ) (pl : PBPlan) (e : UE) : Bool :=
  decide (UE.root 2 pl.a ∈ e.nodes) && decide (UE.root 2 pl.b ∈ e.nodes) && pbChk t pl &&
    brNodes pl.br e && goodChk [] t pl.br.term

/-- **`ProdBranch` holds in the field of the functions** of `e` at a rational point `t` good for
`e` where the checks `pbOK` pass. -/
theorem prodBranch_R {t : ℚ} {pl : PBPlan} {e : UE} (hg : Good (t : ℂ) ov0 e)
    (h : pbOK t pl e = true) : ProdBranch (xR (t : ℂ) ov0 e) (ρR (t : ℂ) ov0 e) pl := by
  simp only [pbOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hna, hnb⟩, hc⟩, hN⟩, hgT⟩ := h
  have hA : ∀ s ∈ (UE.mul (.root 2 pl.a) (.root 2 pl.b)).nodes, s ∈ e.nodes := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact nodes_nodes e _ hna s hs
    · exact nodes_nodes e _ hnb s hs
  have hc' : brChk t pl.br = true := by
    simp only [pbChk, Bool.and_eq_true] at hc
    exact hc.2
  unfold ProdBranch PBPlan.T
  exact branch_R hg (A := .mul (.root 2 pl.a) (.root 2 pl.b)) hA (prodBranch_fv hc)
    (brChk_rpos hc') hN hgT

/-! ### The readings: the input and the read expression decided together -/

/-- **A subterm replaced by an expression with the same value at `z`** (`UE.repl`). -/
theorem fv_repl (o n : UE) (z : ℂ) (h : fv ov0 o z = fv ov0 n z) :
    ∀ e : UE, fv ov0 (repl o n e) z = fv ov0 e z
  | .x => by
    unfold repl; split_ifs with he
    · rw [← h, ← he]
    · rfl
  | .cst q => by
    unfold repl; split_ifs with he
    · rw [← h, ← he]
    · rfl
  | .add a b => by
    unfold repl; split_ifs with he
    · rw [← h, ← he]
    · change fv ov0 (repl o n a) z + fv ov0 (repl o n b) z = fv ov0 a z + fv ov0 b z
      rw [fv_repl o n z h a, fv_repl o n z h b]
  | .mul a b => by
    unfold repl; split_ifs with he
    · rw [← h, ← he]
    · change fv ov0 (repl o n a) z * fv ov0 (repl o n b) z = fv ov0 a z * fv ov0 b z
      rw [fv_repl o n z h a, fv_repl o n z h b]
  | .neg a => by
    unfold repl; split_ifs with he
    · rw [← h, ← he]
    · change -fv ov0 (repl o n a) z = -fv ov0 a z
      rw [fv_repl o n z h a]
  | .inv a => by
    unfold repl; split_ifs with he
    · rw [← h, ← he]
    · change (fv ov0 (repl o n a) z)⁻¹ = (fv ov0 a z)⁻¹
      rw [fv_repl o n z h a]
  | .root k a => by
    unfold repl; split_ifs with he
    · rw [← h, ← he]
    · change fv ov0 (repl o n a) z ^ ((k : ℂ)⁻¹) = fv ov0 a z ^ ((k : ℂ)⁻¹)
      rw [fv_repl o n z h a]
  | .exp a => by
    unfold repl; split_ifs with he
    · rw [← h, ← he]
    · change Complex.exp (fv ov0 (repl o n a) z) = Complex.exp (fv ov0 a z)
      rw [fv_repl o n z h a]
  | .log a => by
    unfold repl; split_ifs with he
    · rw [← h, ← he]
    · change Complex.log (fv ov0 (repl o n a) z) = Complex.log (fv ov0 a z)
      rw [fv_repl o n z h a]
  | .atan a => by
    unfold repl; split_ifs with he
    · rw [← h, ← he]
    · change Complex.arctan (fv ov0 (repl o n a) z) = Complex.arctan (fv ov0 a z)
      rw [fv_repl o n z h a]

/-- **A subterm replaced by an expression with the same function near `z₀`** (`UE.repl`): the
input and the reading have an elementary integral together, each over the differential field of
its own node functions. -/
theorem hei_repl {o n e : UE} (hg : Good z₀ ov0 e) (hg' : Good z₀ ov0 (repl o n e))
    (h : fv ov0 o =ᶠ[𝓝 z₀] fv ov0 n) :
    HasElementaryIntegral (gR z₀ ov0 e) ↔ HasElementaryIntegral (gR z₀ ov0 (repl o n e)) := by
  refine hei_germ_eq' hg hg' ?_
  filter_upwards [h] with z hz
  exact (fv_repl o n z hz e).symm

/-- **`exp(−b)` read as `1/exp(b)`, the same decision** (the reading of `expInvRun`), at every
point good for the input and for the reading. -/
theorem hei_expInv {b e : UE} (hg : Good z₀ ov0 e)
    (hg' : Good z₀ ov0 (repl (.exp (.neg b)) (.inv (.exp b)) e)) :
    HasElementaryIntegral (gR z₀ ov0 e) ↔
      HasElementaryIntegral (gR z₀ ov0 (repl (.exp (.neg b)) (.inv (.exp b)) e)) :=
  hei_repl hg hg' (Eventually.of_forall fun z ↦ by
    show Complex.exp (-(fv ov0 b z)) = (Complex.exp (fv ov0 b z))⁻¹
    exact Complex.exp_neg _)

/-- **`root(n, rⁿ s)` read as `σ r root(n, s)`, the same decision** (the reading of `brRun`), at
a rational point where `brChk` passes, good for the input and for the reading. -/
theorem hei_brRead {t : ℚ} {pl : BRPlan} {e : UE} (h : brChk t pl = true)
    (hg : Good (t : ℂ) ov0 e) (hg' : Good (t : ℂ) ov0 (repl (.root pl.n pl.a) pl.term e)) :
    HasElementaryIntegral (gR (t : ℂ) ov0 e) ↔
      HasElementaryIntegral (gR (t : ℂ) ov0 (repl (.root pl.n pl.a) pl.term e)) :=
  hei_repl hg hg' (realBranch_fv h)

/-- **`root(2, a) root(2, b)` read as `σ r root(2, c)`, the same decision** (the reading
`PBPlan.base` of `pbRun`), at a rational point where `pbChk` passes, good for the input and for
the reading. -/
theorem hei_prodRead {t : ℚ} {pl : PBPlan} {e : UE} (h : pbChk t pl = true)
    (hg : Good (t : ℂ) ov0 e) (hg' : Good (t : ℂ) ov0 (pl.base e)) :
    HasElementaryIntegral (gR (t : ℂ) ov0 e) ↔ HasElementaryIntegral (gR (t : ℂ) ov0 (pl.base e)) :=
  hei_repl hg hg' (prodBranch_fv h)

end Uni.HR
