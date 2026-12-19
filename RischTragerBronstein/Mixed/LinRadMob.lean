import RischTragerBronstein.Mixed.MonoFresh
import RischTragerBronstein.Mixed.UnifiedProdD
import RischTragerBronstein.Mixed.SupInfFront
import RischTragerBronstein.Mixed.UnifiedCoverAuto
import RischTragerBronstein.Mixed.UnifiedBudget
import RischTragerBronstein.Mixed.UnifiedKumExact

/-!
# Two linear radicals and Möbius radical changes of variable

1. `mobInnerD`, `uDecideMobLin` (**`uDecideMobLin_ok`**): passes the Chebyshev, residue-free
   superelliptic (`supGChain`), Kummer exact-part (`uDecideKA`), Möbius, and budgeted certificate
   search (`uSearchAns`, plus `uDecide` on curves of degree at most `4`) deciders to
   `uDecideMobG`, trying radical nodes of smallest order first. On `(3x + 2)^{3/2}/(7x + 5)^{7/6}`
   (`r106`) and `1/((3x + 2)^{5/2}(7x + 5)^{7/6})` (`ra001`), substituting `w = √(3x + 2)` yields
   a degree-`2` Chebyshev binomial decided in milliseconds in all four modes.
2. `mfLinRun`, `mfLinDecide` (**`mfLinRun_spec`**, **`mfLinDecide_ok`**): extends `MonoFresh`
   with signed exponents `e_a ∈ ℤ` and coprime power extraction `C_a = N q_a + g e_a`
   (`u g = k N + 1`). For any two same-order linear radicals of order `2, 3, 4, 6`, the exponents
   either satisfy `m₁ = m₂` (reducing `(7x + 5)^{11/6}/(3x + 2)^{7/6}`, `ra002`, to
   `root(6, (7x + 5)(3x + 2))^5`, decided at once by `uDecideSG`) or `m₁ + m₂ = N` (reducing to
   the Möbius quotient `root(N, L₁/L₂)^g`, rationalized at once by `uDecideMobG`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Biquad Curves.MT.Front

/-- Whether `e` has ≤ 1 radical node, of order ≤ `ordCap` and polynomial degree ≤ `degCap`. -/
def smallRadOrdDeg (e : UE) (ordCap degCap : ℕ) : Bool :=
  match e.nodes.eraseDups with
  | [] => true
  | [.root n a] =>
    decide (n ≤ ordCap) &&
      match polyOf a with
      | some p => decide ((trim p).length ≤ degCap + 1)
      | none => false
  | _ => false

/-- Extract `(c, k)` when `trim p = c · X^k` with `c ≠ 0`. -/
def monoPoly? (p : CPoly ℚ) : Option (ℚ × ℕ) :=
  let pt := trim p
  let k := pt.length - 1
  let c := pt.getLastD 0
  if pt ≠ [] ∧ c ≠ 0 ∧ pt = List.replicate k 0 ++ [c] then some (c, k) else none

lemma P_replicate_append_singleton {E : Type*} [Field E] [CharZero E] (x : E) (c : ℚ) :
    ∀ k : ℕ, P x (List.replicate k 0 ++ [c]) = (c : E) * x ^ k
  | 0 => by simp [P, CPoly.toPoly]
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, cheb_P_cons_C,
      P_replicate_append_singleton x c k, Rat.cast_zero, zero_add, pow_succ]
    ring

lemma monoPoly?_val {E : Type*} [Field E] [CharZero E] (x : E) (p : CPoly ℚ) (c : ℚ) (k : ℕ)
    (h : monoPoly? p = some (c, k)) : P x p = (c : E) * x ^ k ∧ c ≠ 0 := by
  unfold monoPoly? at h
  dsimp only at h
  split_ifs at h with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, hc.2.1⟩
  have htr : P x p = P x (trim p) := by simp [P, CPoly.toPoly_trim]
  conv_lhs => rw [htr, hc.2.2]
  exact P_replicate_append_singleton x _ _

/-- Extract `(c, M, 0)` from a node-free expression `u` via `ratOf`. -/
def monoRat0 (u : UE) : Option (ℚ × ℤ × ℤ) :=
  if u.nodes.isEmpty then
    match ratOf u with
    | some (N, D) =>
      match monoPoly? N, monoPoly? D with
      | some (cn, kn), some (cd, kd) => some (cn / cd, (kn : ℤ) - (kd : ℤ), 0)
      | _, _ => none
    | none => none
  else none

lemma monoRat0_val {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (r : UE) (x : E) (ρ : UE → E) (hx : x′ = 1) (hx0 : x ≠ 0)
    (u : UE) (c : ℚ) (M R : ℤ) (h : monoRat0 u = some (c, M, R)) :
    UE.val x ρ u = (c : E) * x ^ M * UE.val x ρ r ^ R ∧ c ≠ 0 := by
  unfold monoRat0 at h
  split_ifs at h with hnd
  rcases hND : ratOf u with _ | ⟨N, D⟩
  · rw [hND] at h; cases h
  rw [hND] at h
  rcases hN : monoPoly? N with _ | ⟨cn, kn⟩ <;> rcases hD : monoPoly? D with _ | ⟨cd, kd⟩ <;>
    simp only [hN, hD] at h
  · cases h
  · cases h
  · cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hP : ∀ q : CPoly ℚ, CPoly.isZero q = false → P x q ≠ 0 :=
    fun q hq ↦ Curves.MT.Front.P_ne_zero hC x hx q hq
  have hv := ratOf_val x ρ hP u (N, D) hND
  obtain ⟨hvN, hcn0⟩ := monoPoly?_val x N cn kn hN
  obtain ⟨hvD, hcd0⟩ := monoPoly?_val x D cd kd hD
  refine ⟨?_, div_ne_zero hcn0 hcd0⟩
  have hcdE : (cd : E) ≠ 0 := by exact_mod_cast hcd0
  rw [hv, hvN, hvD, zpow_zero, mul_one, zpow_sub₀ hx0, zpow_natCast, zpow_natCast, Rat.cast_div]
  field_simp

/-- Extract `(c, M, R)` with `⟦u⟧ = c · x^M · ⟦r⟧^R` (`c ≠ 0`), reducing node-free subtrees via
`monoRat0` so expressions like `(3 + 0 · x²)⁻²` from `mobF` are recognized as constants. -/
def monoRat (r : UE) : UE → Option (ℚ × ℤ × ℤ)
  | .x => some (1, 1, 0)
  | .cst c => if c = 0 then none else some (c, 0, 0)
  | .add a b => monoRat0 (.add a b)
  | .mul a b =>
    (monoRat0 (.mul a b)).orElse fun _ ↦
      match monoRat r a, monoRat r b with
      | some (c₁, m₁, r₁), some (c₂, m₂, r₂) => some (c₁ * c₂, m₁ + m₂, r₁ + r₂)
      | _, _ => none
  | .neg a => (monoRat r a).map fun (c, m, k) ↦ (-c, m, k)
  | .inv a => (monoRat r a).map fun (c, m, k) ↦ (c⁻¹, -m, -k)
  | .root n a => if UE.root n a = r then some (1, 0, 1) else none
  | .exp _ | .log _ | .atan _ => none

lemma monoRat_val {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (r : UE) (x : E) (ρ : UE → E) (hx : x′ = 1) (hx0 : x ≠ 0)
    (hy0 : UE.val x ρ r ≠ 0) :
    ∀ (u : UE) (c : ℚ) (M R : ℤ), monoRat r u = some (c, M, R) →
      UE.val x ρ u = (c : E) * x ^ M * UE.val x ρ r ^ R ∧ c ≠ 0
  | .x, c, M, R, h => by
    simp only [monoRat, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp [UE.val], one_ne_zero⟩
  | .cst q, c, M, R, h => by
    unfold monoRat at h
    split_ifs at h with hq
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp [UE.val], hq⟩
  | .add a b, c, M, R, h => monoRat0_val hC r x ρ hx hx0 (.add a b) c M R h
  | .mul a b, c, M, R, h => by
    unfold monoRat at h
    rcases hor : monoRat0 (.mul a b) with _ | v0
    · simp only [hor, Option.orElse] at h
      rcases ha : monoRat r a with _ | ⟨c₁, m₁, r₁⟩ <;>
        rcases hb : monoRat r b with _ | ⟨c₂, m₂, r₂⟩ <;> simp only [ha, hb] at h
      · cases h
      · cases h
      · cases h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨va, hc₁⟩ := monoRat_val hC r x ρ hx hx0 hy0 a c₁ m₁ r₁ ha
      obtain ⟨vb, hc₂⟩ := monoRat_val hC r x ρ hx hx0 hy0 b c₂ m₂ r₂ hb
      refine ⟨?_, mul_ne_zero hc₁ hc₂⟩
      rw [UE.val, va, vb, zpow_add₀ hx0, zpow_add₀ hy0, Rat.cast_mul]
      ring
    · simp only [hor, Option.orElse] at h
      obtain rfl := Option.some.inj h
      exact monoRat0_val hC r x ρ hx hx0 (.mul a b) c M R hor
  | .neg a, c, M, R, h => by
    simp only [monoRat, Option.map_eq_some_iff] at h
    obtain ⟨⟨c₁, m₁, r₁⟩, ha, hEq⟩ := h
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    obtain ⟨va, hc₁⟩ := monoRat_val hC r x ρ hx hx0 hy0 a c₁ m₁ r₁ ha
    refine ⟨?_, neg_ne_zero.mpr hc₁⟩
    rw [UE.val, va, Rat.cast_neg]
    ring
  | .inv a, c, M, R, h => by
    simp only [monoRat, Option.map_eq_some_iff] at h
    obtain ⟨⟨c₁, m₁, r₁⟩, ha, hEq⟩ := h
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    obtain ⟨va, hc₁⟩ := monoRat_val hC r x ρ hx hx0 hy0 a c₁ m₁ r₁ ha
    refine ⟨?_, inv_ne_zero hc₁⟩
    rw [UE.val, va, mul_inv, mul_inv, zpow_neg, zpow_neg, Rat.cast_inv]
  | .root n a, c, M, R, h => by
    unfold monoRat at h
    split_ifs at h with hr
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp [hr], one_ne_zero⟩
  | .exp _, _, _, _, h => by cases h
  | .log _, _, _, _, h => by cases h
  | .atan _, _, _, _, h => by cases h

/-- `uDecideCG` recognizing node-free rational factors via `monoRat` (`ra001`). -/
def uDecideCGRat (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root q a₀] =>
    match binOf a₀, monoRat (.root q a₀) e with
    | some (a, b, n), some (c, M, R) =>
      if 0 < q ∧ M < 0 then
        (chebRed a b n q 64 c M R).bind fun (c', M', R') ↦
          let e' := chebMonoE (.root q a₀) c' M' R'
          if e'.nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
              e.nodes.all (fun s ↦ decide (s ∈ e'.nodes)) then uDecideSG e'
          else none
      else none
    | _, _ => none
  | _ => none

theorem uDecideCGRat_ok : UOK uDecideCGRat := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold uDecideCGRat at h
  split at h
  · next q a₀ hns =>
    rcases hb : binOf a₀ with _ | ⟨a, b, n⟩ <;>
      rcases hm : monoRat (.root q a₀) e with _ | ⟨c, M, R⟩ <;>
      simp only [hb, hm] at h
    · cases h
    · cases h
    · cases h
    split_ifs at h with hqM
    obtain ⟨⟨c', M', R'⟩, hred, h⟩ := Option.bind_eq_some_iff.mp h
    simp only at h
    split_ifs at h with hnd
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnd
    obtain ⟨hsub, hsup⟩ := hnd
    have hmem : UE.root q a₀ ∈ e.nodes := by
      have : UE.root q a₀ ∈ e.nodes.eraseDups := by rw [hns]; exact List.mem_singleton_self _
      exact List.mem_eraseDups.mp this
    have hx0 : x ≠ 0 := by
      rintro rfl; rw [Derivation.map_zero] at hx; exact zero_ne_one hx
    obtain ⟨hBv, hB0, _, _, _⟩ := binOf_val hC x hx ρ a₀ a b n hb
    have hyq : ρ (.root q a₀) ^ q = (a : E) + b * x ^ n := by
      rw [← hBv]; exact hR.1 q a₀ hmem
    have hy0 : ρ (.root q a₀) ≠ 0 := by
      intro h0; rw [h0, zero_pow hqM.1.ne'] at hyq; rw [← hBv] at hyq; exact hB0 hyq.symm
    have he : UE.val x ρ e = (c : E) * x ^ M * ρ (.root q a₀) ^ R :=
      (monoRat_val hC (.root q a₀) x ρ hx hx0 hy0 e c M R hm).1
    have hiff := chebRed_spec x (ρ (.root q a₀)) hx hx0 hy0 a b n q hqM.1 (by omega) hyq 64 c M R
      c' M' R' hred
    have hR' : Realizes x ρ (chebMonoE (.root q a₀) c' M' R') := realizes_mono hsub hR
    have hG' : Gen Kc x ρ (chebMonoE (.root q a₀) c' M' R') := fun z ↦
      gen_mono hG _ hsup (insert x (ρ '' {t | t ∈ (chebMonoE (.root q a₀) c' M' R').nodes}))
        (Set.mem_insert _ _) (fun s hs ↦ Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩) z
    rw [uDecideSG_spec _ ans h hC hconst x ρ hx hR' hG', he, hiff, chebMonoE_val]
    rfl
  · cases h

/-- Budget-safe Chebyshev inner decider: `uDecideMob` for ≤ 1 node, `uSearchAns` (no unbudgeted
`uDecide` fallback) for 2 nodes. -/
def chebFastD (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e₀ : UE) : Option Bool :=
  if e₀.nodes.eraseDups.length ≤ 1 then uDecideMob search cert e₀
  else uSearchAns (search e₀) e₀

lemma chebFastD_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (chebFastD search cert) := by
  intro e₀ ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold chebFastD at h
  split_ifs at h
  · exact uDecideMob_spec search cert e₀ ans h hC hc x ρ hx hR hG
  · exact uSearchAns_spec (search e₀) e₀ ans h hC hc x ρ hx hR hG

/-- Direct inner decider on an already-normalized expression after `w = root(a₀, k)`. -/
def mobInnerD0 (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  ((((((((uDecideSGR e).orElse fun _ ↦ uDecideCGRat e).orElse fun _ ↦
      uDecideCovF e).orElse fun _ ↦ chebG (chebFastD search cert) e).orElse fun _ ↦
      prodCheb search cert e).orElse fun _ ↦ uDecideKA e).orElse fun _ ↦
      if e.nodes.isEmpty || mobAlgEarly e || mobEarly e then uDecideMob search cert e
      else none).orElse fun _ ↦
      if smallRadOrdDeg e 6 6 then uSearchAns (search e) e else none).orElse fun _ ↦
    if smallRadOrdDeg e 2 4 then uDecide e else none

theorem mobInnerD0_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (mobInnerD0 search cert) := by
  have h1 : UOK uDecideSGR := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideSGR_spec e ans h hC hc x ρ hx hR hG
  have h2a : UOK uDecideCGRat := uDecideCGRat_ok
  have h2b : UOK uDecideCovF := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideCovF_spec e ans h hC hc x ρ hx hR hG
  have h2c : UOK (chebG (chebFastD search cert)) :=
    fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      chebG_spec _ (chebFastD_ok search cert) e ans h hC hc x ρ hx hR hG
  have h3 : UOK (prodCheb search cert) := prodCheb_ok search cert
  have h4 : UOK uDecideKA := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKA_spec e ans h hC hc x ρ hx hR hG
  have h5 : UOK (fun e ↦ if e.nodes.isEmpty || mobAlgEarly e || mobEarly e then
      uDecideMob search cert e else none) := by
    intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
    dsimp only at h
    split_ifs at h
    exact uDecideMob_spec search cert e ans h hC hc x ρ hx hR hG
  have h6 : UOK (fun e ↦ if smallRadOrdDeg e 6 6 then uSearchAns (search e) e else none) := by
    intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
    dsimp only at h
    split_ifs at h
    exact uSearchAns_spec (search e) e ans h hC hc x ρ hx hR hG
  have h7 : UOK (fun e ↦ if smallRadOrdDeg e 2 4 then uDecide e else none) := by
    intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
    dsimp only at h
    split_ifs at h
    exact uDecide_spec e ans h hC hc x ρ hx hR hG
  exact (((((((h1.orElse h2a).orElse h2b).orElse h2c).orElse h3).orElse h4).orElse h5).orElse
    h6).orElse h7

/-- Normalize a single rational radicand `a` to a polynomial `ofPolyU r₀` free of `n`-th powers via
`uDecideRNG` (even when `ND.2` is constant, since `mobX` introduces `.inv (α − γ wᵏ)` so `polyOf`
would otherwise be `none`). -/
def radPolyNorm (D : UE → Option Bool) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] =>
    match ratOf a with
    | some ND =>
      let F := trim (CPoly.mul ND.1 (cpowN ND.2 (n - 1)))
      let sr := KS.rootSplit n F
      if (polyOf a).isNone || (trim sr.2).length > 1 || (trim sr.2).headD 1 ≠ 1 then
        uDecideRNG D n (trim sr.1) (trim sr.2) (trim ND.2) a e
      else none
    | none => none
  | _ => none

theorem radPolyNorm_ok {D : UE → Option Bool} (hD : UOK D) : UOK (radPolyNorm D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold radPolyNorm at h
  split at h
  · next n a _ =>
    split at h
    · next ND _ =>
      dsimp only at h
      split_ifs at h
      exact uDecideRNG_spec D hD n _ _ _ a e ans h hC hc x ρ hx hR hG
    · cases h
  · cases h

/-- The inner decider run after a Möbius radical substitution `w = root(a₀, k)`: tries `mobInnerD0`
both after `radPolyNorm` and directly. -/
def mobInnerD (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (radPolyNorm (mobInnerD0 search cert) e).orElse fun _ ↦ mobInnerD0 search cert e

/-- **`mobInnerD` is correct**, for every search and certificate function. -/
theorem mobInnerD_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (mobInnerD search cert) :=
  (radPolyNorm_ok (mobInnerD0_ok search cert)).orElse (mobInnerD0_ok search cert)

/-- Candidate Möbius radical nodes `(k, a₀)` of `e`, sorted by increasing order `k`. -/
def mobLinCands (e : UE) : List (ℕ × UE) :=
  let rs := e.nodes.eraseDups.filterMap fun nd ↦
    match nd with
    | .root k a₀ =>
      match mobCoef a₀ with
      | some (α, β, γ, δ) => if α * δ - β * γ ≠ 0 then some (k, a₀) else none
      | none => none
    | _ => none
  rs.mergeSort fun a b ↦ decide (a.1 ≤ b.1)

/-- **Decision by substituting a Möbius radical `w = root((αx + β)/(γx + δ), k)`** and running
`mobInnerD`. -/
def uDecideMobLin (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (mobLinCands e).findSome? fun ka ↦ uDecideMobG (mobInnerD search cert) ka.1 ka.2 e

/-- **`uDecideMobLin` is correct**, for every search and certificate function. -/
theorem uDecideMobLin_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (uDecideMobLin search cert) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold uDecideMobLin at h
  obtain ⟨ka, -, hka⟩ := List.exists_of_findSome?_eq_some h
  exact uDecideMobG_spec _ (mobInnerD_ok search cert) ka.1 ka.2 e ans hka hC hc x ρ hx hR hG

/-! ### Signed and coprime-power `MonoFresh` reduction -/

namespace MFLin

open MF

/-- A plan `(g, u, k, [(q_a, e_a), …])` for `C_a = N q_a + g e_a` with `u g = k N + 1`. -/
structure Plan where
  g : ℕ
  u : ℕ
  k : ℕ
  qes : List (ℤ × ℤ)

/-- The rational correction `∏ a^{q_a}` of a plan. -/
def corrP (e : UE) (pl : Plan) : UE :=
  prodU (((gG e).zip pl.qes).map fun p ↦ zp p.1.1 p.2.1)

/-- The reduced radicand `∏ a^{e_a}` of a plan. -/
def radP (e : UE) (pl : Plan) : UE :=
  cl <| prodU (((gG e).zip pl.qes).map fun p ↦ zp p.1.1 p.2.2)

/-- The fresh radical `root(N, ∏ a^{e_a})`. -/
def freshP (e : UE) (pl : Plan) : UE :=
  .root (lcmL (fl e).2) (radP e pl)

/-- The rewritten expression `R · corr · fresh^g`. -/
def baseP (e : UE) (pl : Plan) : UE :=
  cl (.mul (.mul (fl e).1 (corrP e pl)) (pw (freshP e pl) pl.g))

/-- Decidable check of a plan `pl` on `e`. -/
def planOK (e : UE) (pl : Plan) : Bool :=
  let L := (fl e).2
  let N := lcmL L
  let G := gG e
  !L.isEmpty && decide (pl.qes.length = G.length) &&
    decide (0 < pl.g) && decide (pl.u * pl.g = pl.k * N + 1) &&
    ((G.zip pl.qes).all fun p ↦ decide ((N : ℤ) * p.2.1 + (pl.g : ℤ) * p.2.2 = p.1.2)) &&
    decide (freshP e pl ∉ e.nodes) && zOK (baseP e pl) (rts e)

/-- Find `(u, k)` with `u * g = k * N + 1`, if `gcd(g, N) = 1`. -/
def bezoutNat (g N : ℕ) : Option (ℕ × ℕ) :=
  if N ≤ 1 then
    if N = 1 ∧ 0 < g then some (1, g - 1) else none
  else
    ((List.range N).find? fun u ↦ decide (0 < u ∧ (u * g) % N = 1)).map
      fun u ↦ (u, (u * g - 1) / N)

/-- Untrusted plans: (1) Möbius quotient `L₁ / L₂` when `(C₁ + C₂) % N = 0`; (2) common gcd `g`
prime to `N` divided out of the positive remainders `C_a % N`. -/
def plans (e : UE) : List Plan :=
  let L := (fl e).2
  let N := lcmL L
  let G := gG e
  if L.isEmpty || N ≤ 1 then [] else
  let quotPlans : List Plan :=
    match G with
    | [(_, C₁), (_, C₂)] =>
      if (C₁ + C₂) % (N : ℤ) = 0 then
        let m₁ := (C₁ % (N : ℤ)).toNat
        match bezoutNat m₁ N with
        | some (u, k) =>
          let q₁ := (C₁ - (m₁ : ℤ)) / (N : ℤ)
          let q₂ := (C₂ + (m₁ : ℤ)) / (N : ℤ)
          [⟨m₁, u, k, [(q₁, 1), (q₂, -1)]⟩]
        | none => []
      else []
    | _ => []
  let ms := G.map fun q ↦ (q.2 % (N : ℤ)).toNat
  let g := ms.foldl Nat.gcd 0
  let gcdPlans : List Plan :=
    match bezoutNat g N with
    | some (u, k) =>
      let qes := G.map fun q ↦
        let m := (q.2 % (N : ℤ)).toNat
        (q.2 / (N : ℤ), ((m / g : ℕ) : ℤ))
      [⟨g, u, k, qes⟩]
    | none => []
  quotPlans ++ gcdPlans

lemma zp_nodes_nil (a : UE) (ha : a.nodes = []) (z : ℤ) : (zp a z).nodes = [] := by
  unfold zp
  split_ifs
  · exact pw_nodes_nil a ha _
  · simp only [UE.nodes]; exact pw_nodes_nil a ha _

lemma corrP_nodes (e : UE) (pl : Plan) : (corrP e pl).nodes = [] := by
  unfold corrP
  apply prodU_nodes
  intro u hu
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
  exact zp_nodes_nil _ (gG_nodes e p.1 (List.of_mem_zip hp).1) _

lemma radP_nodes (e : UE) (pl : Plan) : (radP e pl).nodes = [] := by
  unfold radP
  rw [List.eq_nil_iff_forall_not_mem]
  intro s hs
  rw [nodes_cl] at hs
  rw [prodU_nodes] at hs
  · cases hs
  intro u hu
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
  exact zp_nodes_nil _ (gG_nodes e p.1 (List.of_mem_zip hp).1) _

lemma pf_zip_decomp {E : Type*} [Field E] (f : UE → E) (N g : ℕ) :
    ∀ (G : List (UE × ℤ)) (qes : List (ℤ × ℤ)),
      qes.length = G.length →
      (∀ q ∈ G, f q.1 ≠ 0) →
      (∀ p ∈ G.zip qes, (N : ℤ) * p.2.1 + (g : ℤ) * p.2.2 = p.1.2) →
      pf f G =
        ((G.zip qes).map fun p ↦ f p.1.1 ^ p.2.1).prod ^ N *
          ((G.zip qes).map fun p ↦ f p.1.1 ^ p.2.2).prod ^ g
  | [], [], _, _, _ => by simp [pf]
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | q :: G, qe :: qes, hlen, hnz, heq => by
    have ih := pf_zip_decomp f N g G qes (by simpa using hlen)
      (fun r hr ↦ hnz r (List.mem_cons_of_mem _ hr))
      (fun p hp ↦ heq p (List.mem_cons_of_mem _ hp))
    simp only [pf, List.zip_cons_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, mul_pow, mul_pow]
    have hq0 := hnz q List.mem_cons_self
    have hqe := heq (q, qe) List.mem_cons_self
    have hC : f q.1 ^ q.2 = (f q.1 ^ qe.1) ^ N * (f q.1 ^ qe.2) ^ g := by
      rw [← hqe, zpow_add₀ hq0, mul_comm (N : ℤ) qe.1, mul_comm (g : ℤ) qe.2,
        zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    rw [hC]
    ring

set_option maxHeartbeats 1600000 in
-- updating the realization at the fresh root using Bezout extraction `u g = k N + 1`
/-- **`mfLinRun` with a checked plan `pl` is correct** for every `UOK` decider `D`. -/
theorem mfLinRun_plan_spec (D : UE → Option Bool) (hD : UOK D) (pl : Plan) (e : UE) (ans : Bool)
    (hok : planOK e pl = true) (h : D (baseP e pl) = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F'] [Differential K'] [Differential F']
    [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  classical
  simp only [planOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨_, hlen⟩, hgpos⟩, hbez⟩, heq⟩, hfresh⟩, hz⟩ := hok
  set L := (fl e).2 with hL
  set N := lcmL L with hN
  have hsel : ∀ t ∈ L, UE.root t.1.1 t.1.2 ∈ e.nodes ∧ sel t.1.1 t.1.2 = true := fl_mem e
  have hnz : ∀ t ∈ L, val x ρ t.1.2 ≠ 0 := by
    intro t ht
    have hs := (hsel t ht).2
    unfold sel at hs
    simp only [Bool.and_eq_true] at hs
    obtain ⟨-, hs⟩ := hs
    split at hs
    · next p hp =>
      rw [polyOf_val x ρ _ p hp]
      exact Curves.MT.Front.P_ne_zero hC x hx p (by simpa using hs)
    · cases hs
  have hpos : ∀ t ∈ L, 0 < t.1.1 := by
    intro t ht
    have hs := (hsel t ht).2
    unfold sel at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.1
  have hgnz : ∀ q ∈ gG e, val x ρ q.1 ≠ 0 := by
    intro q hq
    obtain ⟨t, ht, h'⟩ := gG_sel e q hq
    rw [← h']
    exact hnz t ht
  have hcnz : ∀ q ∈ contr N L, val x ρ q.1 ≠ 0 := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact hnz t ht
  have hcorr : val x ρ (corrP e pl) =
      (((gG e).zip pl.qes).map fun p ↦ val x ρ p.1.1 ^ p.2.1).prod := by
    unfold corrP
    rw [val_prodU, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp, val_zp]
  have hcorr0 : val x ρ (corrP e pl) ≠ 0 := by
    rw [hcorr]
    apply List.prod_ne_zero
    intro hz0
    obtain ⟨p, hp, hp0⟩ := List.mem_map.mp hz0
    exact (zpow_ne_zero _ (hgnz p.1 (List.of_mem_zip hp).1)) hp0
  have hrad : val x ρ (radP e pl) =
      (((gG e).zip pl.qes).map fun p ↦ val x ρ p.1.1 ^ p.2.2).prod := by
    unfold radP
    rw [val_cl, val_prodU, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp, val_zp]
  have hrad0 : val x ρ (radP e pl) ≠ 0 := by
    rw [hrad]
    apply List.prod_ne_zero
    intro hz0
    obtain ⟨p, hp, hp0⟩ := List.mem_map.mp hz0
    exact (zpow_ne_zero _ (hgnz p.1 (List.of_mem_zip hp).1)) hp0
  set v : F' := prodR ρ L * (val x ρ (corrP e pl))⁻¹ with hv
  set A : F' := val x ρ (radP e pl) with hA
  have hvN : v ^ N = A ^ pl.g := by
    rw [hv, mul_pow, inv_pow]
    have h1 : prodR ρ L ^ N = pf (val x ρ) (contr N L) :=
      prodR_pow x ρ N L fun t ht ↦ ⟨hpos t ht, lcmL_dvd L t ht, hR.1 _ _ (hsel t ht).1⟩
    rw [h1, ← pf_grp (val x ρ) _ hcnz, show MF.grp (contr N L) = gG e from rfl,
      pf_zip_decomp (val x ρ) N pl.g (gG e) pl.qes hlen hgnz heq, ← hcorr, ← hrad]
    rw [mul_comm (_ ^ N) (A ^ pl.g), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hcorr0), mul_one]
  set v₀ : F' := v ^ pl.u * (A ^ pl.k)⁻¹ with hv₀
  have hv₀N : v₀ ^ N = A := by
    rw [hv₀, mul_pow, inv_pow, ← pow_mul, mul_comm pl.u N, pow_mul, hvN, ← pow_mul,
      mul_comm pl.g pl.u, hbez, pow_succ, ← pow_mul]
    rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hrad0), one_mul]
  have hv₀g : v₀ ^ pl.g = v := by
    rw [hv₀, mul_pow, inv_pow, ← pow_mul, hbez, pow_succ, mul_comm pl.k N, pow_mul, hvN,
      ← pow_mul, ← pow_mul, mul_comm pl.k pl.g]
    rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hrad0), one_mul]
  set ρ₁ : UE → F' := Function.update ρ (freshP e pl) v₀ with hρ₁
  have hagree : ∀ n ∈ e.nodes, ρ n = ρ₁ n := by
    intro n hn
    rw [hρ₁, Function.update_of_ne]
    rintro rfl
    exact hfresh hn
  have hcorr₁ : val x ρ₁ (corrP e pl) = val x ρ (corrP e pl) :=
    val_congr x ρ₁ ρ (corrP e pl) (by rw [corrP_nodes]; intro s hs; cases hs)
  have hrad₁ : val x ρ₁ (radP e pl) = val x ρ (radP e pl) :=
    val_congr x ρ₁ ρ (radP e pl) (by rw [radP_nodes]; intro s hs; cases hs)
  have hfl₁ : val x ρ₁ (fl e).1 = val x ρ (fl e).1 :=
    (val_congr x ρ ρ₁ (fl e).1 fun s hs ↦ hagree s (fl_nodes e s hs)).symm
  have hbase : val x ρ₁ (baseP e pl) = val x ρ e := by
    unfold baseP
    rw [val_cl]
    have hf : val x ρ₁ (freshP e pl) = v₀ := by
      change ρ₁ (freshP e pl) = v₀
      rw [hρ₁, Function.update_self]
    simp only [UE.val, val_pw, hf, hv₀g, hcorr₁, hfl₁]
    rw [fl_val x ρ e, hv, ← hL]
    field_simp
  have hzs : ∀ s ∈ (zsum (rts e)).nodes, s ∈ e.nodes := by
    intro s hs
    have : ∀ (ns : List UE), (∀ n ∈ ns, n ∈ e.nodes ∧ n.nodes ⊆ e.nodes) →
        ∀ s ∈ (zsum ns).nodes, s ∈ e.nodes := by
      intro ns
      induction ns with
      | nil => intro _ s hs; simp [zsum, UE.nodes] at hs
      | cons n ns ih =>
        intro hn s hs
        simp only [zsum, UE.nodes, List.mem_append, List.not_mem_nil, false_or] at hs
        rcases hs with hs | hs
        · exact ih (fun m hm ↦ hn m (List.mem_cons_of_mem _ hm)) s hs
        · exact (hn n List.mem_cons_self).2 hs
    refine this (rts e) ?_ s hs
    intro n hn
    simp only [rts, List.mem_eraseDups, List.mem_map] at hn
    obtain ⟨t, ht, rfl⟩ := hn
    refine ⟨(hsel t ht).1, ?_⟩
    intro r hr
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | hr
    · rw [sel_nodes (hsel t ht).2] at hr; cases hr
    · rw [hr]; exact (hsel t ht).1
  have hpw_nodes : ∀ (k : ℕ) (s : UE), s ∈ (pw (freshP e pl) k).nodes → s = freshP e pl := by
    intro k
    induction k with
    | zero => intro s hs; simp [pw, UE.nodes] at hs
    | succ k ih =>
      intro s hs
      simp only [pw, freshP, UE.nodes, radP_nodes, List.nil_append, List.mem_append,
        List.mem_singleton] at hs
      rcases hs with hs | hs
      · exact ih s hs
      · exact hs
  have hnodesB : ∀ s ∈ (baseP e pl).nodes, s ∈ e.nodes ∨ s = freshP e pl := by
    intro s hs
    unfold baseP at hs
    rw [nodes_cl] at hs
    simp only [UE.nodes, List.mem_append, corrP_nodes, List.not_mem_nil, or_false] at hs
    rcases hs with hs | hs
    · exact Or.inl (fl_nodes e s hs)
    · exact Or.inr (hpw_nodes pl.g s hs)
  have hRB : Realizes x ρ₁ (.add (baseP e pl) (zsum (rts e))) := by
    have hR₁ : Realizes x ρ₁ e := realizes_congr hagree hR
    obtain ⟨h1, h2, h3, h4, h5⟩ := hR₁
    have hmem : ∀ s ∈ (UE.add (baseP e pl) (zsum (rts e))).nodes,
        s ∈ e.nodes ∨ s = freshP e pl := by
      intro s hs
      simp only [UE.nodes, List.mem_append] at hs
      rcases hs with hs | hs
      · exact hnodesB s hs
      · exact Or.inl (hzs s hs)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n a hn
      rcases hmem _ hn with hn | hn
      · exact h1 n a hn
      · simp only [freshP, UE.root.injEq] at hn
        obtain ⟨rfl, rfl⟩ := hn
        change ρ₁ (freshP e pl) ^ _ = _
        rw [hρ₁, Function.update_self, hrad₁]
        exact hv₀N
    · intro c hn
      rcases hmem _ hn with hn | hn
      · exact h2 c hn
      · cases hn
    · intro c hn
      rcases hmem _ hn with hn | hn
      · exact h3 c hn
      · cases hn
    · intro c hn
      rcases hmem _ hn with hn | hn
      · exact h4 c hn
      · cases hn
    · intro c hn
      rcases hmem _ hn with hn | hn
      · exact h5 c hn
      · cases hn
  have hGB : Gen K' x ρ₁ (.add (baseP e pl) (zsum (rts e))) := by
    apply gen_sub (gen_congr hagree hG)
    intro s hs
    simp only [UE.nodes, List.mem_append]
    rcases fl_cover e s hs with h | ⟨t, ht, h⟩
    · left
      unfold baseP
      rw [nodes_cl]
      simp only [UE.nodes, List.mem_append]
      exact Or.inl (Or.inl h)
    · right
      apply mem_zsum
      · simp only [rts, List.mem_eraseDups, List.mem_map]
        exact ⟨t, ht, h.symm⟩
      · exact ⟨_, _, h⟩
  have key := zsum_spec (baseP e pl) ans (hD _ ans h) (rts e) hz K' F' hC hconst x ρ₁ hx hRB hGB
  rw [hbase] at key
  exact key

/-- Run `D` on the first valid plan of `plans e` that `D` decides. -/
def mfLinRun (D : UE → Option Bool) (e : UE) : Option Bool :=
  (plans e).findSome? fun pl ↦ if planOK e pl then D (baseP e pl) else none

/-- **`mfLinRun` is correct** for every `UOK` decider `D`. -/
theorem mfLinRun_spec (D : UE → Option Bool) (hD : UOK D) : UOK (mfLinRun D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold mfLinRun at h
  obtain ⟨pl, -, hpl⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hpl with hok
  exact mfLinRun_plan_spec D hD pl e ans hok hpl hC hc x ρ hx hR hG

end MFLin

/-- Whether `e` is a purely algebraic expression whose radicals all have linear polynomial
radicands, with at least two distinct radical nodes. -/
def twoLinRads (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  decide (2 ≤ ns.length) &&
    ns.all fun nd ↦
      match nd with
      | .root _ a =>
        match polyOf a with
        | some p => decide ((trim p).length = 2)
        | none => false
      | _ => false

/-- Whether `e` is a purely algebraic expression with ≥ 2 distinct radical nodes, at least one of
which has a Möbius radicand. -/
def algTwoRadsMob (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  decide (2 ≤ ns.length) && !(mobLinCands e).isEmpty &&
    ns.all fun nd ↦
      match nd with
      | .root _ a => (ratOf a).isSome
      | _ => false

/-- `mfLinRun` gated to two linear radicals. -/
def mfLinTwo (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  if twoLinRads e then
    MFLin.mfLinRun (fun e' ↦
      (uDecideMobLin search cert e').orElse fun _ ↦ mobInnerD search cert e') e
  else none

theorem mfLinTwo_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (mfLinTwo search cert) := by
  have hcomb : UOK (fun e' ↦
      (uDecideMobLin search cert e').orElse fun _ ↦ mobInnerD search cert e') :=
    (uDecideMobLin_ok search cert).orElse (mobInnerD_ok search cert)
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold mfLinTwo at h
  split_ifs at h
  exact MFLin.mfLinRun_spec _ hcomb e ans h K' F' hC hc x ρ hx hR hG

/-- **Combined decider for two radicals, at least one Möbius/linear**: tries `uDecideMobLin`
directly (`r106`, `ra001`, `s0717`, `s0737`), then (when all radicals are linear) `mfLinTwo`
(`ra002`, same-order quotients and products). -/
def linRadMobDecide (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  if algTwoRadsMob e then
    (uDecideMobLin search cert e).orElse fun _ ↦ mfLinTwo search cert e
  else none

/-- **`linRadMobDecide` is correct**, for every search and certificate function. -/
theorem linRadMobDecide_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (linRadMobDecide search cert) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold linRadMobDecide at h
  split_ifs at h
  exact ((uDecideMobLin_ok search cert).orElse (mfLinTwo_ok search cert))
    e ans h K' F' hC hc x ρ hx hR hG

end Uni
