import RischTragerBronstein.Mixed.UnifiedConstOut
import RischTragerBronstein.Mixed.ConstMove
import RischTragerBronstein.Mixed.TowerField
import RischTragerBronstein.Mixed.ConstPieceE
import RischTragerBronstein.Mixed.ConstPointRoute
import RischTragerBronstein.Mixed.QuartPointRoute
import RischTragerBronstein.Mixed.ConstTraceRoute
import RischTragerBronstein.Mixed.QuartTraceRoute
import RischTragerBronstein.Mixed.MumSextic
import RischTragerBronstein.Mixed.ConstSextic

/-!
# The parts of the split by conjugation, normalized and decided by the constant-curve routes

`csDecide` (a115) writes `f₀ + √d f₁` and hands `f₀`, `f₁` (each `(n₀ + n₁ y)/d`, `y = √a`,
`Biquad.norm4`) to a decider. On a curve of genus `≥ 1` with irrational poles `uDecideX` ran for
more than 60 s on these parts (`√(x⁴ + 1)/(x² − √2)`, `1/((x − √3)√(x⁴ + x + 1))`), and its
denominator `d` contains `a` (the poles at the branch points are spurious). Here:

* `onNorm G D`: a part `(n₀ + n₁ y)/d` is `n₀/d + N/(Q y)` with `n₁ a Q = N d` checked over `ℚ`
  (`N`, `Q` the reduced fraction of `n₁ a/d`, proposed); `n₀/d` is rational, hence elementary
  (`runRat_spec`), so `∫` of the part is elementary iff `∫ N/(Q y)` is
  (**`onNorm_ok`**: `UOK D → UOK (onNorm G D)`, for any gate `G`);
* `cChain`: the inner deciders of a96–a116 for one square root of a polynomial over `ℚ` with
  poles (what `uDecideCM`, `uDecideCE`, `uDecideCP`, `uDecideCQP`, `uDecideCT`, `uDecideCQT`,
  `uDecideCMu6`, `uDecideC6X`, `uDecideCNQ` run on the reading `g(v)/v` of `g(exp x)`), on the
  algebraic expression itself (**`cChain_ok`**);
* `snGate a Q` (untrusted, completeness only): every simple pole of `N/(Q y)` outside the branch
  points is a small rational; `uDecideX` only then;
* **`acsDecideN_ok`**: `acsDecide` with the parts of the split decided by
  `onNorm snGate uDecideX`, else `onNorm cChain`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace Uni

open UE Curves.MT.Front Biquad CPoly

/-! ### The normalization -/

/-- The reduced fraction `N/Q` of `n a/d` (untrusted, checked by `snCheck`). -/
def snNQ (a n d : CPoly ℚ) : CPoly ℚ × CPoly ℚ :=
  let qr := CPoly.divMod d a
  let NQ : CPoly ℚ × CPoly ℚ := if CPoly.isZero qr.2 then (n, qr.1) else (CPoly.mul n a, d)
  let g := CPoly.trim (CPoly.egcd NQ.1 NQ.2).1
  if CPoly.isZero g then NQ
  else (CPoly.trim (CPoly.divMod NQ.1 g).1, CPoly.trim (CPoly.divMod NQ.2 g).1)

/-- `N/(Q y)`. -/
def snOdd (A : UE) (N Q : CPoly ℚ) : UE := .mul (ofPolyU N) (.inv (.mul (ofPolyU Q) (.root 2 A)))

/-- `n₀/d`. -/
def snRat (n0 d : CPoly ℚ) : UE := .mul (ofPolyU n0) (.inv (ofPolyU d))

/-- The shape `(n₀ + n₁ root 2 A)/d` of `csPart0`, `csPart1`. -/
def snShape (f : UE) : Option (CPoly ℚ × CPoly ℚ × UE × CPoly ℚ × CPoly ℚ) :=
  match f with
  | .mul (.add P0 (.mul P1 (.root 2 A))) (.inv Pd) =>
    match polyOf P0, polyOf P1, polyOf A, polyOf Pd with
    | some n0, some n1, some a, some d => some (n0, n1, A, a, d)
    | _, _, _, _ => none
  | _ => none

/-- The identity `n₁ a Q = N d` and the non-vanishing. -/
def snCheck (a n1 d N Q : CPoly ℚ) : Bool :=
  isZero a == false && isZero d == false && isZero Q == false &&
    isZero (CPoly.sub (CPoly.mul (CPoly.mul n1 a) Q) (CPoly.mul N d))

/-- The value of a polynomial at a rational number. -/
def snEval (p : CPoly ℚ) (c : ℚ) : ℚ := p.foldr (fun b acc ↦ b + c * acc) 0

/-- **The gate** (untrusted): the simple factors of `Q` prime to `a` have only small rational
roots (`n/d`, `|n| ≤ 12`, `d ≤ 4`). -/
def snGate (a Q : CPoly ℚ) : Bool :=
  let Q := CPoly.trim Q
  if Q.length ≤ 1 then true else
  let g1 := CPoly.trim (CPoly.egcd Q (CPoly.deriv Q)).1
  let S := CPoly.trim (CPoly.divMod Q g1).1
  let R := CPoly.trim (CPoly.divMod Q S).1
  let g2 := CPoly.trim (CPoly.egcd S R).1
  let S1 := CPoly.trim (CPoly.divMod S g2).1
  let g3 := CPoly.trim (CPoly.egcd S1 a).1
  let S2 := CPoly.trim (CPoly.divMod S1 g3).1
  if S2.length ≤ 1 then true else
  let cands : List ℚ := ((List.range 25).flatMap fun i ↦ [1, 2, 3, 4].map fun d ↦
    (((i : ℤ) - 12 : ℤ) : ℚ) / d).dedup
  decide ((cands.filter fun c ↦ snEval S2 c = 0).length + 1 = S2.length)

/-- **A part `(n₀ + n₁ y)/d` decided as `N/(Q y)`** by `D`, when the gate `G a Q` passes. -/
def onNorm (G : CPoly ℚ → CPoly ℚ → Bool) (D : UE → Option Bool) (f : UE) : Option Bool :=
  match snShape f with
  | some (n0, n1, A, a, d) =>
    if snCheck a n1 d (snNQ a n1 d).1 (snNQ a n1 d).2 && G a (snNQ a n1 d).2 &&
        runRat (snRat n0 d) == some true then
      D (snOdd A (snNQ a n1 d).1 (snNQ a n1 d).2)
    else none
  | none => none

lemma snShape_spec {f : UE} {n0 n1 a d : CPoly ℚ} {A : UE}
    (h : snShape f = some (n0, n1, A, a, d)) :
    ∃ P0 P1 Pd, f = .mul (.add P0 (.mul P1 (.root 2 A))) (.inv Pd) ∧ polyOf P0 = some n0 ∧
      polyOf P1 = some n1 ∧ polyOf A = some a ∧ polyOf Pd = some d := by
  unfold snShape at h
  split at h
  · rename_i P0 P1 A' Pd
    split at h
    · rename_i n0' n1' a' d' h0 h1 h2 h3
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨P0, P1, Pd, rfl, h0, h1, h2, h3⟩
    · cases h
  · cases h

lemma P_of_isZero {M : Type*} [Field M] [CharZero M] (x : M) {q : CPoly ℚ}
    (h : isZero q = true) : P x q = 0 := by
  simp [P, (isZero_iff q).mp h]

/-- **`onNorm` is correct** whenever `D` is, for every gate. -/
theorem onNorm_ok (G : CPoly ℚ → CPoly ℚ → Bool) (D : UE → Option Bool) (hD : UOK D) :
    UOK (onNorm G D) := by
  intro f ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold onNorm at h
  rcases hs : snShape f with _ | ⟨n0, n1, A, a, d⟩
  · rw [hs] at h; cases h
  rw [hs] at h
  simp only at h
  set N := (snNQ a n1 d).1
  set Q := (snNQ a n1 d).2
  split_ifs at h with hok
  simp only [snCheck, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨ha0, hd0⟩, hQ0⟩, hid⟩, -⟩, hrat⟩ := hok
  obtain ⟨P0, P1, Pd, rfl, h0, h1, hA, hd⟩ := snShape_spec hs
  have hAn := polyOf_nodes_nil A a hA
  have hmem : UE.root 2 A ∈ (UE.mul (.add P0 (.mul P1 (.root 2 A))) (.inv Pd)).nodes := by
    simp [UE.nodes]
  have hnodes : (snOdd A N Q).nodes = [.root 2 A] := by
    simp [snOdd, UE.nodes, ofPolyU_nodes, hAn]
  have hfn : ∀ s ∈ (UE.mul (.add P0 (.mul P1 (.root 2 A))) (.inv Pd)).nodes,
      s ∈ (snOdd A N Q).nodes := by
    intro s hs'
    rw [hnodes]
    simp [UE.nodes, polyOf_nodes_nil P0 n0 h0, polyOf_nodes_nil P1 n1 h1,
      polyOf_nodes_nil Pd d hd, hAn] at hs'
    simp [hs']
  have hR' : Realizes x ρ (snOdd A N Q) :=
    realizes_mono (fun s hs' ↦ by rw [hnodes] at hs'; rw [List.mem_singleton.mp hs']; exact hmem)
      hR
  have hG' : Gen K' x ρ (snOdd A N Q) := gen_sub hG hfn
  have key := hD _ ans h K' F' hC hconst x ρ hx hR' hG'
  rw [key]
  -- the values
  have hy : ρ (.root 2 A) ^ 2 = P x a := by
    rw [← polyOf_val x ρ A a hA]; exact hR.1 2 A hmem
  have hPa := P_ne_zero hC x hx a ha0
  have hPd := P_ne_zero hC x hx d hd0
  have hPQ := P_ne_zero hC x hx Q hQ0
  have hy0 : ρ (.root 2 A) ≠ 0 := fun h0 ↦ hPa (by rw [← hy, h0]; ring)
  have hN : P x N = P x n1 * ρ (.root 2 A) ^ 2 * P x Q / P x d := by
    have := P_of_isZero x hid
    rw [P_sub, P_mul, P_mul, P_mul, ← hy] at this
    field_simp
    linear_combination -this
  have hval : UE.val x ρ (UE.mul (.add P0 (.mul P1 (.root 2 A))) (.inv Pd)) =
      UE.val x ρ (snOdd A N Q) + UE.val x ρ (snRat n0 d) := by
    simp only [snOdd, snRat, UE.val, ofPolyU_val, polyOf_val x ρ P0 n0 h0,
      polyOf_val x ρ P1 n1 h1, polyOf_val x ρ Pd d hd]
    rw [hN]
    field_simp
    ring
  have hr : HasElementaryIntegral (UE.val x ρ (snRat n0 d)) :=
    (runRat_spec (Kc := K') _ true hrat hC x ρ hx).mp rfl
  rw [hval, hasElementaryIntegral_add_iff_left hr]

/-! ### The constant-curve routes on the algebraic expression -/

/-- The inner deciders of the constant-curve routes (those of `PE.constPiece?`; the tower of two
fields `uDecideCNQ0`, the slowest, last). -/
def cChain (e : UE) : Option Bool :=
  ((((((((((uDecideQ4M e).orElse fun _ ↦ uDecideSHM e).orElse fun _ ↦ uDecideQ4E e).orElse
    fun _ ↦ uDecideSHE e).orElse fun _ ↦ uDecideSHP e).orElse fun _ ↦ uDecideQ4P e).orElse
    fun _ ↦ uDecideSHT e).orElse fun _ ↦ uDecideQ4T e).orElse fun _ ↦ uDecideSQ6Mu e).orElse
    fun _ ↦ uDecideS6X e).orElse fun _ ↦ uDecideCNQ0 e

/-- **`cChain` is correct.** -/
theorem cChain_ok : UOK cChain := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold cChain at h
  rcases orElse_some_T h with h | h
  rotate_left
  · unfold uDecideCNQ0 at h
    rcases orElse_some_T h with h | h
    · exact uDecideQ4NQ_spec e ans h hC hconst x ρ hx hR hG
    · exact uDecideSHNQ_spec e ans h hC hconst x ρ hx hR hG
  rcases orElse_some_T h with h | h
  rotate_left
  · exact uDecideS6X_spec e ans h hC hconst x ρ hx hR hG
  rcases orElse_some_T h with h | h
  rotate_left
  · exact uDecideSQ6Mu_spec e ans h hC hconst x ρ hx hR hG
  rcases orElse_some_T h with h | h
  rotate_left
  · exact uDecideQ4T_spec e ans h hC hconst x ρ hx hR hG
  rcases orElse_some_T h with h | h
  rotate_left
  · exact uDecideSHT_spec e ans h hC hconst x ρ hx hR hG
  rcases orElse_some_T h with h | h
  rotate_left
  · exact uDecideQ4P_spec e ans h hC hconst x ρ hx hR hG
  rcases orElse_some_T h with h | h
  rotate_left
  · exact uDecideSHP_spec e ans h hC hconst x ρ hx hR hG
  rcases orElse_some_T h with h | h
  rotate_left
  · exact uDecideSHE_spec e ans h hC hconst x ρ hx hR hG
  rcases orElse_some_T h with h | h
  rotate_left
  · exact uDecideQ4E_spec e ans h hC hconst x ρ hx hR hG
  rcases orElse_some_T h with h | h
  · exact uDecideQ4M_spec e ans h hC hconst x ρ hx hR hG
  · exact uDecideSHM_spec e ans h hC hconst x ρ hx hR hG

/-! ### Nonzero constant factors -/

/-- The nonzero constant factors (`akzC`) of a product, and the rest. -/
def cpPeel : UE → UE × UE
  | .mul a b => (.mul (cpPeel a).1 (cpPeel b).1, .mul (cpPeel a).2 (cpPeel b).2)
  | .inv a => (.inv (cpPeel a).1, .inv (cpPeel a).2)
  | .neg a => (.neg (cpPeel a).1, (cpPeel a).2)
  | e => if akzC e then (e, .cst 1) else (.cst 1, e)

lemma cpPeel_val {F : Type*} [Field F] (x : F) (ρ : UE → F) :
    ∀ e : UE, UE.val x ρ e = UE.val x ρ (cpPeel e).1 * UE.val x ρ (cpPeel e).2
  | .mul a b => by
    simp only [cpPeel, UE.val]; rw [cpPeel_val x ρ a, cpPeel_val x ρ b]; ring
  | .inv a => by
    simp only [cpPeel, UE.val]; rw [cpPeel_val x ρ a, mul_inv]
  | .neg a => by
    simp only [cpPeel, UE.val]; rw [cpPeel_val x ρ a]; ring
  | .x => by simp [cpPeel, akzC, UE.val]
  | .cst q => by unfold cpPeel; split_ifs <;> simp [UE.val]
  | .add a b => by unfold cpPeel; split_ifs <;> simp [UE.val]
  | .root n a => by unfold cpPeel; split_ifs <;> simp [UE.val]
  | .exp a => by simp [cpPeel, akzC, UE.val]
  | .log a => by simp [cpPeel, akzC, UE.val]
  | .atan a => by simp [cpPeel, akzC, UE.val]

lemma cpPeel_akzC : ∀ e : UE, akzC (cpPeel e).1 = true
  | .mul a b => by simp [cpPeel, akzC, cpPeel_akzC a, cpPeel_akzC b]
  | .inv a => by simp [cpPeel, akzC, cpPeel_akzC a]
  | .neg a => by simp [cpPeel, akzC, cpPeel_akzC a]
  | .x => by simp [cpPeel, akzC]
  | .cst q => by unfold cpPeel; split_ifs with h <;> simp_all [akzC]
  | .add a b => by
    unfold cpPeel; split_ifs with h
    · exact h
    · simp [akzC]
  | .root n a => by unfold cpPeel; split_ifs with h <;> simp_all [akzC]
  | .exp a => by simp [cpPeel, akzC]
  | .log a => by simp [cpPeel, akzC]
  | .atan a => by simp [cpPeel, akzC]

lemma cpPeel_nodes : ∀ e : UE, (∀ t ∈ (cpPeel e).1.nodes, t ∈ e.nodes) ∧
    (∀ t ∈ (cpPeel e).2.nodes, t ∈ e.nodes) ∧
    (∀ t ∈ e.nodes, t ∈ (cpPeel e).1.nodes ∨ t ∈ (cpPeel e).2.nodes)
  | .mul a b => by
    obtain ⟨a1, a2, a3⟩ := cpPeel_nodes a
    obtain ⟨b1, b2, b3⟩ := cpPeel_nodes b
    simp only [cpPeel, UE.nodes, List.mem_append]
    refine ⟨fun t ht ↦ ht.imp (a1 t) (b1 t), fun t ht ↦ ht.imp (a2 t) (b2 t), fun t ht ↦ ?_⟩
    rcases ht with ht | ht
    · rcases a3 t ht with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases b3 t ht with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  | .inv a => by simpa [cpPeel, UE.nodes] using cpPeel_nodes a
  | .neg a => by
    obtain ⟨a1, a2, a3⟩ := cpPeel_nodes a
    simp only [cpPeel, UE.nodes]
    exact ⟨a1, a2, a3⟩
  | .x => by simp [cpPeel, akzC, UE.nodes]
  | .cst q => by unfold cpPeel; split_ifs <;> simp [UE.nodes]
  | .add a b => by unfold cpPeel; split_ifs <;> simp [UE.nodes]
  | .root n a => by unfold cpPeel; split_ifs <;> simp [UE.nodes]
  | .exp a => by simp [cpPeel, akzC, UE.nodes]
  | .log a => by simp [cpPeel, akzC, UE.nodes]
  | .atan a => by simp [cpPeel, akzC, UE.nodes]

/-- **Nonzero constant factors taken out**: `∫ c r` is elementary iff `∫ r` is (`c` a nonzero
constant: products of nonzero rationals and roots of nonzero rationals, `akzC`). -/
def cpDecide (D : UE → Option Bool) (e : UE) : Option Bool :=
  if (cpPeel e).2 == e then none else D (cpPeel e).2

theorem cpDecide_ok (D : UE → Option Bool) (hD : UOK D) : UOK (cpDecide D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold cpDecide at h
  split_ifs at h
  obtain ⟨n1, n2, n3⟩ := cpPeel_nodes e
  have hR' : Realizes x ρ (cpPeel e).2 := realizes_mono n2 hR
  have hc' : (UE.val x ρ (cpPeel e).1)′ = 0 :=
    akcC_deriv x ρ hR _ n1 (akzC_akcC _ (cpPeel_akzC e))
  have hc0 : UE.val x ρ (cpPeel e).1 ≠ 0 :=
    akzC_ne x ρ e (fun k a hn ↦ hR.1 k a hn) _ n1 (cpPeel_akzC e)
  have hG' : Gen K' x ρ (cpPeel e).2 := by
    intro z
    refine (IntermediateField.adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨t, ht, rfl⟩)
    · exact IntermediateField.subset_adjoin K' _ (Set.mem_insert _ _)
    · rcases n3 t ht with h1 | h1
      · have htK := akcC_node _ (akzC_akcC _ (cpPeel_akzC e)) h1
        have hd := akcC_deriv x ρ hR t (fun n hn ↦ akc_nodes_trans hn _ ht) htK
        rw [ls_val_node x ρ _ t h1] at hd
        obtain ⟨k, hk⟩ := hconst _ hd
        rw [← hk]
        exact IntermediateField.algebraMap_mem _ k
      · exact IntermediateField.subset_adjoin K' _ (Set.mem_insert_of_mem _ ⟨t, h1, rfl⟩)
  rw [hD _ ans h K' F' hC hconst x ρ hx hR' hG', cpPeel_val x ρ e]
  constructor
  · intro hi
    have := hi.const_mul (UE.val x ρ (cpPeel e).1) hc'
    first | exact this | (rwa [mul_comm] at this)
  · intro hi
    have := hi.const_mul (UE.val x ρ (cpPeel e).1)⁻¹ (by
      rw [Derivation.leibniz_inv, hc', smul_zero])
    simpa [← mul_assoc, inv_mul_cancel₀ hc0] using this

/-- **The parts of the split**: `uDecideX` on `N/(Q y)` when every simple pole outside the
branch points is rational, else (or without an answer) the constant-curve routes. -/
def csPartD (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  uOr (onNorm snGate (uDecideX search cert)) (onNorm (fun _ _ ↦ true) cChain)

theorem csPartD_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (csPartD search cert) :=
  uOr_ok _ _ (onNorm_ok _ _ (akzUX_ok search cert)) (onNorm_ok _ _ cChain_ok)

/-- The routes of `acsDecide` with the normalized parts. -/
def acsCore (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  let D₀ := uDecideX search cert
  let D₁ := uOr (csDecide (csPartD search cert)) (lsDecide D₀)
  uOr D₁ (uOr (cdDecide (uOr D₀ D₁)) prDecide)

theorem acsCore_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (acsCore search cert) := by
  have h₀ := akzUX_ok search cert
  have h₁ := uOr_ok _ _ (csDecide_ok _ (csPartD_ok search cert)) (lsDecide_ok _ h₀)
  exact uOr_ok _ _ h₁ (uOr_ok _ _ (cdDecide_ok _ (uOr_ok _ _ h₀ h₁)) prDecide_ok)

/-- **`acsDecide` with the normalized parts**, then with the nonzero constant factors taken out
(`√2 (x + √3)/√(x³ + 1)`). -/
def acsDecideN (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  uOr (acsCore search cert) (cpDecide (uOr (uDecideX search cert) (acsCore search cert)))

/-- **`acsDecideN` is correct**, for every search and every certificate function. -/
theorem acsDecideN_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (acsDecideN search cert) :=
  uOr_ok _ _ (acsCore_ok search cert)
    (cpDecide_ok _ (uOr_ok _ _ (akzUX_ok search cert) (acsCore_ok search cert)))

end Uni
