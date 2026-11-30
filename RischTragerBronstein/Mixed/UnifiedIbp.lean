import RischTragerBronstein.Mixed.UnifiedConicPt
import RischTragerBronstein.Mixed.UnifiedRadExact
import RischTragerBronstein.Mixed.UnifiedSub
import RischTragerBronstein.Mixed.UnifiedRtX

/-!
# Integration by parts against a logarithm: the logarithm leaves the field

`θ = log a` a node of `e`, `e = r θ + s` with `r`, `s` free of `θ` (`linTh`), and `R` with
`R′ = r` (`R` proposed by the library's searches `RXS.cands`, `EXS.cands`, checked by `eqCheck`:
`r ≡ dUE R` modulo `yⁿ M = p` for a radical `y = root(p/M, n)` of `e`, the shape of
`rexCheck`). Then

  `e = (R θ)′ + e₂`,  `e₂ = s − R a′/a`,

and `e₂` has no node `θ`: it is decided in its own field `N`, of which the field of `e` is the
logarithmic extension `N(θ)` (`subG_spec`), and `∫ e` is elementary iff `∫ e₂` is.

`log(x² + √(x⁴ + 3))` becomes `−x (2x + 2x³/√(x⁴ + 3))/(x² + √(x⁴ + 3))`, `log(x + √(x² + 4))/√x`
becomes `−2 √x (1 + x/√(x² + 4))/(x + √(x² + 4))`: algebraic functions on a curve of genus one,
decided in a fraction of a second, where the integrator of the tower with `θ` computes the
logarithmic part over number fields for minutes.

* `linTh_val`: `e = r θ + s`;
* `eqCheck_val`: `r = R′`;
* `ibpTry_spec`: for any decision function `D` correct in the shape of `uDecideS_spec`;
* `ibpDecide`, `ibpDecide_spec`: the logarithms, the radicals and the candidates in turn, `D`
  the deciders `chainK`, `uDecideRtX`, `uDecideMob` (`ibpD`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-! ### `e = r θ + s` -/

/-- The sum of two optional coefficients. -/
def oadd : Option UE → Option UE → Option UE
  | none, r => r
  | some r, none => some r
  | some r, some r' => some (.add r r')

/-- The product of two decompositions, when one of them is free of `θ`. -/
def omul (p q : Option UE × UE) : Option (Option UE × UE) :=
  match p.1, q.1 with
  | none, none => some (none, .mul p.2 q.2)
  | some r, none => some (some (.mul r q.2), .mul p.2 q.2)
  | none, some r => some (some (.mul p.2 r), .mul p.2 q.2)
  | some _, some _ => none

/-- The inverse of a decomposition free of `θ`. -/
def oinv (p : Option UE × UE) : Option (Option UE × UE) :=
  match p.1 with
  | none => some (none, .inv p.2)
  | some _ => none

/-- **`e = r θ + s`** (`r` absent: `none`), `θ = log a` a node; `none` when `e` is not linear in
`θ` that way. -/
def linTh (θ : UE) : UE → Option (Option UE × UE)
  | .x => some (none, .x)
  | .cst q => some (none, .cst q)
  | .add a b => (linTh θ a).bind fun p ↦ (linTh θ b).map fun q ↦ (oadd p.1 q.1, .add p.2 q.2)
  | .mul a b => (linTh θ a).bind fun p ↦ (linTh θ b).bind fun q ↦ omul p q
  | .neg a => (linTh θ a).map fun p ↦ (p.1.map .neg, .neg p.2)
  | .inv a => (linTh θ a).bind oinv
  | .root n a => some (none, .root n a)
  | .exp a => some (none, .exp a)
  | .log a => if UE.log a = θ then some (some (.cst 1), .cst 0) else some (none, .log a)
  | .atan a => some (none, .atan a)

section Lin

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

/-- The value of an optional coefficient (`0` when absent). -/
noncomputable def oval : Option UE → E
  | none => 0
  | some r => UE.val x ρ r

lemma oval_oadd : ∀ a b : Option UE, oval x ρ (oadd a b) = oval x ρ a + oval x ρ b
  | none, none => by simp [oadd, oval]
  | none, some _ => by simp [oadd, oval]
  | some _, none => by simp [oadd, oval]
  | some _, some _ => by simp [oadd, oval, UE.val]

lemma oval_neg : ∀ a : Option UE, oval x ρ (a.map .neg) = -oval x ρ a
  | none => by simp [oval]
  | some _ => by simp [oval, UE.val]

/-- **The decomposition is correct.** -/
lemma linTh_val (θ : UE) : ∀ (e : UE) (p : Option UE × UE), linTh θ e = some p →
    UE.val x ρ e = oval x ρ p.1 * UE.val x ρ θ + UE.val x ρ p.2
  | .x, p, h => by
    simp only [linTh, Option.some.injEq] at h
    subst h
    simp [oval]
  | .cst q, p, h => by
    simp only [linTh, Option.some.injEq] at h
    subst h
    simp [oval]
  | .add a b, p, h => by
    obtain ⟨pa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, linTh_val θ a pa ha, linTh_val θ b pb hb]
    simp only [oval_oadd, UE.val]
    ring
  | .mul a b, p, h => by
    obtain ⟨pa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    rw [UE.val, linTh_val θ a pa ha, linTh_val θ b pb hb]
    obtain ⟨ra, sa⟩ := pa
    obtain ⟨rb, sb⟩ := pb
    cases ra <;> cases rb <;> simp only [omul, Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> simp only [oval, UE.val] <;> ring
  | .neg a, p, h => by
    obtain ⟨pa, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, linTh_val θ a pa ha]
    simp only [oval_neg, UE.val]
    ring
  | .inv a, p, h => by
    obtain ⟨pa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    rw [UE.val, linTh_val θ a pa ha]
    obtain ⟨ra, sa⟩ := pa
    cases ra <;> simp only [oinv, Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [oval, UE.val]
  | .root n a, p, h => by
    simp only [linTh, Option.some.injEq] at h
    subst h
    simp [oval]
  | .exp a, p, h => by
    simp only [linTh, Option.some.injEq] at h
    subst h
    simp [oval]
  | .log a, p, h => by
    simp only [linTh] at h
    split_ifs at h with hθ
    · obtain rfl := Option.some.inj h
      rw [← hθ]
      simp [oval, UE.val]
    · obtain rfl := Option.some.inj h
      simp [oval]
  | .atan a, p, h => by
    simp only [linTh, Option.some.injEq] at h
    subst h
    simp [oval]

end Lin

/-! ### `r = R′` modulo a radical relation -/

namespace RX

open LD EX

/-- `r = s` modulo `yⁿ M = p` (cross multiplication). -/
def propE (rl : Rel) (iy n : ℕ) (pP : Pol) (M : List ℕ) (r s : NF) : Bool :=
  radC rl iy n pP M (pmul r.1 (pmul [(s.2.1, 1)] s.2.2) ++
    pneg (pmul s.1 (pmul [(r.2.1, 1)] r.2.2))) = []

lemma propE_val {E : Type*} [Field E] [CharZero E] (g : ℕ → E) (rl : Rel) (hrl : RelOK g rl)
    (iy n : ℕ) (pP : Pol) (M : List ℕ)
    (hy : g iy ^ n * mev g M = pev g pP) (hM : mev g M ≠ 0) (r s : NF)
    (h : propE rl iy n pP M r s = true)
    (hr : mev g r.2.1 ≠ 0) (hrq : pev g r.2.2 ≠ 0)
    (hs : mev g s.2.1 ≠ 0) (hsq : pev g s.2.2 ≠ 0) :
    pev g r.1 * (mev g r.2.1 * pev g r.2.2)⁻¹ =
      pev g s.1 * (mev g s.2.1 * pev g s.2.2)⁻¹ := by
  unfold propE at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨K, hK⟩ := pev_radC g rl hrl iy n pP M hy
    (pmul r.1 (pmul [(s.2.1, 1)] s.2.2) ++ pneg (pmul s.1 (pmul [(r.2.1, 1)] r.2.2)))
  rw [h, pev_nil] at hK
  have h0 := (mul_eq_zero.mp hK.symm).resolve_right (pow_ne_zero _ hM)
  rw [pev_append, pev_pneg, pev_pmul, pev_pmul, pev_pmul, pev_pmul,
    pev_single, pev_single] at h0
  simp only [Rat.cast_one, one_mul] at h0
  field_simp
  linear_combination h0

end RX

/-- **The check `r = R′`**: `y = root(a, n)` a node of `e`, `a = p/M` (`p` known nonzero, the
conditions of `rexCheck`), the nodes of `R` among those of `e`, and `r ≡ dUE R` modulo
`yⁿ M = p`, `y` inverted as a nonzero atom. -/
def eqCheck (e r R : UE) (n : ℕ) (a : UE) : Bool :=
  match LD.aIdx (.root n a) (.x :: e.nodes), nf0 e a with
  | some iy, some (pP, M, Q) =>
    decide (0 < n) && decide (UE.root n a ∈ e.nodes) && decide (Q = EX.pone) &&
      (exNZ e pP || nzLin e pP) && R.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
      match dUE R with
      | none => false
      | some d =>
        match EX.nf3 (.x :: e.nodes) (fun i ↦ LD.nzA (.x :: e.nodes) i || decide (i = iy))
            (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) (fun P ↦ exNZ e P || nzLin e P)
            (sInv r),
          EX.nf3 (.x :: e.nodes) (fun i ↦ LD.nzA (.x :: e.nodes) i || decide (i = iy))
            (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) (fun P ↦ exNZ e P || nzLin e P)
            (sInv d) with
        | some r', some s' =>
          RX.propE (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) iy n pP M r' s'
        | _, _ => false
  | _, _ => false

/-- **`eqCheck` is correct**: `r = R′` in every realization of `e`. -/
theorem eqCheck_val {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e r R : UE) (n : ℕ) (a : UE) (hR : Realizes x ρ e) (hx : x′ = 1)
    (h : eqCheck e r R n a = true) :
    UE.val x ρ r = (UE.val x ρ R)′ := by
  unfold eqCheck at h
  split at h
  · next iy pP M Q hiy hpa =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hn, hmem⟩, rfl⟩, hpnz⟩, hF⟩, hm⟩ := h
    have hf := ex_hf x ρ hR hx
    have hrl := ex_hrl x ρ hR hx
    have hX := exNZ_ne x ρ hR hx
    set g := LD.gA x ρ (.x :: e.nodes)
    have hgy : g iy = ρ (.root n a) := by
      simp only [g, LD.gA, LD.aIdx_getD _ _ iy hiy, UE.val]
    obtain ⟨hMnz, -, hva⟩ := EX.nf3_val x ρ _ _ _ _ hf hrl hX a _ hpa
    simp only [EX.pev_pone, mul_one] at hva
    have hM : LD.mev g M ≠ 0 := LD.mev_ne_zero _ _ _ hf hMnz
    have hp0 : LD.pev g pP ≠ 0 := by
      rcases hpnz with h1 | h1
      · exact hX pP h1
      · exact nzLin_ne x ρ e hR hx pP h1
    have hy : g iy ^ n * LD.mev g M = LD.pev g pP := by
      rw [hgy, hR.1 n a hmem, hva]
      exact inv_mul_cancel_right₀ hM _
    have hy0 : g iy ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn.ne', zero_mul] at hy
      exact hp0 hy.symm
    have hf' : ∀ i, (LD.nzA (.x :: e.nodes) i || decide (i = iy)) = true → g i ≠ 0 := by
      intro i hi
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hi
      rcases hi with hi | rfl
      · exact hf i hi
      · exact hy0
    have hX' : ∀ P, (exNZ e P || nzLin e P) = true → LD.pev g P ≠ 0 := by
      intro P hP
      simp only [Bool.or_eq_true] at hP
      rcases hP with h1 | h1
      · exact hX P h1
      · exact nzLin_ne x ρ e hR hx P h1
    split at hm
    · simp at hm
    · next d hd =>
      split at hm
      · next r' s' hr hs =>
        obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x ρ _ _ _ _ hf' hrl hX' _ r' hr
        obtain ⟨n₂, q₂, v₂⟩ := EX.nf3_val x ρ _ _ _ _ hf' hrl hX' _ s' hs
        rw [val_sInv] at v₁ v₂
        have hq := RX.propE_val g _ hrl iy n pP M hy hM r' s' hm
          (LD.mev_ne_zero _ _ _ hf' n₁) q₁ (LD.mev_ne_zero _ _ _ hf' n₂) q₂
        have hdv := dUE_val x ρ hR hx R d hF hd
        rw [v₁, hq, ← v₂, hdv]
      · simp at hm
  · simp at h

/-! ### The reduction -/

/-- `e₂ = s − R a′/a`. -/
def ibpE (a R s da : UE) : UE := .add s (.neg (.mul R (.mul da (.inv a))))

/-- The checks on the nodes: `log a` a node of `e`, the nodes of `e₂` nodes of `e` other than
`log a`, every node of `e` other than `log a` a node of `e₂`, the roots of positive order. -/
def ibpOK (e a R s da : UE) : Bool :=
  decide (UE.log a ∈ e.nodes) && rootsPos (ibpE a R s da) &&
    (ibpE a R s da).nodes.all (fun m ↦ decide (m ∈ e.nodes) && decide (m ≠ UE.log a)) &&
    e.nodes.all (fun m ↦ decide (m = UE.log a) || decide (m ∈ (ibpE a R s da).nodes))

/-- **The decision of `e` by `D` on `e₂`**, for the logarithm `log a`, the candidate `R` and the
radical `root(b, n)` of the check. -/
def ibpTry (D : UE → Option Bool) (e a R : UE) (n : ℕ) (b : UE) : Option Bool :=
  match linTh (.log a) e, dUE a with
  | some (some r, s), some da =>
    if ibpOK e a R s da && eqCheck e r R n b then D (ibpE a R s da) else none
  | _, _ => none

set_option maxHeartbeats 1600000 in
-- the field of `e₂` and the logarithmic generator
/-- **`ibpTry` is correct** for a decision function `D` correct in the shape of
`uDecideS_spec`. -/
theorem ibpTry_spec (D : UE → Option Bool) (hD : UOK D)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e a R : UE) (n : ℕ) (b : UE) (ans : Bool) (h : ibpTry D e a R n b = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold ibpTry at h
  split at h
  · rename_i r s da hlin hda
    split_ifs at h with hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hok1, heq⟩ := hok
    simp only [ibpOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      at hok1
    obtain ⟨⟨⟨hθ, hpos⟩, hsub⟩, hback⟩ := hok1
    have hR₂ : Realizes x ρ (ibpE a R s da) := realizes_mono (fun m hm ↦ (hsub m hm).1) hR
    have haE : ∀ m ∈ a.nodes, m ∈ e.nodes := fun m hm ↦
      nodes_sub e (.log a) hθ m (by simp [UE.nodes, hm])
    have ha₂ : ∀ m ∈ a.nodes, m ∈ (ibpE a R s da).nodes := fun m hm ↦ by
      simp [ibpE, UE.nodes, hm]
    have hdav : UE.val x ρ da = (UE.val x ρ a)′ := dUE_val x ρ hR hx a da haE hda
    obtain ⟨hθd, ha0⟩ := hR.2.2.1 a hθ
    have hv := linTh_val x ρ (.log a) e _ hlin
    have hRv := eqCheck_val x ρ e r R n b hR hx heq
    simp only [oval] at hv
    have hval : UE.val x ρ e =
        UE.val x ρ (ibpE a R s da) + (UE.val x ρ R * ρ (.log a))′ := by
      rw [hv]
      simp only [ibpE, UE.val]
      rw [Derivation.leibniz, hθd, hdav, ← hRv, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
      ring
    have hD₂ : ans = true ↔ HasElementaryIntegral (UE.val x ρ (ibpE a R s da)) := by
      refine subG_spec (ibpE a R s da) ans
        (fun K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
          hD _ ans h K' F' hC' hc' x' ρ' hx' hR' hG')
        hpos hC hconst x ρ hx hR₂ (ρ (.log a)) (UE.val x ρ a) ?_ ?_ ?_
      · exact val_mem_of_nodes x ρ _ (subset_adjoin Kc _ (Set.mem_insert _ _)) a
          (fun m hm ↦ subset_adjoin Kc _ (Set.mem_insert_of_mem _ ⟨m, ha₂ m hm, rfl⟩))
      · exact Or.inr (Or.inl ⟨hθd, ha0⟩)
      · intro z
        refine (adjoin_le_iff.mpr ?_) (hG z)
        rintro v (rfl | ⟨m, hm, rfl⟩)
        · exact subset_adjoin Kc _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · rcases hback m hm with hm₁ | hm₂
          · rw [hm₁]
            exact subset_adjoin Kc _ (Set.mem_insert _ _)
          · exact subset_adjoin Kc _
              (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨m, hm₂, rfl⟩))
    rw [hD₂, hval]
    constructor
    · intro h1
      exact h1.add (hasElementaryIntegral_of_deriv _)
    · intro h1
      have := h1.sub (hasElementaryIntegral_of_deriv (UE.val x ρ R * ρ (.log a)))
      simpa using this
  · cases h

/-! ### The candidates, the decision -/

/-- A polynomial as an expression (Horner). -/
def polyUE (p : CPoly ℚ) : UE := p.foldr (fun c acc ↦ .add (.cst c) (.mul .x acc)) (.cst 0)

/-- The antiderivative of a polynomial without constant term. -/
def antiP (p : CPoly ℚ) : CPoly ℚ := 0 :: p.mapIdx fun i c ↦ c / ((i : ℚ) + 1)

/-- The antiderivative of `c(x) log x + s(x)` (`c`, `s` polynomials):
`P log x − ∫ P/x + ∫ s`, `P = ∫ c`. -/
def antiPL (r : UE) : Option UE :=
  match linTh (.log .x) r with
  | some (ro, s₀) =>
    (match ro with
      | none => some []
      | some c => polyOf c).bind fun cp ↦
    (polyOf s₀).map fun sp ↦
      let P := antiP cp
      if P.all (· == 0) then polyUE (antiP sp)
      else .add (.mul (polyUE P) (.log .x))
        (.add (.neg (polyUE (antiP P.tail))) (polyUE (antiP sp)))
  | none => none

/-- The candidates `R` for `r` (the library's searches `RXS.cands`, `EXS.cands`, `antiPL`:
untrusted, checked by `eqCheck`). -/
def ibpCands (e a : UE) (n : ℕ) (b : UE) : List UE :=
  match linTh (.log a) e with
  | some (some r, _) =>
    (antiPL r).toList ++
    -- (the radical `root(b, n)` and the candidates `x`, `x²` brought in by terms `0 · y`, `0 · x`)
    ((RXS.cands (.add r (.add (.mul (.cst 0) (.root n b)) (.mul (.cst 0) .x))) n b).map
      (·.1)) ++ ((EXS.cands (.add r (.mul (.cst 0) .x))).map (·.1))
  | _ => []

/-- **Integration by parts against a logarithm**, `D` on `e₂`: the logarithms of `e`, the
radicals of `e` and the candidates in turn. -/
def ibpG (D : UE → Option Bool) (e : UE) : Option Bool :=
  let ns := e.nodes.eraseDups
  ns.findSome? fun t ↦
    match t with
    | .log a =>
      ns.findSome? fun u ↦
        match u with
        | .root n b => (ibpCands e a n b).findSome? fun R ↦ ibpTry D e a R n b
        | _ => none
    | _ => none

lemma ibpG_ok (D : UE → Option Bool) (hD : UOK D) : UOK (ibpG D) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold ibpG at h
  obtain ⟨t, -, ht⟩ := List.exists_of_findSome?_eq_some h
  split at ht
  · obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some ht
    split at hu
    · obtain ⟨R, -, hR'⟩ := List.exists_of_findSome?_eq_some hu
      exact ibpTry_spec D hD e _ R _ _ ans hR' hC hconst x ρ hx hR hG
    · cases hu
  · cases ht

/-- **The deciders on `e₂`**: `chainK`, then the readings in a root of `x` (`uDecideRtX`) and in
a Möbius radical (`uDecideMob`). -/
def ibpD (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  ((chainK search cert e).orElse fun _ ↦ uDecideRtX search cert e).orElse fun _ ↦
    uDecideMob search cert e

lemma ibpD_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (ibpD search cert) := by
  have h2 : UOK (uDecideRtX search cert) := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideRtX_spec search cert e ans h hC hc x ρ hx hR hG
  have h3 : UOK (uDecideMob search cert) := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideMob_spec search cert e ans h hC hc x ρ hx hR hG
  exact ((chainK_ok search cert).orElse h2).orElse h3

/-- **`ibpG` with the deciders `ibpD`.** -/
def ibpDecide (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  ibpG (ibpD search cert) e

/-- **`ibpDecide` is correct**, for every search and every certificate function. -/
theorem ibpDecide_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : ibpDecide search cert e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  ibpG_ok _ (ibpD_ok search cert) e ans h Kc E hC hconst x ρ hx hR hG

/-- A logarithm whose argument has a radical of a non-constant function. -/
def logRad : UE → Bool
  | .log a => a.nodes.any rootNC
  | _ => false

/-- **When to integrate by parts first** (the tool's order, no part of the theorem): not a case
of `conPEarly` or `mobConEarly`; a logarithm of an expression with a radical of a non-constant
function, no arctangent, the expression linear in that logarithm. -/
def ibpEarly (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  !conPEarly e && !mobConEarly e && hasLogOnly ns &&
    ns.any fun t ↦ logRad t &&
      match linTh t e with
      | some (some _, _) => true
      | _ => false

end Uni
