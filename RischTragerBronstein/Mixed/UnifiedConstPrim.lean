import RischTragerBronstein.Mixed.UnifiedConstSplitP

/-!
# An algebraic constant beside logarithms and arctangents

`log(x) (x + √2)/(x² + 1)`, `log(x + √2)`, `log x/(x − √2)`, `atan x/(x + √3)`: an expression
whose nodes are one root of a rational number `κ = root n (cst c)` and one or two tower nodes
`log u`, `atan u` (`u` a rational function of `x` over `ℚ(κ)`) or one such primitive and one
exponential `exp a` (`a` a polynomial in `x` over `ℚ(κ)`) is a rational expression in `x`, `κ`
and the tower nodes. It is decided in `ℚ(κ)(x)(t)` (resp. `ℚ(κ)(x)(t₁)(t₂)`) by the tower
deciders over the number field `ℚ[k]/(f)`, `f` an irreducible factor of `kⁿ − c`:
`Tower.decidePrim` (`decidePrim_spec`), `Tower.decide3` of the kinds `prim2` and `expPrim`
(`decide3_prim2_spec`, `decide3_expPrim_spec`), all generic in the field of constants.

* `frKq` (`frKq_val`): a rational function of `x` over `ℚ(κ)`, `κ` any root node;
* `etaR`, `etaOK` (`etaK_deriv`): `t′ = En/Ed` for `t = log u` (`u′/u`) or `t = atan u`
  (`u′/(1 + u²)`), `(En, Ed)` reduced by an unverified gcd and checked by cross-multiplication;
* `pkFor` (`pkFor_spec`), `runPK` (`runPK_spec`): the decision for one factor `f`, and for every
  factor of a factorisation of `kⁿ − c` when the answers agree (`κ` is a root of one of them);
* **`pkDecide`**, **`pkDecide_ok : UOK pkDecide`**: the certificate read from the nodes.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

section Dec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The quotient of polynomials in `x` over `ℚ(κ)` of an expression in `x` and the node `rκ`. -/
def frKq (rκ : UE) : UE → Option (CPoly (NFC.NF f) × CPoly (NFC.NF f))
  | .x => some ([0, 1], [1])
  | .cst q => some ([((q : ℚ) : NFC.NF f)], [1])
  | .add a b => (frKq rκ a).bind fun u ↦ (frKq rκ b).bind fun v ↦
      some (CPoly.add (CPoly.mul u.1 v.2) (CPoly.mul v.1 u.2), CPoly.mul u.2 v.2)
  | .mul a b => (frKq rκ a).bind fun u ↦ (frKq rκ b).bind fun v ↦
      some (CPoly.mul u.1 v.1, CPoly.mul u.2 v.2)
  | .neg a => (frKq rκ a).bind fun u ↦ some (CPoly.neg u.1, u.2)
  | .inv a => (frKq rκ a).bind fun u ↦ if CPoly.isZero u.1 then none else some (u.2, u.1)
  | .root n a => if UE.root n a = rκ then some ([NFC.mk f [0, 1]], [1]) else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

lemma frKq_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (rκ : UE) (ι : NFC.NF f →+* E)
    (hι : ι (NFC.mk f [0, 1]) = ρ rκ)
    (hinj : ∀ P : (NFC.NF f)[X], eval₂ ι x P = 0 → P = 0) :
    ∀ (e : UE) (w : CPoly (NFC.NF f) × CPoly (NFC.NF f)), frKq f rκ e = some w →
      toPoly w.2 ≠ 0 ∧ UE.val x ρ e = eval₂ ι x (toPoly w.1) / eval₂ ι x (toPoly w.2)
  | .x, w, h => by
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    simp [UE.val, CPoly.toPoly]
  | .cst q, w, h => by
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    simp [UE.val, CPoly.toPoly]
  | .add a b, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frKq_val x ρ rκ ι hι hinj a u hu
    obtain ⟨hv0, hvb⟩ := frKq_val x ρ rκ ι hι hinj b v hv
    have hu1 : eval₂ ι x (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ ι x (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [UE.val, hua, hvb, toPoly_add, toPoly_mul, toPoly_mul, toPoly_mul, eval₂_add, eval₂_mul,
      eval₂_mul, eval₂_mul]
    field_simp
  | .mul a b, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frKq_val x ρ rκ ι hι hinj a u hu
    obtain ⟨hv0, hvb⟩ := frKq_val x ρ rκ ι hι hinj b v hv
    have hu1 : eval₂ ι x (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ ι x (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [UE.val, hua, hvb, toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul]
    field_simp
  | .neg a, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frKq_val x ρ rκ ι hι hinj a u hu
    refine ⟨hu0, ?_⟩
    rw [UE.val, hua, toPoly_neg, eval₂_neg, neg_div]
  | .inv a, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frKq_val x ρ rκ ι hι hinj a u hu
    have hn0 : toPoly u.1 ≠ 0 := fun h0 ↦ hz ((CPoly.isZero_iff _).mpr h0)
    refine ⟨hn0, ?_⟩
    rw [UE.val, hua, inv_div]
  | .root n a, w, h => by
    unfold frKq at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    rw [UE.val, hr, ← hι]
    simp [CPoly.toPoly]
  | .exp _, w, h => by cases h
  | .log _, w, h => by cases h
  | .atan _, w, h => by cases h

/-- The derivative of `log u` (`u′/u`) or `atan u` (`u′/(1 + u²)`), `u = N/D`, unreduced. -/
def etaK (isA : Bool) (w : CPoly (NFC.NF f) × CPoly (NFC.NF f)) :
    CPoly (NFC.NF f) × CPoly (NFC.NF f) :=
  (CPoly.sub (CPoly.mul (CPoly.deriv w.1) w.2) (CPoly.mul w.1 (CPoly.deriv w.2)),
    if isA then CPoly.add (CPoly.mul w.1 w.1) (CPoly.mul w.2 w.2) else CPoly.mul w.1 w.2)

/-- The same reduced by a greatest common divisor (not verified: `etaOK` checks it). -/
def etaR (isA : Bool) (w : CPoly (NFC.NF f) × CPoly (NFC.NF f)) :
    CPoly (NFC.NF f) × CPoly (NFC.NF f) :=
  let η := etaK f isA w
  let g := CPoly.gcd η.1 η.2
  if (trim g).length ≤ 1 then (trim η.1, trim η.2)
  else (trim (CPoly.divMod η.1 g).1, trim (CPoly.divMod η.2 g).1)

/-- `En/Ed` equals the unreduced quotient: `Ed ≠ 0` and `En · den = Ed · num`. -/
def etaOK (isA : Bool) (w : CPoly (NFC.NF f) × CPoly (NFC.NF f))
    (η : CPoly (NFC.NF f) × CPoly (NFC.NF f)) : Bool :=
  !CPoly.isZero η.2 &&
    CPoly.isZero (CPoly.sub (CPoly.mul η.1 (etaK f isA w).2) (CPoly.mul η.2 (etaK f isA w).1))

end Dec

section Deriv

variable {E : Type*} [Field E] [CharZero E] [Differential E]

set_option maxHeartbeats 800000 in
-- the derivative of a primitive node over the number field
/-- **The derivative of a primitive node**, `u = N/D` over `ℚ(κ)`: `t′ = En/Ed`. -/
lemma etaK_deriv (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ : UE) (x : E)
    (ρ : UE → E) (hx : x′ = 1) (ι : NFC.NF f →+* E) (hιc : ∀ r, (ι r)′ = 0)
    (hι : ι (NFC.mk f [0, 1]) = ρ rκ)
    (hinj : ∀ P : (NFC.NF f)[X], eval₂ ι x P = 0 → P = 0)
    (isA : Bool) (u : UE) (w η : CPoly (NFC.NF f) × CPoly (NFC.NF f))
    (hw : frKq f rκ u = some w) (hok : etaOK f isA w η = true) (e : UE) (hR : Realizes x ρ e)
    (hmem : primNode isA u ∈ e.nodes) :
    (ρ (primNode isA u))′ = eval₂ ι x (toPoly η.1) / eval₂ ι x (toPoly η.2) := by
  obtain ⟨hD0, hu⟩ := frKq_val f x ρ rκ ι hι hinj u w hw
  unfold etaOK at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨hEd, hcross⟩ := hok
  have hEd0 : eval₂ ι x (toPoly η.2) ≠ 0 := fun h0 ↦ by
    have h1 := (CPoly.isZero_iff _).mpr (hinj _ h0)
    rw [hEd] at h1
    cases h1
  set N := eval₂ ι x (toPoly w.1) with hNdef
  set D := eval₂ ι x (toPoly w.2) with hDdef
  set N' := eval₂ ι x (toPoly (CPoly.deriv w.1)) with hN'def
  set D' := eval₂ ι x (toPoly (CPoly.deriv w.2)) with hD'def
  have hD1 : D ≠ 0 := fun h0 ↦ hD0 (hinj _ h0)
  have hdN : N′ = N' := by rw [hNdef, hN'def, deriv_eval₂_const ι hιc x hx, toPoly_deriv]
  have hdD : D′ = D' := by rw [hDdef, hD'def, deriv_eval₂_const ι hιc x hx, toPoly_deriv]
  have hq : (N / D)′ = (N' * D - N * D') / D ^ 2 := by
    rw [Derivation.leibniz_div, hdN, hdD]
    simp only [smul_eq_mul]
    rw [eq_div_iff (pow_ne_zero 2 hD1)]
    field_simp
    try ring
  have h3 := (CPoly.isZero_iff _).mp hcross
  rw [toPoly_sub, sub_eq_zero] at h3
  have h4 := congrArg (eval₂ ι x) h3
  simp only [toPoly_mul, eval₂_mul] at h4
  cases isA with
  | true =>
    have hat := hR.2.2.2.1 u hmem
    have hden : eval₂ ι x (toPoly (etaK f true w).2) = N * N + D * D := by
      simp [etaK, toPoly_add, toPoly_mul, eval₂_add, eval₂_mul, hNdef, hDdef]
    have hnum : eval₂ ι x (toPoly (etaK f true w).1) = N' * D - N * D' := by
      simp [etaK, toPoly_sub, toPoly_mul, eval₂_sub, eval₂_mul, hNdef, hDdef, hN'def, hD'def]
    rw [hden, hnum] at h4
    have hone : 1 + (N / D) ^ 2 = (N ^ 2 + D ^ 2) / D ^ 2 := by
      field_simp
      try ring
    have hsum : N ^ 2 + D ^ 2 ≠ 0 := fun h0 ↦ hat.2 (by rw [hu, hone, h0, zero_div])
    change (ρ (.atan u))′ = _
    rw [hat.1, hu, hq, hone, div_div_div_cancel_right₀ (pow_ne_zero 2 hD1),
      div_eq_div_iff hsum hEd0]
    linear_combination -h4
  | false =>
    have hl := hR.2.2.1 u hmem
    have hden : eval₂ ι x (toPoly (etaK f false w).2) = N * D := by
      simp [etaK, toPoly_mul, eval₂_mul, hNdef, hDdef]
    have hnum : eval₂ ι x (toPoly (etaK f false w).1) = N' * D - N * D' := by
      simp [etaK, toPoly_sub, toPoly_mul, eval₂_sub, eval₂_mul, hNdef, hDdef, hN'def, hD'def]
    rw [hden, hnum] at h4
    have hN0 : N ≠ 0 := fun h0 ↦ hl.2 (by rw [hu, h0, zero_div])
    have hdd : (N' * D - N * D') / D ^ 2 / (N / D) = (N' * D - N * D') / (N * D) := by
      field_simp
    change (ρ (.log u))′ = _
    rw [hl.1, hu, hq, hdd, div_eq_div_iff (mul_ne_zero hN0 hD1) hEd0]
    linear_combination -h4

end Deriv

/-! ### The shapes and the decision for one factor -/

/-- The tower nodes beside `κ`: one primitive; two primitives; a primitive and an exponential. -/
inductive PKShape
  | one (isA : Bool) (u : UE)
  | two (isA₁ : Bool) (u₁ : UE) (isA₂ : Bool) (u₂ : UE)
  | ep (isA : Bool) (u : UE) (arg : UE)

/-- The tower nodes of a shape. -/
def PKShape.nodes : PKShape → List UE
  | .one isA u => [primNode isA u]
  | .two isA₁ u₁ isA₂ u₂ => [primNode isA₁ u₁, primNode isA₂ u₂]
  | .ep isA u arg => [primNode isA u, .exp arg]

/-- The constant node `ⁿ√c`. -/
def kNode (n : ℕ) (c : ℚ) : UE := .root n (.cst c)

/-- The decision in `ℚ(κ)(x)(t)` or `ℚ(κ)(x)(t₁)(t₂)` for `κ` a root of the factor `f`. -/
def pkFor (f : CPoly ℚ) (n : ℕ) (c : ℚ) (sh : PKShape) (e : UE) : Option Bool :=
  if hf : Kron.irredQ f = true then
    haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
    match sh with
    | .one isA u =>
      (frKq f (kNode n c) u).bind fun w ↦
        let η := etaR f isA w
        if etaOK f isA w η && CPoly.rationalCheck η.1 η.2 (CPoly.integrateRational η.1 η.2) &&
            !CPoly.isZero (CPoly.integrateRational η.1 η.2).r then
          (toMEnn (primNode isA u) (kNode n c) e).map fun t ↦
            Tower.decidePrim η.1 η.2 (CPoly.integrateRational η.1 η.2)
              (fun _ ↦ NFC.mk f [0, 1]) t
        else none
    | .two isA₁ u₁ isA₂ u₂ =>
      (frKq f (kNode n c) u₁).bind fun w₁ ↦ (frKq f (kNode n c) u₂).bind fun w₂ ↦
        let η₁ := etaR f isA₁ w₁
        let η₂ := etaR f isA₂ w₂
        if etaOK f isA₁ w₁ η₁ && etaOK f isA₂ w₂ η₂ &&
            (Tower.Tower3Spec.prim2 η₁.1 η₁.2 η₂.1 η₂.2 (CPoly.integrateRational η₁.1 η₁.2)
              (CPoly.integrateRational η₂.1 η₂.2)).certs then
          (toMEkp (kNode n c) (primNode isA₁ u₁) (primNode isA₂ u₂) e).map fun t ↦
            Tower.decide3 (.prim2 η₁.1 η₁.2 η₂.1 η₂.2 (CPoly.integrateRational η₁.1 η₁.2)
              (CPoly.integrateRational η₂.1 η₂.2)) (fun _ ↦ NFC.mk f [0, 1]) t
        else none
    | .ep isA u arg =>
      (frKq f (kNode n c) u).bind fun w ↦ (polyK f (kNode n c) arg).bind fun a ↦
        let η := etaR f isA w
        if etaOK f isA w η &&
            (Tower.Tower3Spec.expPrim η.1 η.2 (CPoly.integrateRational η.1 η.2) a).certs then
          (toMEkp (kNode n c) (primNode isA u) (.exp arg) e).map fun t ↦
            Tower.decide3 (.expPrim η.1 η.2 (CPoly.integrateRational η.1 η.2) a)
              (fun _ ↦ NFC.mk f [0, 1]) t
        else none
  else none

section Spec

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The field is generated by `x`, `κ`, one node and constants. -/
lemma genK1 (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (e κ t : UE)
    (hsub : ∀ s ∈ e.nodes, s ∈ [κ, t]) (hκ' : (ρ κ)′ = 0) (hG : Gen Kc x ρ e) :
    ∀ z : E, z ∈ Subfield.closure (({x, ρ t} : Set E) ∪ {c : E | c′ = 0}) := by
  intro z
  have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
      insert x (ρ '' {s | s ∈ e.nodes})) := hG z
  refine Subfield.closure_le.mpr ?_ hz
  rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
  · refine Subfield.subset_closure (Or.inr ?_)
    show (algebraMap Kc E k)′ = 0
    rw [deriv_algebraMap, hC, map_zero]
  · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
  · rcases List.mem_pair.mp (hsub s hs) with rfl | rfl
    · exact Subfield.subset_closure (Or.inr hκ')
    · exact Subfield.subset_closure (Or.inl (Or.inr rfl))

/-- The field is generated by `x`, `κ`, two nodes and constants. -/
lemma genK2 (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (e κ t₁ t₂ : UE)
    (hsub : ∀ s ∈ e.nodes, s ∈ [κ, t₁, t₂]) (hκ' : (ρ κ)′ = 0) (hG : Gen Kc x ρ e) :
    ∀ z : E, z ∈ Subfield.closure (({x, ρ t₁, ρ t₂} : Set E) ∪ {c : E | c′ = 0}) := by
  intro z
  have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
      insert x (ρ '' {s | s ∈ e.nodes})) := hG z
  refine Subfield.closure_le.mpr ?_ hz
  rintro w (⟨k, rfl⟩ | hwx | ⟨s, hs, rfl⟩)
  · refine Subfield.subset_closure (Or.inr ?_)
    change (algebraMap Kc E k)′ = 0
    rw [deriv_algebraMap, hC, map_zero]
  · rw [hwx]
    exact Subfield.subset_closure (Or.inl (Set.mem_insert _ _))
  · rcases List.mem_cons.mp (hsub s hs) with rfl | h2
    · exact Subfield.subset_closure (Or.inr hκ')
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact Subfield.subset_closure (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · rw [List.mem_singleton.mp h3]
        exact Subfield.subset_closure
          (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))

set_option maxHeartbeats 1600000 in
-- the number field as a field of constants
/-- **The decision for the factor of which `κ` is a root.** -/
theorem pkFor_spec (f : CPoly ℚ) (n : ℕ) (c : ℚ) (sh : PKShape) (e : UE) (ans : Bool)
    (h : pkFor f n c sh e = some ans) (hsub : ∀ s ∈ e.nodes, s ∈ kNode n c :: sh.nodes)
    (hmem : ∀ s ∈ sh.nodes, s ∈ e.nodes)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hκ' : (ρ (kNode n c))′ = 0)
    (hroot : aeval (ρ (kNode n c)) (toPoly f) = 0) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold pkFor at h
  split_ifs at h with hf
  haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF f →+* E, ι = nfHom f (ρ (kNode n c)) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk f [0, 1]) = ρ (kNode n c) := by rw [hιdef]; exact nfHom_gen f _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv f _ hroot hκ' r
  letI : Differential (NFC.NF f) := ⟨0⟩
  have hinj : ∀ P : (NFC.NF f)[X], eval₂ ι x P = 0 → P = 0 :=
    fun P hP ↦ Tower.transc_x (R := NFC.NF f) (fun _ ↦ rfl) ι hιc x hx P hP
  cases sh with
  | one isA u =>
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    simp only at h
    split_ifs at h with hchk
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨hok, hrc⟩, hη0⟩ := hchk
    have hsub' : ∀ s ∈ e.nodes, s ∈ [kNode n c, primNode isA u] := hsub
    have hm : primNode isA u ∈ e.nodes := hmem _ (List.mem_singleton.mpr rfl)
    have htd := etaK_deriv f (kNode n c) x ρ hx ι hιc hιg hinj isA u w _ hw hok e hR hm
    have key := Tower.decidePrim_spec (R := NFC.NF f) (L := E) (fun _ ↦ rfl) _ _ _ hrc hη0 ι x
      (ρ (primNode isA u)) hιc hx htd (genK1 hC x ρ e _ _ hsub' hκ' hG)
      (fun _ ↦ NFC.mk f [0, 1]) t
    have hv : t.ev (Tower.envE ι x (ρ (primNode isA u)) fun _ ↦ NFC.mk f [0, 1]) =
        UE.val x ρ e :=
      toMEnn_val x ρ (primNode isA u) (kNode n c) _ rfl rfl hιg e t ht
    rw [hv] at key
    exact key.symm
  | two isA₁ u₁ isA₂ u₂ =>
    obtain ⟨w₁, hw₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w₂, hw₂, h⟩ := Option.bind_eq_some_iff.mp h
    simp only at h
    split_ifs at h with hchk
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hok₁, hok₂⟩, hcert⟩ := hchk
    have hsub' : ∀ s ∈ e.nodes, s ∈ [kNode n c, primNode isA₁ u₁, primNode isA₂ u₂] := hsub
    have hm₁ : primNode isA₁ u₁ ∈ e.nodes := hmem _ (List.mem_cons_self ..)
    have hm₂ : primNode isA₂ u₂ ∈ e.nodes :=
      hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaK_deriv f (kNode n c) x ρ hx ι hιc hιg hinj isA₁ u₁ w₁ _ hw₁ hok₁ e hR hm₁
    have ht₂ := etaK_deriv f (kNode n c) x ρ hx ι hιc hιg hinj isA₂ u₂ w₂ _ hw₂ hok₂ e hR hm₂
    have key := Tower.decide3_prim2_spec (R := NFC.NF f) (L := E) (fun _ ↦ rfl) _ _ _ _ _ _
      hcert ι x (ρ (primNode isA₁ u₁)) (ρ (primNode isA₂ u₂)) hιc hx ht₁ ht₂
      (genK2 hC x ρ e _ _ _ hsub' hκ' hG) (fun _ ↦ NFC.mk f [0, 1]) t
    have hv : t.ev (Tower.envEE ι x (ρ (primNode isA₁ u₁)) (ρ (primNode isA₂ u₂))
        fun _ ↦ NFC.mk f [0, 1]) = UE.val x ρ e :=
      toMEkp_val x ρ (kNode n c) _ _ _ rfl rfl rfl hιg e t ht
    rw [hv] at key
    exact key.symm
  | ep isA u arg =>
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    simp only at h
    split_ifs at h with hchk
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hcert⟩ := hchk
    have hsub' : ∀ s ∈ e.nodes, s ∈ [kNode n c, primNode isA u, .exp arg] := hsub
    have hm₁ : primNode isA u ∈ e.nodes := hmem _ (List.mem_cons_self ..)
    have hm₂ : UE.exp arg ∈ e.nodes :=
      hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaK_deriv f (kNode n c) x ρ hx ι hιc hιg hinj isA u w _ hw hok e hR hm₁
    have hτ := hR.2.1 arg hm₂
    have hav := polyK_val x ρ f (kNode n c) ι hιg arg a ha
    have htd : (ρ (.exp arg))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg) := by
      rw [hτ.1, hav, deriv_eval₂_const ι hιc x hx]
    have key := Tower.decide3_expPrim_spec (R := NFC.NF f) (L := E) (fun _ ↦ rfl) _ _ _ a
      hcert ι x (ρ (primNode isA u)) (ρ (.exp arg)) hιc hx ht₁ htd hτ.2
      (genK2 hC x ρ e _ _ _ hsub' hκ' hG) (fun _ ↦ NFC.mk f [0, 1]) t
    have hv : t.ev (Tower.envEE ι x (ρ (primNode isA u)) (ρ (.exp arg))
        fun _ ↦ NFC.mk f [0, 1]) = UE.val x ρ e :=
      toMEkp_val x ρ (kNode n c) _ _ _ rfl rfl rfl hιg e t ht
    rw [hv] at key
    exact key.symm

end Spec

/-- **An algebraic constant `κ = ⁿ√c` beside tower nodes**: the decision for each factor of the
factorisation `kⁿ − c = s ∏ fs`, when the answers agree. -/
def runPK (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (sh : PKShape) (e : UE) :
    Option Bool :=
  if nodesIn e (kNode n c :: sh.nodes) && decide (0 < n) &&
      isZero (CPoly.sub (CPoly.smul s (fs.foldl CPoly.mul [1])) (powSubC n c)) then
    match fs with
    | [] => none
    | f₀ :: fs' =>
      (pkFor f₀ n c sh e).bind fun b ↦
        if fs'.all (fun f ↦ pkFor f n c sh e == some b) then some b else none
  else none

/-- **`runPK` is correct.** -/
theorem runPK_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (sh : PKShape) (e : UE)
    (ans : Bool) (h : runPK fs s n c sh e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runPK at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hN, hn⟩, hprod⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have hκn : ρ (kNode n c) ^ n = (c : E) := hR.1 n (.cst c) (hmem _ (List.mem_cons_self ..))
  have hκ' := kappa_deriv n hn c _ hκn
  obtain ⟨f, hfs, hf0⟩ := kappa_root fs s n hn c hprod _ hκn
  cases fs with
  | nil => cases h
  | cons f₀ fs' =>
    simp only at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hall
    obtain rfl := Option.some.inj h
    have hfb : pkFor f n c sh e = some b := by
      rcases List.mem_cons.mp hfs with rfl | hf'
      · exact hb
      · exact beq_iff_eq.mp (List.all_eq_true.mp hall f hf')
    exact pkFor_spec f n c sh e b hfb hsub (fun s hs ↦ hmem s (List.mem_cons_of_mem _ hs)) hC x ρ
      hx hR hG hκ' hf0

/-! ### The certificate read from the nodes -/

/-- A tower node as a primitive: `(isA, u)`. -/
def pkPrim : UE → Option (Bool × UE)
  | .log u => some (false, u)
  | .atan u => some (true, u)
  | _ => none

/-- The shape and the constant read from the nodes: one root of a rational number and one or two
tower nodes (at least one primitive). -/
def pkFind (e : UE) : Option (ℕ × ℚ × PKShape) :=
  let ns := e.nodes.eraseDups
  match ns.filterMap (fun s ↦ match s with
      | .root n (.cst c) => some (n, c)
      | _ => none) with
  | [(n, c)] =>
    match ns.filter (fun s ↦ !decide (s = kNode n c)) with
    | [t] => (pkPrim t).map fun p ↦ (n, c, .one p.1 p.2)
    | [t₁, t₂] =>
      match pkPrim t₁, pkPrim t₂, t₁, t₂ with
      | some p₁, some p₂, _, _ => some (n, c, .two p₁.1 p₁.2 p₂.1 p₂.2)
      | some p₁, none, _, .exp a => some (n, c, .ep p₁.1 p₁.2 a)
      | none, some p₂, .exp a, _ => some (n, c, .ep p₂.1 p₂.2 a)
      | _, _, _, _ => none
    | _ => none
  | _ => none

/-- **The decision**: the shape read from the nodes, the factorisation of `kⁿ − c` by
`autoK` (its factors certified by `Kron.irredQ` in the run). -/
def pkDecide (e : UE) : Option Bool :=
  (pkFind e).bind fun r ↦
    if 0 < r.1 ∧ r.1 ≤ 12 then runPK (autoK r.1 r.2.1).1 (autoK r.1 r.2.1).2 r.1 r.2.1 r.2.2 e
    else none

/-- **`pkDecide` is correct.** -/
theorem pkDecide_ok : UOK pkDecide := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  unfold pkDecide at h
  obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h
  exact runPK_spec _ _ _ _ _ e ans h hC x ρ hx hR hG

end Uni
