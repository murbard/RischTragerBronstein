import RischTragerBronstein.Mixed.UnifiedPairCore
import RischTragerBronstein.Mixed.ExpSumRde

/-!
# Trees over `x`, `i` and a base node as polynomials in the base: the value of the code

A tree over `x`, `i = root(−1, 2)` and one base node `v` (an exponential or a logarithm) is read
as a polynomial in `v` whose coefficients are polynomials in `x` over `ℚ(i)` — a list of
`CPoly`, the constant term first — or as a quotient of such a polynomial by a polynomial in
`x`. The value of the tree is the value of the code (`rdP_val`, `rdV_val`): the lemma that the
deciders over the bases `ℚ(i)(x)(eˣ)`, `ℚ(i)(x)(log x)` lacked for the coefficients of the terms
and for the exponents of the monomials.

* `Uni.addV`, `Uni.smulV`, `Uni.negV`, `Uni.mulV`, `Uni.evV` (`evV_add`, `evV_mul`, …);
* `Uni.rdP` (`rdP_val`): polynomial trees (the inverse of a rational constant allowed);
* `Uni.rdV` (`rdV_val`): numerators and a denominator in `x` (the inverse of a tree free of the
  base allowed);
* `Uni.dVx` (`evV_dVx`): the derivative for the base `v′ = p′(x) v`;
* `Uni.lcomb` (`hsum_lcomb`, `getD_lcomb`): `a l + b m` for two lists of coefficients;
* `Uni.coef_lin_zero`: `U(x) + K W(x) = 0` with `K` a constant gives `Uₖ + K Wₖ = 0`;
* `Uni.qcV` (`qcV_lin`): the exponent `∑ cⱼ aⱼ` of a monomial as a polynomial in the base, read
  from the arguments of the nodes; `Uni.qOfV` (`qOfV_val`): its polynomial in `x` when it is free
  of the base; `Uni.zeroC` (`zeroC_val`): a coefficient whose numerators vanish.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

section V

variable {R : Type*} [Field R] [DecidableEq R]

/-- The sum of two polynomials in the base. -/
def addV : List (CPoly R) → List (CPoly R) → List (CPoly R)
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => CPoly.add a b :: addV l m

/-- The product by a polynomial in `x`. -/
def smulV (c : CPoly R) (l : List (CPoly R)) : List (CPoly R) := l.map (CPoly.mul c)

/-- The opposite. -/
def negV (l : List (CPoly R)) : List (CPoly R) := l.map CPoly.neg

/-- The product of two polynomials in the base. -/
def mulV : List (CPoly R) → List (CPoly R) → List (CPoly R)
  | [], _ => []
  | a :: l, m => addV (smulV a m) ([] :: mulV l m)

/-- The derivative for the base `v′ = p′ v`: `(vᵏ ∑ qⱼ vʲ)′ = vᵏ ∑ (qⱼ′ + (k + j) p′ qⱼ) vʲ`. -/
def dVx (p' : CPoly R) : ℕ → List (CPoly R) → List (CPoly R)
  | _, [] => []
  | k, q :: l =>
    CPoly.add (CPoly.deriv q) (CPoly.smul (k : R) (CPoly.mul p' q)) :: dVx p' (k + 1) l

variable {E : Type*} [Field E]

/-- The value of a polynomial in the base. -/
noncomputable def evV (ι : R →+* E) (x v : E) (l : List (CPoly R)) : E :=
  Differential.XB.hsum v (l.map fun q ↦ eval₂ ι x (toPoly q))

lemma evV_nil (ι : R →+* E) (x v : E) : evV ι x v [] = 0 := rfl

lemma evV_cons (ι : R →+* E) (x v : E) (q : CPoly R) (l : List (CPoly R)) :
    evV ι x v (q :: l) = eval₂ ι x (toPoly q) + v * evV ι x v l := rfl

lemma evV_add (ι : R →+* E) (x v : E) : ∀ l m : List (CPoly R),
    evV ι x v (addV l m) = evV ι x v l + evV ι x v m
  | [], m => by simp [addV, evV_nil]
  | a :: l, [] => by simp [addV, evV_nil]
  | a :: l, b :: m => by
    rw [addV, evV_cons, evV_cons, evV_cons, evV_add ι x v l m, toPoly_add, eval₂_add]
    ring

lemma evV_smul (ι : R →+* E) (x v : E) (c : CPoly R) : ∀ l : List (CPoly R),
    evV ι x v (smulV c l) = eval₂ ι x (toPoly c) * evV ι x v l
  | [] => by simp [smulV, evV_nil]
  | a :: l => by
    have ih := evV_smul ι x v c l
    simp only [smulV, List.map_cons, evV_cons] at ih ⊢
    rw [ih, toPoly_mul, eval₂_mul]
    ring

lemma evV_neg (ι : R →+* E) (x v : E) : ∀ l : List (CPoly R),
    evV ι x v (negV l) = -evV ι x v l
  | [] => by simp [negV, evV_nil]
  | a :: l => by
    have ih := evV_neg ι x v l
    simp only [negV, List.map_cons, evV_cons] at ih ⊢
    rw [ih, toPoly_neg, eval₂_neg]
    ring

lemma evV_mul (ι : R →+* E) (x v : E) : ∀ l m : List (CPoly R),
    evV ι x v (mulV l m) = evV ι x v l * evV ι x v m
  | [], m => by simp [mulV, evV_nil]
  | a :: l, m => by
    rw [mulV, evV_add, evV_smul, evV_cons, evV_cons, evV_mul ι x v l m]
    simp only [toPoly_nil, eval₂_zero]
    ring

lemma evV_map {E' : Type*} [Field E'] (ψ : E →+* E') (ι : R →+* E) (x v : E) :
    ∀ l : List (CPoly R), ψ (evV ι x v l) = evV (ψ.comp ι) (ψ x) (ψ v) l
  | [] => by simp [evV_nil]
  | a :: l => by
    rw [evV_cons, evV_cons, map_add, map_mul, evV_map ψ ι x v l, Polynomial.hom_eval₂]

lemma getD_map_ev (ι : R →+* E) (x : E) (l : List (CPoly R)) (k : ℕ) :
    (l.map fun q ↦ eval₂ ι x (toPoly q)).getD k 0 = eval₂ ι x (toPoly (l.getD k [])) := by
  rcases Nat.lt_or_ge k l.length with hk | hk
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk,
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using hk), List.getD_eq_default _ _ hk]
    simp

end V

section D

variable {R : Type*} [Field R] [DecidableEq R] {E : Type*} [Field E] [Differential E]

lemma evV_dVx (ι : R →+* E) (hι : ∀ r, (ι r)′ = 0) (x v : E) (hx : x′ = 1) (p' : CPoly R)
    (hv : v′ = eval₂ ι x (toPoly p') * v) : ∀ (l : List (CPoly R)) (k : ℕ),
    (v ^ k * evV ι x v l)′ = v ^ k * evV ι x v (dVx p' k l)
  | [], k => by simp [dVx, evV_nil]
  | q :: l, k => by
    have ih := evV_dVx ι hι x v hx p' hv l (k + 1)
    have h1 : v ^ k * evV ι x v (q :: l) =
        v ^ k * eval₂ ι x (toPoly q) + v ^ (k + 1) * evV ι x v l := by
      rw [evV_cons]
      ring
    rw [h1, map_add, ih, Derivation.leibniz, Derivation.leibniz_pow, hv,
      deriv_eval₂_const ι hι x hx, dVx, evV_cons, toPoly_add, toPoly_deriv, toPoly_smul,
      toPoly_mul, eval₂_add, eval₂_mul, eval₂_C, eval₂_mul, map_natCast]
    simp only [smul_eq_mul, nsmul_eq_mul]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring

end D

/-! ### Two lists of coefficients -/

section L

variable {E : Type*} [Field E]

/-- `a l + b m`, coefficient by coefficient. -/
def lcomb (a b : E) (l m : List E) : List E :=
  (List.range (max l.length m.length)).map fun k ↦ a * l.getD k 0 + b * m.getD k 0

lemma length_lcomb (a b : E) (l m : List E) :
    (lcomb a b l m).length = max l.length m.length := by
  simp [lcomb]

lemma getD_lcomb (a b : E) (l m : List E) (k : ℕ) :
    (lcomb a b l m).getD k 0 = a * l.getD k 0 + b * m.getD k 0 := by
  rcases Nat.lt_or_ge k (max l.length m.length) with hk | hk
  · rw [List.getD_eq_getElem _ _ (by rw [length_lcomb]; exact hk)]
    simp [lcomb]
  · rw [List.getD_eq_default _ _ (by rw [length_lcomb]; exact hk),
      List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    simp

lemma hsum_sum (v : E) : ∀ (l : List E) (N : ℕ), l.length ≤ N →
    Differential.XB.hsum v l = ∑ k ∈ Finset.range N, l.getD k 0 * v ^ k
  | [], N, _ => by simp [Differential.XB.hsum]
  | c :: l, 0, h => by simp at h
  | c :: l, N + 1, h => by
    rw [Finset.sum_range_succ', Differential.XB.hsum,
      hsum_sum v l N (by simpa using h), Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
    ring

lemma hsum_lcomb (v a b : E) (l m : List E) :
    Differential.XB.hsum v (lcomb a b l m) =
      a * Differential.XB.hsum v l + b * Differential.XB.hsum v m := by
  rw [hsum_sum v _ _ (le_of_eq (length_lcomb a b l m)),
    hsum_sum v l _ (le_max_left _ _), hsum_sum v m _ (le_max_right _ _), Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [getD_lcomb]
  ring

lemma mem_lcomb {S : Type*} [SetLike S E] [SubringClass S E] (M : S) (a b : E) (ha : a ∈ M)
    (hb : b ∈ M) (l m : List E) (hl : ∀ c ∈ l, c ∈ M) (hm : ∀ c ∈ m, c ∈ M) :
    ∀ c ∈ lcomb a b l m, c ∈ M := by
  have hg : ∀ (l : List E), (∀ c ∈ l, c ∈ M) → ∀ k : ℕ, l.getD k 0 ∈ M := fun l hl k ↦ by
    rcases Nat.lt_or_ge k l.length with hk | hk
    · rw [List.getD_eq_getElem _ _ hk]
      exact hl _ (List.getElem_mem hk)
    · rw [List.getD_eq_default _ _ hk]
      exact zero_mem _
  intro c hc
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
  exact add_mem (mul_mem ha (hg l hl k)) (mul_mem hb (hg m hm k))

end L

section C

variable {R : Type*} [Field R] {E : Type} [Field E] [Differential E] [CharZero E]

/-- `U(x) + K W(x) = 0` with `K` a constant: coefficient by coefficient. -/
lemma coef_lin_zero (ι : R →+* E) (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1) (K : E)
    (hK : K′ = 0) (U W : R[X]) (h : eval₂ ι x U + K * eval₂ ι x W = 0) (i : ℕ) :
    ι (U.coeff i) + K * ι (W.coeff i) = 0 := by
  letI := Differential.constDiff (E := E)
  haveI := Differential.constDA (E := E)
  obtain ⟨ιc, hιc⟩ : ∃ ιc : R →+* constants E, ∀ r, ((ιc r : constants E) : E) = ι r :=
    ⟨ι.codRestrict (constants E) hι, fun _ ↦ rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc : constants E, (Kc : E) = K := ⟨⟨K, hK⟩, rfl⟩
  have hcomp : (algebraMap (constants E) E).comp ιc = ι := RingHom.ext fun r ↦ hιc r
  have h1 : eval₂ (algebraMap (constants E) E) x (U.map ιc + C Kc * W.map ιc) = 0 := by
    rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_map, eval₂_map, hcomp]
    change _ + (Kc : E) * _ = 0
    rw [hKc]
    exact h
  have h2 := eval₂_x_inj (algebraMap (constants E) E) (fun r : constants E ↦ r.2) x hx _ h1
  have h3 := congrArg (fun P : (constants E)[X] ↦ ((P.coeff i : constants E) : E)) h2
  simp only [coeff_add, coeff_C_mul, coeff_map, coeff_zero] at h3
  rw [← hιc, ← hιc, ← hKc]
  exact h3

end C

/-! ### The readings -/

section Rd

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- A polynomial tree over `x`, `i` and the base node: the polynomial in the base. -/
def rdP (base : UE) : UE → Option (List (CPoly (NFC.NF f)))
  | .x => some [[0, 1]]
  | .cst q => some [[((q : ℚ) : NFC.NF f)]]
  | .add a b => (rdP base a).bind fun u ↦ (rdP base b).map fun w ↦ addV u w
  | .mul a b => (rdP base a).bind fun u ↦ (rdP base b).map fun w ↦ mulV u w
  | .neg a => (rdP base a).map negV
  | .inv a =>
    match a with
    | .cst q => some [[((q⁻¹ : ℚ) : NFC.NF f)]]
    | _ => none
  | .root n a => if UE.root n a = UT.kap then some [[NFC.mk f [0, 1]]] else none
  | .exp a => if UE.exp a = base then some [[], [1]] else none
  | .log a => if UE.log a = base then some [[], [1]] else none
  | .atan _ => none

/-- A tree over `x`, `i` and the base node: numerators (a polynomial in the base) and a
denominator in `x`. -/
def rdV (base : UE) : UE → Option (List (CPoly (NFC.NF f)) × CPoly (NFC.NF f))
  | .x => some ([[0, 1]], [1])
  | .cst q => some ([[((q : ℚ) : NFC.NF f)]], [1])
  | .add a b => (rdV base a).bind fun u ↦ (rdV base b).map fun w ↦
      (addV (smulV w.2 u.1) (smulV u.2 w.1), CPoly.mul u.2 w.2)
  | .mul a b => (rdV base a).bind fun u ↦ (rdV base b).map fun w ↦
      (mulV u.1 w.1, CPoly.mul u.2 w.2)
  | .neg a => (rdV base a).map fun u ↦ (negV u.1, u.2)
  | .inv a => (rdV base a).bind fun u ↦
      match u.1 with
      | [n0] => if isZero n0 then none else some ([u.2], n0)
      | _ => none
  | .root n a => if UE.root n a = UT.kap then some ([[NFC.mk f [0, 1]]], [1]) else none
  | .exp a => if UE.exp a = base then some ([[], [1]], [1]) else none
  | .log a => if UE.log a = base then some ([[], [1]], [1]) else none
  | .atan _ => none

variable {E : Type*} [Field E]

lemma rdP_val (x : E) (ρ : UE → E) (base : UE) (ι : NFC.NF f →+* E)
    (hι : ι (NFC.mk f [0, 1]) = ρ UT.kap) :
    ∀ (e : UE) (l : List (CPoly (NFC.NF f))), rdP f base e = some l →
      UE.val x ρ e = evV ι x (ρ base) l
  | .x, l, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val, evV, Differential.XB.hsum, CPoly.toPoly]
  | .cst q, l, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val, evV, Differential.XB.hsum, CPoly.toPoly]
  | .add a b, l, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, rdP_val x ρ base ι hι a u hu, rdP_val x ρ base ι hι b w hw, evV_add]
  | .mul a b, l, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, rdP_val x ρ base ι hι a u hu, rdP_val x ρ base ι hι b w hw, evV_mul]
  | .neg a, l, h => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, rdP_val x ρ base ι hι a u hu, evV_neg]
  | .inv a, l, h => by
    cases a with
    | cst q =>
      obtain rfl := Option.some.inj h
      simp [UE.val, evV, Differential.XB.hsum, CPoly.toPoly]
    | _ => simp [rdP] at h
  | .root n a, l, h => by
    unfold rdP at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    rw [UE.val, hr, ← hι]
    simp [evV, Differential.XB.hsum, CPoly.toPoly]
  | .exp a, l, h => by
    unfold rdP at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    rw [UE.val, hr]
    simp [evV, Differential.XB.hsum, CPoly.toPoly]
  | .log a, l, h => by
    unfold rdP at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    rw [UE.val, hr]
    simp [evV, Differential.XB.hsum, CPoly.toPoly]
  | .atan _, l, h => by cases h

lemma rdV_val (x : E) (ρ : UE → E) (base : UE) (ι : NFC.NF f →+* E)
    (hι : ι (NFC.mk f [0, 1]) = ρ UT.kap)
    (hinj : ∀ P : (NFC.NF f)[X], eval₂ ι x P = 0 → P = 0) :
    ∀ (e : UE) (w : List (CPoly (NFC.NF f)) × CPoly (NFC.NF f)), rdV f base e = some w →
      toPoly w.2 ≠ 0 ∧ UE.val x ρ e = evV ι x (ρ base) w.1 / eval₂ ι x (toPoly w.2)
  | .x, w, h => by
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    simp [UE.val, evV, Differential.XB.hsum, CPoly.toPoly]
  | .cst q, w, h => by
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    simp [UE.val, evV, Differential.XB.hsum, CPoly.toPoly]
  | .add a b, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hu0, hua⟩ := rdV_val x ρ base ι hι hinj a u hu
    obtain ⟨hv0, hvb⟩ := rdV_val x ρ base ι hι hinj b v hv
    have hu1 : eval₂ ι x (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ ι x (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [UE.val, hua, hvb, evV_add, evV_smul, evV_smul, toPoly_mul, eval₂_mul]
    field_simp
  | .mul a b, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hu0, hua⟩ := rdV_val x ρ base ι hι hinj a u hu
    obtain ⟨hv0, hvb⟩ := rdV_val x ρ base ι hι hinj b v hv
    have hu1 : eval₂ ι x (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ ι x (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [UE.val, hua, hvb, evV_mul, toPoly_mul, eval₂_mul]
    field_simp
  | .neg a, w, h => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hu0, hua⟩ := rdV_val x ρ base ι hι hinj a u hu
    refine ⟨hu0, ?_⟩
    rw [UE.val, hua, evV_neg, neg_div]
  | .inv a, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hu0, hua⟩ := rdV_val x ρ base ι hι hinj a u hu
    split at h
    · rename_i n0 hn0
      split_ifs at h with hz
      obtain rfl := Option.some.inj h
      have hn : toPoly n0 ≠ 0 := fun h0 ↦ hz ((CPoly.isZero_iff _).mpr h0)
      refine ⟨hn, ?_⟩
      rw [UE.val, hua, hn0]
      simp only [evV_cons, evV_nil, mul_zero, add_zero]
      rw [inv_div]
    · cases h
  | .root n a, w, h => by
    unfold rdV at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    rw [UE.val, hr, ← hι]
    simp [evV, Differential.XB.hsum, CPoly.toPoly]
  | .exp a, w, h => by
    unfold rdV at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    rw [UE.val, hr]
    simp [evV, Differential.XB.hsum, CPoly.toPoly]
  | .log a, w, h => by
    unfold rdV at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    rw [UE.val, hr]
    simp [evV, Differential.XB.hsum, CPoly.toPoly]
  | .atan _, w, h => by cases h

end Rd

/-! ### The exponent of a monomial -/

section Q

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- `∑ cⱼ aⱼ` for the arguments `aⱼ` of the nodes: a polynomial in the base. -/
def qcV (base : UE) : List UE → List ℤ → Option (List (CPoly (NFC.NF f)))
  | N :: ns, k :: c => (expArg N).bind fun a ↦ (rdP f base a).bind fun q ↦
      (qcV base ns c).map fun Q ↦ addV (smulV [((k : ℤ) : NFC.NF f)] q) Q
  | _, _ => some []

lemma qcV_lin {E : Type} [Field E] [Differential E] [CharZero E] (x : E) (ρ : UE → E)
    (base : UE) (ι : NFC.NF f →+* E) (hι : ι (NFC.mk f [0, 1]) = ρ UT.kap) :
    ∀ (ns : List UE) (c : List ℤ) (Q : List (CPoly (NFC.NF f))), qcV f base ns c = some Q →
      Differential.lin (gsOf x ρ ns) c = (evV ι x (ρ base) Q)′
  | [], c, Q, h => by
    have h1 : Q = [] := by
      simp only [qcV] at h
      exact (Option.some.inj h).symm
    rw [h1, evV_nil]
    simp [gsOf]
  | N :: ns, [], Q, h => by
    have h1 : Q = [] := by
      simp only [qcV] at h
      exact (Option.some.inj h).symm
    rw [h1, evV_nil]
    simp [gsOf, Differential.lin]
  | N :: ns, k :: c, Q, h => by
    rw [qcV] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Q', hQ', rfl⟩ := Option.map_eq_some_iff.mp h
    have ih := qcV_lin x ρ base ι hι ns c Q' hQ'
    have hk : ((((k : ℤ) : ℚ) : E))′ = 0 := Differential.deriv_ratCast_L _
    have h1 : eval₂ ι x (toPoly [((k : ℤ) : NFC.NF f)]) = (((k : ℤ) : ℚ) : E) := by
      rw [toPoly_cons, toPoly_nil, mul_zero, add_zero, eval₂_C, map_intCast, Rat.cast_intCast]
    rw [evV_add, evV_smul, map_add, Derivation.leibniz, ← rdP_val f x ρ base ι hι a q hq, ← ih,
      h1, hk]
    simp only [gsOf, List.map_cons, Differential.lin_cons, ha, smul_eq_mul, mul_zero, add_zero]
    push_cast
    rfl

/-- A polynomial in the base that is free of the base: its coefficient of degree `0`. -/
def qOfV {R : Type*} [Field R] [DecidableEq R] (Q : List (CPoly R)) : Option (CPoly R) :=
  match Q with
  | [] => some []
  | q :: l => if l.all isZero then some q else none

lemma evV_zero {R : Type*} [Field R] [DecidableEq R] {E : Type*} [Field E] (ι : R →+* E)
    (x v : E) : ∀ l : List (CPoly R), l.all isZero = true → evV ι x v l = 0
  | [], _ => rfl
  | q :: l, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [evV_cons, (CPoly.isZero_iff q).mp h.1, evV_zero ι x v l h.2]
    simp

lemma qOfV_val {R : Type*} [Field R] [DecidableEq R] {E : Type*} [Field E] (ι : R →+* E)
    (x v : E) (Q : List (CPoly R)) (q : CPoly R) (h : qOfV Q = some q) :
    evV ι x v Q = eval₂ ι x (toPoly q) := by
  unfold qOfV at h
  split at h
  · obtain rfl := Option.some.inj h
    simp [evV_nil]
  · rename_i q' l
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    rw [evV_cons, evV_zero ι x v l hz, mul_zero, add_zero]

/-- The coefficient vanishes: its numerators are zero. -/
def zeroC (base : UE) (c : UE) : Option Bool :=
  (rdV f base c).bind fun us ↦ if us.1.all isZero then some true else none

lemma zeroC_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (base : UE) (ι : NFC.NF f →+* E)
    (hι : ι (NFC.mk f [0, 1]) = ρ UT.kap)
    (hinj : ∀ P : (NFC.NF f)[X], eval₂ ι x P = 0 → P = 0) (c : UE) (b : Bool)
    (h : zeroC f base c = some b) : b = true ∧ UE.val x ρ c = 0 := by
  unfold zeroC at h
  obtain ⟨us, hus, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hz
  obtain rfl := Option.some.inj h
  obtain ⟨-, hv⟩ := rdV_val f x ρ base ι hι hinj c us hus
  exact ⟨rfl, by rw [hv, evV_zero ι x _ _ hz, zero_div]⟩

end Q

end Uni
