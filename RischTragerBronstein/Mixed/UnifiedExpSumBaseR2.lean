import RischTragerBronstein.Mixed.UnifiedExpSumBaseR

/-!
# Sums of exponentials over `ℚ(i)(x)(v)` with real exponentials of `ℚ[x, v]` beside the base

`exp(x eˣ) cos(eˣ)`: beside the base `v = exp(a₁)`, `a₁ ∈ ℚ[x]`, and the exponentials `exp(i r)`,
`r ∈ ℚ[x, v]`, a **real exponential** `exp r` whose exponent `r ∈ ℚ[x, v]` has the base
(`UnifiedExpSumBaseR` admits `r ∈ ℚ[x]` only).

The condition `hspan` of the splitting theorem over the base (no integer combination of the
characters is a nonzero multiple of `a₁′`) is proved by a **linear functional** `φ` on the
coefficients of the non-constant monomials `xᵃ vʲ` (the coefficient of `x⁰ v⁰` is `0`),
vanishing on the exponents `r` of the real exponentials and not on `a₁` (Gram–Schmidt, not
trusted; `phiOK2` checks it). A combination of the characters is `W(x, v)′ + i s` with `φ(W) = 0`
(`lin_kappaR2`); `W′ + i s = n a₁′` gives `W′ = n a₁′` (`kappa_span`), so `n a₁ − W` has a constant
value, and **`ker2`**: a polynomial `Q ∈ ℚ[x][v]` whose value has derivative `0` has `Qⱼ = 0` for
`j ≥ 1` (`Qⱼ′ + j a₁′ Qⱼ = 0` and the degrees, `deriv_add_ne`) and `Q₀′ = 0` (`x`, `v`
algebraically independent: `ev2_inj`, through `T2`). So `n φ(a₁) = φ(W) = 0`, `n = 0`.

* `Uni.rd2` (`rd2_val`): the polynomial in the base of an expression in `x`, `v`, rational
  constants;
* `Uni.xbForR2`, **`Uni.xbForR2_spec`**: `xbForR` with these real exponentials (the proof of
  `xbForR_spec`, only the generator data `hgsB` and `hspan` changed);
* `Uni.xbDecideR2` (`xbDecideR2_ok`): each exponential of a rational polynomial as the base, when
  a real exponential has the base in its exponent (`hasRealV`);
* **`Uni.tDecideXBR2`** (`tDecideXBR2_spec`, `tDecideXBR2_tok`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### Polynomials in `x` and the base with rational coefficients -/

/-- A tree in `x`, rational constants and the base: its polynomial in the base, coefficients in
`ℚ[x]`. -/
def rd2 (base : UE) : UE → Option (List (CPoly ℚ))
  | .x => some [[0, 1]]
  | .cst q => some [[q]]
  | .add a b => (rd2 base a).bind fun u ↦ (rd2 base b).map fun w ↦ addV u w
  | .mul a b => (rd2 base a).bind fun u ↦ (rd2 base b).map fun w ↦ mulV u w
  | .neg a => (rd2 base a).map negV
  | .inv a =>
    match a with
    | .cst q => some [[q⁻¹]]
    | _ => none
  | .exp a => if UE.exp a = base then some [[], [1]] else none
  | _ => none

/-- `∑ φ_{j,a} c_{j,a}`, the coefficient of `xᵃ vʲ` of `W`. -/
def dot2 (φ : List (List ℚ)) (W : List (CPoly ℚ)) : ℚ :=
  ∑ j ∈ Finset.range φ.length, ∑ a ∈ Finset.range (φ.getD j []).length,
    (φ.getD j []).getD a 0 * (W.getD j []).getD a 0

/-- A real exponential `exp r`, `r ∈ ℚ[x, v]`. -/
def gateR2 (base : UE) : UE → Bool
  | .exp r => kfreeP base r && (rd2 base r).isSome
  | _ => false

/-- The polynomials of the real exponentials among the nodes. -/
def realPolys2 (base : UE) (ns : List UE) : List (List (CPoly ℚ)) :=
  ns.filterMap fun N ↦ match N with
    | .exp r => rd2 base r
    | _ => none

/-- The flat vector of the coefficients, the constant one left out. -/
def flat2 (J A : ℕ) (W : List (CPoly ℚ)) : List ℚ :=
  (List.range (J * A)).map fun k ↦
    if k = 0 then 0 else (W.getD (k / A) []).getD (k % A) 0

/-- Back to a matrix. -/
def unflat2 (J A : ℕ) (u : List ℚ) : List (List ℚ) :=
  (List.range J).map fun j ↦ (List.range A).map fun a ↦
    if j = 0 ∧ a = 0 then 0 else u.getD (j * A + a) 0

/-- **The functional** (not trusted): the part of `a₁` orthogonal to the exponents, on the
coefficients of the non-constant monomials `xᵃ vʲ`. -/
def findPhi2 (pa : CPoly ℚ) (rs : List (List (CPoly ℚ))) : List (List ℚ) :=
  let J := ([pa] :: rs).foldl (fun k W ↦ max k W.length) 0
  let A := ([pa] :: rs).foldl (fun k W ↦ W.foldl (fun k' q ↦ max k' q.length) k) 1
  unflat2 J A ((gsOrthQ (rs.map (flat2 J A)) []).foldl projOut (flat2 J A [pa]))

/-- **The check of the functional.** -/
def phiOK2 (a1 : UE) (ns : List UE) : Bool :=
  match polyOfQ a1 with
  | some pa =>
    let φ := findPhi2 pa (realPolys2 (.exp a1) ns)
    (realPolys2 (.exp a1) ns).all (fun r ↦ dot2 φ r == 0) && dot2 φ [pa] != 0 &&
      ((φ.getD 0 []).getD 0 0 == 0)
  | none => false


/-! ### The functional on `ℚ[x, v]` -/

section Lem

variable {E : Type*} [Field E] [CharZero E]

lemma rd2_val (x : E) (ρ : UE → E) (base : UE) :
    ∀ (e : UE) (l : List (CPoly ℚ)), rd2 base e = some l →
      UE.val x ρ e = evV (algebraMap ℚ E) x (ρ base) l
  | .x, l, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val, evV, Differential.XB.hsum, CPoly.toPoly]
  | .cst q, l, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val, evV, Differential.XB.hsum, CPoly.toPoly]
  | .add a b, l, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, rd2_val x ρ base a u hu, rd2_val x ρ base b w hw, evV_add]
  | .mul a b, l, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, rd2_val x ρ base a u hu, rd2_val x ρ base b w hw, evV_mul]
  | .neg a, l, h => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, rd2_val x ρ base a u hu, evV_neg]
  | .inv a, l, h => by
    cases a with
    | cst q =>
      obtain rfl := Option.some.inj h
      simp [UE.val, evV, Differential.XB.hsum, CPoly.toPoly]
    | _ => simp [rd2] at h
  | .exp a, l, h => by
    unfold rd2 at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    rw [UE.val, hr]
    simp [evV, Differential.XB.hsum, CPoly.toPoly]
  | .root _ _, l, h => by simp [rd2] at h
  | .log _, l, h => by simp [rd2] at h
  | .atan _, l, h => by simp [rd2] at h

/-- The polynomial of a list of coefficients. -/
noncomputable def T2 : List (CPoly ℚ) → ℚ[X][X]
  | [] => 0
  | q :: l => C (toPoly q) + X * T2 l

lemma evV_T2 (x v : E) : ∀ l : List (CPoly ℚ),
    evV (algebraMap ℚ E) x v l = eval₂ ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v (T2 l)
  | [] => by simp [evV_nil, T2]
  | q :: l => by
    rw [evV_cons, T2, eval₂_add, eval₂_C, eval₂_mul, eval₂_X, evV_T2 x v l]
    simp [aeval_def]

lemma T2_coeff : ∀ (l : List (CPoly ℚ)) (j : ℕ), (T2 l).coeff j = toPoly (l.getD j [])
  | [], j => by simp [T2]
  | q :: l, 0 => by simp [T2]
  | q :: l, j + 1 => by simp [T2, T2_coeff l j]

lemma evV_inj2 (x v : E)
    (hinj : ∀ P : ℚ[X][X], eval₂ ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v P = 0 → P = 0)
    (l : List (CPoly ℚ)) (h : evV (algebraMap ℚ E) x v l = 0) :
    ∀ j, toPoly (l.getD j []) = 0 := fun j ↦ by
  rw [← T2_coeff, hinj (T2 l) (by rw [← evV_T2]; exact h), coeff_zero]

lemma dVx_getD (p' : CPoly ℚ) : ∀ (l : List (CPoly ℚ)) (k j : ℕ),
    toPoly ((dVx p' k l).getD j []) = derivative (toPoly (l.getD j [])) +
      C ((k + j : ℕ) : ℚ) * (toPoly p' * toPoly (l.getD j []))
  | [], k, j => by simp [dVx]
  | q :: l, k, 0 => by simp [dVx]
  | q :: l, k, j + 1 => by
    simp only [dVx, List.getD_cons_succ]
    rw [dVx_getD p' l (k + 1) j]
    congr 3
    push_cast
    ring

lemma deriv_add_ne (P A : ℚ[X]) (c : ℚ) (hP : P ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0) :
    derivative P + C c * (A * P) ≠ 0 := by
  intro h
  have h1 : C c * (A * P) = -derivative P := by linear_combination h
  have hne : C c * (A * P) ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) (mul_ne_zero hA hP)
  have hdeg : (C c * (A * P)).natDegree = A.natDegree + P.natDegree := by
    rw [natDegree_C_mul hc, natDegree_mul hA hP]
  by_cases h0 : P.natDegree = 0
  · rw [derivative_of_natDegree_zero h0, neg_zero] at h1
    exact hne h1
  · have h2 := natDegree_derivative_lt h0
    rw [h1, natDegree_neg] at hdeg
    omega

lemma addV_getD : ∀ (A B : List (CPoly ℚ)) (j : ℕ),
    toPoly ((addV A B).getD j []) = toPoly (A.getD j []) + toPoly (B.getD j [])
  | [], B, j => by simp [addV]
  | a :: l, [], j => by simp [addV]
  | a :: l, b :: m, 0 => by simp [addV]
  | a :: l, b :: m, j + 1 => by
    simp only [addV, List.getD_cons_succ]
    exact addV_getD l m j

lemma smulV_getD (c : CPoly ℚ) : ∀ (A : List (CPoly ℚ)) (j : ℕ),
    toPoly ((smulV c A).getD j []) = toPoly c * toPoly (A.getD j [])
  | [], j => by simp [smulV]
  | a :: l, 0 => by simp [smulV]
  | a :: l, j + 1 => by
    have ih := smulV_getD c l j
    simp only [smulV, List.map_cons, List.getD_cons_succ] at ih ⊢
    exact ih

lemma negV_getD : ∀ (A : List (CPoly ℚ)) (j : ℕ),
    toPoly ((negV A).getD j []) = -toPoly (A.getD j [])
  | [], j => by simp [negV]
  | a :: l, 0 => by simp [negV]
  | a :: l, j + 1 => by
    have ih := negV_getD l j
    simp only [negV, List.map_cons, List.getD_cons_succ] at ih ⊢
    exact ih

lemma dot2_toPoly (φ : List (List ℚ)) (W : List (CPoly ℚ)) :
    dot2 φ W = ∑ j ∈ Finset.range φ.length, ∑ a ∈ Finset.range (φ.getD j []).length,
      (φ.getD j []).getD a 0 * (toPoly (W.getD j [])).coeff a := by
  simp only [dot2, coeff_toPoly]

lemma dot2_nil (φ : List (List ℚ)) : dot2 φ [] = 0 := by
  simp [dot2]

lemma dot2_lin (φ : List (List ℚ)) (a b : ℚ) (W A B : List (CPoly ℚ))
    (h : ∀ j, toPoly (W.getD j []) = C a * toPoly (A.getD j []) + C b * toPoly (B.getD j [])) :
    dot2 φ W = a * dot2 φ A + b * dot2 φ B := by
  simp only [dot2_toPoly, h, coeff_add, coeff_C_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

lemma dot2_addV (φ : List (List ℚ)) (A B : List (CPoly ℚ)) :
    dot2 φ (addV A B) = dot2 φ A + dot2 φ B := by
  rw [dot2_lin φ 1 1 _ A B (fun j ↦ by rw [addV_getD]; simp)]
  ring

lemma dot2_smulV (φ : List (List ℚ)) (k : ℚ) (A : List (CPoly ℚ)) :
    dot2 φ (smulV [k] A) = k * dot2 φ A := by
  rw [dot2_lin φ k 0 _ A A (fun j ↦ by rw [smulV_getD]; simp [CPoly.toPoly])]
  ring

lemma dot2_negV (φ : List (List ℚ)) (A : List (CPoly ℚ)) :
    dot2 φ (negV A) = -dot2 φ A := by
  rw [dot2_lin φ (-1) 0 _ A A (fun j ↦ by rw [negV_getD]; simp)]
  ring

lemma dot2_eq_zero_of (φ : List (List ℚ)) (h00 : (φ.getD 0 []).getD 0 0 = 0)
    (Q : List (CPoly ℚ)) (hj : ∀ j, 1 ≤ j → toPoly (Q.getD j []) = 0)
    (h0 : derivative (toPoly (Q.getD 0 [])) = 0) : dot2 φ Q = 0 := by
  rw [dot2_toPoly]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rcases Nat.eq_zero_or_pos a with rfl | hapos
    · rw [h00, zero_mul]
    · have hc := natDegree_eq_zero_of_derivative_eq_zero h0
      rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · rw [hj j hjpos, coeff_zero, mul_zero]

lemma phiOK2_spec (a1 : UE) (ns : List UE) (h : phiOK2 a1 ns = true) :
    ∃ (pa : CPoly ℚ) (φ : List (List ℚ)), polyOfQ a1 = some pa ∧
      (∀ r ∈ realPolys2 (.exp a1) ns, dot2 φ r = 0) ∧ dot2 φ [pa] ≠ 0 ∧
      (φ.getD 0 []).getD 0 0 = 0 := by
  unfold phiOK2 at h
  split at h
  · next pa hpa =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    exact ⟨pa, _, hpa, h.1.1, h.1.2, h.2⟩
  · cases h

variable [Differential E]

lemma evV_mem_SQ (x v : E) : ∀ W : List (CPoly ℚ),
    evV (algebraMap ℚ E) x v W ∈ SQ ({x, v} : Set E)
  | [] => by rw [evV_nil]; exact zero_mem _
  | q :: l => by
    rw [evV_cons]
    refine add_mem ?_ (mul_mem (Subring.subset_closure (Or.inl (Or.inr rfl))) (evV_mem_SQ x v l))
    rw [← aeval_def]
    exact aeval_mem_SQ x _ (Or.inl rfl) _

/-- **The derivations of `ℚ[x, v]` vanish only on `ℚ`**: `(Q(x, v))′ = 0` gives `Qⱼ = 0` for
`j ≥ 1` (`Qⱼ′ + j a₁′ Qⱼ = 0`, the degrees) and `Q₀′ = 0`. -/
lemma ker2 (x : E) (hx : x′ = 1) (v : E)
    (hinj : ∀ P : ℚ[X][X], eval₂ ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v P = 0 → P = 0)
    (p' : CPoly ℚ) (hp' : toPoly p' ≠ 0) (hv : v′ = eval₂ (algebraMap ℚ E) x (toPoly p') * v)
    (Q : List (CPoly ℚ)) (hQ : (evV (algebraMap ℚ E) x v Q)′ = 0) :
    (∀ j, 1 ≤ j → toPoly (Q.getD j []) = 0) ∧ derivative (toPoly (Q.getD 0 [])) = 0 := by
  have hι : ∀ r : ℚ, (algebraMap ℚ E r)′ = 0 := fun r ↦ by
    rw [eq_ratCast]
    exact Differential.deriv_ratCast_L r
  have h1 := evV_dVx (algebraMap ℚ E) hι x v hx p' hv Q 0
  rw [pow_zero, one_mul, one_mul, hQ] at h1
  have h2 := evV_inj2 x v hinj _ h1.symm
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · by_contra hne
    have h3 := h2 j
    rw [dVx_getD] at h3
    exact deriv_add_ne _ _ _ hne hp' (Nat.cast_ne_zero.mpr (by omega)) h3
  · have h3 := h2 0
    rw [dVx_getD] at h3
    simpa using h3

/-- **A combination of the characters**: `(W(x, v))′ + i s` with `φ(W) = 0`. -/
lemma lin_kappaR2 (S : Subring E) (κ x v : E) (φ : List (List ℚ)) : ∀ (gs : List (E × E)),
    (∀ g ∈ gs, ∃ s ∈ S, ∃ W : List (CPoly ℚ), dot2 φ W = 0 ∧
      g.2 = (evV (algebraMap ℚ E) x v W)′ + κ * s) →
    ∀ c : List ℤ, ∃ s ∈ S, ∃ W : List (CPoly ℚ), dot2 φ W = 0 ∧
      Differential.lin gs c = (evV (algebraMap ℚ E) x v W)′ + κ * s
  | [], _, c => ⟨0, zero_mem _, [], dot2_nil φ, by simp [Differential.lin, evV_nil]⟩
  | g :: gs, _, [] => ⟨0, zero_mem _, [], dot2_nil φ, by simp [Differential.lin, evV_nil]⟩
  | g :: gs, hgs, k :: c => by
    obtain ⟨s₁, hs₁, W₁, hW₁, h₁⟩ := hgs g (List.mem_cons_self ..)
    obtain ⟨s₂, hs₂, W₂, hW₂, h₂⟩ :=
      lin_kappaR2 S κ x v φ gs (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')) c
    refine ⟨(k : E) * s₁ + s₂, add_mem (mul_mem (intCast_mem _ k) hs₁) hs₂,
      addV (smulV [((k : ℤ) : ℚ)] W₁) W₂, ?_, ?_⟩
    · rw [dot2_addV, dot2_smulV, hW₁, hW₂]
      ring
    · have hk : eval₂ (algebraMap ℚ E) x (toPoly [((k : ℤ) : ℚ)]) = (k : E) := by
        rw [toPoly_cons, toPoly_nil, mul_zero, add_zero, eval₂_C, map_intCast]
      rw [Differential.lin_cons, h₁, h₂, evV_add, evV_smul, map_add, Derivation.leibniz, hk,
        Derivation.map_intCast, smul_zero, add_zero, smul_eq_mul]
      ring

end Lem

/-! ### The decider -/

/-- **Sums of exponentials over `ℚ(i)(x)(v)`, the base `v = exp(a1)` given, real exponentials
`exp r`, `r ∈ ℚ[x, v]`, admitted beside the `exp(i r)`**, when the functional exists. -/
def xbForR2 (a1 e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.exp a1) ||
          decide (s ∈ xbNs a1 e)) &&
        decide (UT.kap ∈ e.nodes) && decide (UE.exp a1 ∈ e.nodes) &&
        (xbNs a1 e).all (fun N ↦ gateN (.exp a1) N || gateR2 (.exp a1) N) && kfreeP .x a1 &&
        phiOK2 a1 (xbNs a1 e) then
      (polyK fIae UT.kap a1).bind fun p ↦
        if isZero (CPoly.deriv p) then none
        else
          (argTrees (.exp a1) (xbNs a1 e)).bind fun tAs ↦
            (xparB (.exp a1) (xbNs a1 e) e).bind fun l ↦
              clsAnsB fIae p tAs ((grpX l).map fun s ↦
                (s, decTB2 fIae (.exp a1) p (polysO fIae (xbNs a1 e)) tAs (xbNs a1 e) s))
    else none
  else none

/-- A real exponential whose exponent has the base (`exp(x eˣ)` beside `eˣ`). -/
def hasRealV (a1 : UE) (e : UE) : Bool :=
  (xbNs a1 e).any fun N ↦ match N with
    | .exp r => match rd2 (.exp a1) r with
      | some l => decide (2 ≤ l.length)
      | none => false
    | _ => false

/-- **Each exponential of a rational polynomial in turn as the base**, when some real
exponential has the base in its exponent. -/
def xbDecideR2 (e : UE) : Option Bool :=
  (baseNodes e).findSome? fun N ↦ match N with
    | .exp a1 => if hasRealV a1 e then xbForR2 a1 e else none
    | _ => none

/-- `runTrigN` with `xbDecideR2`, under the gate of `tDecideXB`. -/
def tDecideXBR2 (bs : List UE) (e : UTN) : Option Bool :=
  if xcount (e.read bs) ≤ 256 then runTrigN xbDecideR2 bs e else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the number field `ℚ(i)` as a field of constants, the base, then the terms one by one
/-- **`xbForR2` is correct** (the shape of `uDecideS_spec`; the proof of `xbForR_spec`, the
real exponents in `ℚ[x, v]`). -/
theorem xbForR2_spec (a1 e : UE) (ans : Bool) (h : xbForR2 a1 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xbForR2 at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at hN
  obtain ⟨⟨⟨⟨⟨hnodes0, hκm⟩, hbm⟩, hgate0⟩, hkf⟩, hphi⟩ := hN
  have hκm : UT.kap ∈ e.nodes := of_decide_eq_true hκm
  have hbm : UE.exp a1 ∈ e.nodes := of_decide_eq_true hbm
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hdp
  obtain ⟨tAs, htAs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hlx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ns, hnsdef⟩ : ∃ ns : List UE, ns = xbNs a1 e := ⟨_, rfl⟩
  rw [← hnsdef] at hnodes0 hgate0 htAs hlx h hphi
  obtain ⟨pa, φ, hpa, hφr, hφa, hφ0⟩ := phiOK2_spec a1 ns hphi
  have hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.exp a1 ∨ s ∈ ns := fun s hs ↦ by
    have h1 := List.all_eq_true.mp hnodes0 s hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    tauto
  have hgate : ∀ N ∈ ns, (gateN (.exp a1) N || gateR2 (.exp a1) N) = true := List.all_eq_true.mp hgate0
  have hnsm : ∀ N ∈ ns, N ∈ e.nodes := fun N hN ↦ by
    rw [hnsdef, xbNs] at hN
    have h1 := (List.mem_filter.mp hN).1
    rw [expNodes, List.mem_dedup] at h1
    exact (List.mem_filter.mp h1).1
  -- `i`
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ2 : ρ UT.kap ^ 2 = -1 := by rw [hκn]; push_cast; ring
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]
    push_cast at hκn
    linear_combination hκn
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  -- the base
  obtain ⟨v, hvdef⟩ : ∃ v : E, v = ρ (.exp a1) := ⟨_, rfl⟩
  obtain ⟨hτ₁, hv0'⟩ := hR.2.1 a1 hbm
  have hv0 : v ≠ 0 := by rw [hvdef]; exact hv0'
  have hav := polyK_val x ρ fIae UT.kap ι hιg a1 p hp
  obtain ⟨lv, hlvdef⟩ : ∃ lv : E, lv = eval₂ ι x (derivative (toPoly p)) := ⟨_, rfl⟩
  have hlv' : (UE.val x ρ a1)′ = lv := by
    rw [hlvdef, hav, deriv_eval₂_const ι hιc x hx]
  have hv : v′ = lv * v := by rw [hvdef, hτ₁, hlv']
  have hvι : v′ = eval₂ ι x (derivative (toPoly p)) * v := by rw [hv, hlvdef]
  have hl : lv ∈ Differential.XP.PX x := by
    rw [hlvdef]
    exact eval₂_mem_PX ι hιc x _
  have hl0 : lv ≠ 0 := by
    rw [hlvdef]
    intro h0
    have h1 := eval₂_x_inj ι hιc x hx _ h0
    rw [← toPoly_deriv] at h1
    rw [(CPoly.isZero_iff _).mpr h1] at hdp
    exact hdp rfl
  have hlp : ∃ q ∈ Differential.XP.PX x, q′ = lv :=
    ⟨UE.val x ρ a1, by rw [hav]; exact eval₂_mem_PX ι hιc x _, hlv'⟩
  have inj₁ : ∀ P : (NFC.NF fIae)[X], eval₂ ι x P = 0 → P = 0 := eval₂_x_inj ι hιc x hx
  have inj₂ := exp_inj₂ ι hιc x hx inj₁ v lv hv0 hv hl hl0
  have hinjQ := ev2_inj x hx v lv hv0 hv hl hl0
  -- rational polynomials in `x` and `v`
  have hlvS : lv ∈ SQ ({x, v} : Set E) := by
    have h1 : UE.val x ρ a1 ∈ SQ ({x} : Set E) :=
      kfreeP_mem x ρ .x ({x} : Set E) rfl (fun a ha ↦ by cases ha) a1 hkf
    have h2 := SQ_deriv ({x} : Set E) (fun t ht ↦ by
      rw [Set.mem_singleton_iff.mp ht, hx]
      exact one_mem _) h1
    rw [hlv'] at h2
    exact SQ_mono (by intro t ht; exact Or.inl ht) h2
  have hSd : ∀ z ∈ SQ ({x, v} : Set E), z′ ∈ SQ ({x, v} : Set E) := fun z hz ↦
    SQ_deriv _ (fun t ht ↦ by
      rcases ht with rfl | ht
      · rw [hx]
        exact one_mem _
      · rw [Set.mem_singleton_iff.mp ht, hv]
        exact mul_mem hlvS (Subring.subset_closure (Or.inl (Or.inr rfl)))) hz
  have hS_PXV : ∀ z ∈ SQ ({x, v} : Set E), z ∈ Differential.XB.PXV x v := by
    have hle : SQ ({x, v} : Set E) ≤ Differential.XB.PXV x v := by
      rw [SQ, Subring.closure_le]
      rintro w ((rfl | rfl) | ⟨q, rfl⟩)
      · exact Differential.XB.PX_le_PXV _ _ (Subring.subset_closure (Set.mem_insert _ _))
      · exact Subring.subset_closure (Set.mem_insert _ _)
      · exact Differential.XB.PX_le_PXV _ _ (Subring.subset_closure
          (Set.mem_insert_of_mem _ (Differential.deriv_ratCast_L q)))
    exact fun z hz ↦ hle hz
  have hS_RXV : ∀ z ∈ SQ ({x, v} : Set E), z ∈ Differential.XB.RXV x v := by
    have hle : SQ ({x, v} : Set E) ≤ (Differential.XB.RXV x v).toSubring := by
      rw [SQ, Subring.closure_le]
      rintro w ((rfl | rfl) | ⟨q, rfl⟩)
      · exact Subfield.subset_closure (Set.mem_insert _ _)
      · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact SubfieldClass.ratCast_mem (Differential.XB.RXV x v) q
    exact fun z hz ↦ hle hz
  have hκP : ρ UT.kap ∈ Differential.XB.PXV x v :=
    Differential.XB.PX_le_PXV _ _ (Subring.subset_closure (Set.mem_insert_of_mem _ hκ'))
  have hκR : ρ UT.kap ∈ Differential.XB.RXV x v :=
    Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hκ'))
  -- the generators
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → E, g = Tower.envA ι x v (fun _ ↦ NFC.mk fIae [0, 1]) := ⟨_, rfl⟩
  have hgv : ∀ (a : UE) (t : ME), toMEkp UT.kap (.exp a1) (.exp a1) a = some t →
      t.ev g = UE.val x ρ a := fun a t ht ↦ by
    rw [hgdef, hvdef]
    exact toMEkp_val x ρ UT.kap (.exp a1) (.exp a1) _ rfl rfl rfl hιg a t ht
  have hatm := argTrees_mem (.exp a1) ns tAs htAs
  have hnode : ∀ N ∈ ns, ρ N ≠ 0 ∧ ∃ tq : ME, (ρ N)′ = (tq.ev g)′ * ρ N := fun N hN ↦ by
    obtain ⟨a, t, rfl, ht⟩ := hatm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    exact ⟨h2, t, by rw [hgv a t ht, h1]⟩
  have hns0 : ∀ N ∈ ns, ρ N ≠ 0 := fun N hN ↦ (hnode N hN).1
  obtain ⟨gs, hgsdef⟩ : ∃ gs : List (E × E), gs = gsOf x ρ ns := ⟨_, rfl⟩
  have hgs1 : gs.map Prod.fst = ns.map ρ := by
    rw [hgsdef, gsOf, List.map_map]
    rfl
  have hgslen : gs.length = ns.length := by rw [hgsdef, gsOf, List.length_map]
  have hgsB : ∀ g' ∈ gs, (g'.1 ≠ 0 ∧ g'.1′ = g'.2 * g'.1 ∧ g'.2 ∈ Differential.XB.PXV x v ∧
      ∃ q ∈ Differential.XB.RXV x v, q′ = g'.2) ∧
      ∃ s ∈ SQ ({x, v} : Set E), ∃ W : List (CPoly ℚ), dot2 φ W = 0 ∧
        g'.2 = (evV (algebraMap ℚ E) x v W)′ + ρ UT.kap * s := by
    intro g' hg'
    rw [hgsdef] at hg'
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hg'
    have hgN := hgate N hN
    obtain ⟨a, t, rfl, -⟩ := hatm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    rw [Bool.or_eq_true] at hgN
    rcases hgN with hgN | hgN
    · match a, hgN with
      | .mul k r, hgN =>
        simp only [gateN, Bool.and_eq_true, decide_eq_true_eq] at hgN
        obtain ⟨rfl, hr⟩ := hgN
        have hrS : UE.val x ρ r ∈ SQ ({x, v} : Set E) :=
          kfreeP_mem x ρ (.exp a1) _ (Or.inl rfl) (fun a' ha' ↦ by
            rw [ha', ← hvdef]
            exact Subring.subset_closure (Or.inl (Or.inr rfl))) r hr
        have hval : UE.val x ρ (.mul UT.kap r) = ρ UT.kap * UE.val x ρ r := rfl
        have hd : (UE.val x ρ (.mul UT.kap r))′ = ρ UT.kap * (UE.val x ρ r)′ := by
          rw [hval, Derivation.leibniz, hκ']
          simp
        refine ⟨⟨h2, h1, ?_, UE.val x ρ (.mul UT.kap r), ?_, rfl⟩, (UE.val x ρ r)′, hSd _ hrS,
          [], dot2_nil φ, ?_⟩
        · change (UE.val x ρ (.mul UT.kap r))′ ∈ _
          rw [hd]
          exact mul_mem hκP (hS_PXV _ (hSd _ hrS))
        · rw [hval]
          exact mul_mem hκR (hS_RXV _ hrS)
        · rw [evV_nil, map_zero, zero_add]
          exact hd
    · -- a real exponential `exp r`, `r ∈ ℚ[x, v]`
      simp only [gateR2, Bool.and_eq_true, Option.isSome_iff_exists] at hgN
      obtain ⟨hkr, Q, hQ⟩ := hgN
      have hrS : UE.val x ρ a ∈ SQ ({x, v} : Set E) :=
        kfreeP_mem x ρ (.exp a1) _ (Or.inl rfl) (fun a' ha' ↦ by
          rw [ha', ← hvdef]
          exact Subring.subset_closure (Or.inl (Or.inr rfl))) a hkr
      have hvr : UE.val x ρ a = evV (algebraMap ℚ E) x v Q := by
        rw [hvdef]
        exact rd2_val x ρ (.exp a1) a Q hQ
      refine ⟨⟨h2, h1, hS_PXV _ (hSd _ hrS), UE.val x ρ a, hS_RXV _ hrS, rfl⟩, 0, zero_mem _,
        Q, ?_, ?_⟩
      · exact hφr Q (List.mem_filterMap.mpr ⟨.exp a, hN, hQ⟩)
      · rw [mul_zero, add_zero]
        change (UE.val x ρ a)′ = _
        rw [hvr]
  have hgs2 : ∀ g' ∈ gs, g'.1 ≠ 0 ∧ g'.1′ = g'.2 * g'.1 := fun g' hg' ↦
    ⟨(hgsB g' hg').1.1, (hgsB g' hg').1.2.1⟩
  have hspan : ∀ (c : List ℤ) (n : ℤ), Differential.lin gs c = n * lv → n = 0 := by
    intro c n hcn
    obtain ⟨s, hs, W, hW, hlin⟩ := lin_kappaR2 (SQ ({x, v} : Set E)) (ρ UT.kap) x v φ gs
      (fun g' hg' ↦ (hgsB g' hg').2) c
    rw [hlin] at hcn
    have hWS := evV_mem_SQ x v W
    -- the imaginary part vanishes: `n lv = (evV W)′`
    have hD : (n : E) * lv - (evV (algebraMap ℚ E) x v W)′ = 0 := by
      by_contra hD0
      have hDS : (n : E) * lv - (evV (algebraMap ℚ E) x v W)′ ∈ SQ ({x, v} : Set E) :=
        sub_mem (mul_mem (intCast_mem _ n) hlvS) (hSd _ hWS)
      have h1 := kappa_span x v (ρ UT.kap) hκ2 hinjQ s _ hs hDS hD0 1 (by
        push_cast
        linear_combination hcn)
      exact one_ne_zero h1
    -- `lv` is the derivative of `a₁ ∈ ℚ[x]`
    have hlva : lv = aeval x (derivative (toPoly pa)) := by
      rw [← hlv', polyOfQ_val x ρ a1 pa hpa]
      exact Differential.deriv_aeval_rat x hx _
    have hpa1 : evV (algebraMap ℚ E) x v [pa] = UE.val x ρ a1 := by
      rw [polyOfQ_val x ρ a1 pa hpa, evV_cons, evV_nil, mul_zero, add_zero, ← aeval_def]
      rfl
    have hpa' : toPoly (CPoly.deriv pa) ≠ 0 := by
      intro h0
      rw [toPoly_deriv] at h0
      apply hl0
      rw [hlva, h0, map_zero]
    have hvq : v′ = eval₂ (algebraMap ℚ E) x (toPoly (CPoly.deriv pa)) * v := by
      rw [hv, hlva, toPoly_deriv, aeval_def]
    -- `n a₁ − W` has a constant value
    obtain ⟨Q, hQdef⟩ : ∃ Q : List (CPoly ℚ), Q = addV (smulV [((n : ℤ) : ℚ)] [pa]) (negV W) :=
      ⟨_, rfl⟩
    have hQ' : (evV (algebraMap ℚ E) x v Q)′ = 0 := by
      rw [hQdef, evV_add, evV_smul, evV_neg, hpa1, map_add, map_neg, Derivation.leibniz,
        hlv']
      have hk : eval₂ (algebraMap ℚ E) x (toPoly [((n : ℤ) : ℚ)]) = (n : E) := by
        rw [toPoly_cons, toPoly_nil, mul_zero, add_zero, eval₂_C, map_intCast]
      rw [hk, Derivation.map_intCast, smul_zero, add_zero, smul_eq_mul]
      linear_combination hD
    obtain ⟨hj, h0⟩ := ker2 x hx v hinjQ (CPoly.deriv pa) hpa' hvq Q hQ'
    have hz := dot2_eq_zero_of φ hφ0 Q hj h0
    rw [hQdef, dot2_addV, dot2_smulV, dot2_negV, hW] at hz
    have h2 : (n : ℚ) * dot2 φ [pa] = 0 := by linear_combination hz
    exact_mod_cast (mul_eq_zero.mp h2).resolve_right hφa
  have gen : ∀ z : E, z ∈ Subfield.closure
      (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · exact Subfield.subset_closure (Or.inr hκ')
      · rw [← hvdef]
        exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
      · refine Subfield.subset_closure (Or.inl (Or.inr (Or.inr ?_)))
        rw [hgs1]
        exact List.mem_map_of_mem hs'
  have genT : ∀ t : E, ∀ z : E, z ∈ adjoin Kc (({x, v, t} : Set E) ∪ {u | u ∈ ns.map ρ}) := by
    intro t z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · obtain ⟨k, hk⟩ := hconst _ hκ'
        rw [← hk]
        exact IntermediateField.algebraMap_mem _ k
      · rw [← hvdef]
        exact subset_adjoin Kc _ (Or.inl (Or.inr (Or.inl rfl)))
      · exact subset_adjoin Kc _ (Or.inr (List.mem_map_of_mem hs'))
  have hts : ∀ u ∈ ns.map ρ, u ≠ 0 ∧ ∃ tq : ME, u′ = (tq.ev g)′ * u := fun u hu ↦ by
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu
    exact hnode N hN
  -- the Laurent polynomial
  obtain ⟨x1, x2⟩ := xparB_spec x ρ (.exp a1) ns hns0 e l hlx
  obtain ⟨g1, g2, g3⟩ := grpXB_spec x ρ (.exp a1) ns l x1
  obtain ⟨l', hl'def⟩ : ∃ l' : List XT, l' = grpX l := ⟨_, rfl⟩
  rw [← hl'def] at g1 g2 g3 h
  have hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum := by rw [x2, g3]
  have htv : ∀ s : XT, Differential.XP.termVal' gs (s.1, UE.val x ρ s.2) = tvx x ρ ns s :=
    fun s ↦ by
      rw [Differential.XP.termVal', tvx, hgsdef, mono_gsOf]
  -- the characters
  have hcd : ∀ c : List ℤ, ((ctree tAs c).ev g)′ = Differential.lin gs c := fun c ↦ by
    rw [hgsdef]
    exact ctree_deriv x ρ (.exp a1) g hgv ns tAs htAs c
  have hm0 : ∀ c : List ℤ, Differential.mono gs c ≠ 0 := fun c ↦ by
    rw [hgsdef, mono_gsOf]
    exact monoV_ne_zero _ _ fun u hu ↦ (hts u hu).1
  have hmd : ∀ c : List ℤ, (Differential.mono gs c)′ =
      ((ctree tAs c).ev g)′ * Differential.mono gs c := fun c ↦ by
    rw [Differential.XP.mono_deriv' gs c hgs2, hcd]
  have hch : ∀ (c : List ℤ) (bz : Bool), Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1]) (ctree tAs c) = some bz →
      (bz = true ↔ Differential.lin gs c = 0) := fun c bz hbz ↦ by
    rw [← hcd c, hgdef]
    exact Tower.chZero_spec (R := NFC.NF fIae) (L := E) (fun _ ↦ rfl) p (fun _ ↦ NFC.mk fIae [0, 1]) _ bz hbz ι x v
      (Differential.mono gs c) hιc hx inj₁ inj₂ hvι (by rw [← hgdef]; exact hmd c) (hm0 c)
  have hvc : ∀ (c : UE) (t : ME) (t₂ : E), toMEb (.exp a1) c = some t →
      t.ev (Tower.envEE ι x v t₂ (fun _ ↦ NFC.mk fIae [0, 1])) = UE.val x ρ c := fun c t t₂ ht ↦ by
    rw [hvdef]
    exact toMEb_val x ρ (.exp a1) _ rfl rfl hιg c t ht
  -- a tree over `x`, `v` and a monomial of the exponentials
  have hlinq := qcombO_lin fIae x ρ ι hιg hιc hx ns
  have hGA : ∀ (c : List ℤ) (t : ME) (b' : Bool), termDecA fIae p tAs c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold termDecA at hb'
    obtain ⟨a, ha, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    split_ifs at hb' with hcert
    obtain rfl := Option.some.inj hb'
    exact Tower.decide3_expArgExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (fun _ ↦ rfl) p (fun _ ↦ NFC.mk fIae [0, 1]) (ctree tAs c) a ha hcert
      hC hconst ι x v (Differential.mono gs c) hιc hx hvι hv0
      (by rw [← hgdef]; exact hmd c) (hm0 c) (ns.map ρ)
      (by rw [← hgdef]; exact hts) (genT _) t
  have hGE : ∀ (c : List ℤ) (t : ME) (b' : Bool),
      termDecE fIae p (polysO fIae ns) c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold termDecE at hb'
    obtain ⟨q, hq, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    split_ifs at hb' with hcert
    obtain rfl := Option.some.inj hb'
    exact Tower.decide3_expExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (fun _ ↦ rfl) p q (fun _ ↦ NFC.mk fIae [0, 1]) hcert
      hC hconst ι x v (Differential.mono gs c) hιc hx hvι hv0
      (by rw [Differential.XP.mono_deriv' gs c hgs2, hgsdef, hlinq c q hq]) (hm0 c) (ns.map ρ)
      (by rw [← hgdef]; exact hts) (genT _) t
  have hGG : ∀ (c : List ℤ) (t : ME) (b' : Bool),
      termDecG fIae p (polysO fIae ns) tAs c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold termDecG at hb'
    rcases h1 : termDecA fIae p tAs c t with _ | b1
    · rw [h1] at hb'
      exact hGE c t b' hb'
    · rw [h1] at hb'
      obtain rfl := Option.some.inj hb'
      exact hGA c t _ h1
  -- a term free of the base
  have hFx : ∀ F : IntermediateField Kc E, x ∈ F → ∀ P : (NFC.NF fIae)[X], eval₂ ι x P ∈ F :=
    fun F hxF P ↦ by
      rw [eval₂_eq_sum_range]
      refine sum_mem fun i _ ↦ mul_mem ?_ (pow_mem hxF i)
      obtain ⟨k, hk⟩ := hconst _ (hιc (P.coeff i))
      rw [← hk]
      exact F.algebraMap_mem k
  have hFg : ∀ F : IntermediateField Kc E, x ∈ F → v ∈ F → ∀ tq : ME, tq.ev g ∈ F :=
    fun F hxF hvF tq ↦ Tower.ev_mem_subfield F.toSubfield g (fun i ↦ by
      rw [hgdef]
      match i with
      | 0 => exact hxF
      | 1 => exact hvF
      | 2 => exact hvF
      | n + 3 =>
        obtain ⟨k, hk⟩ := hconst _ (hιc (NFC.mk fIae [0, 1]))
        change ι (NFC.mk fIae [0, 1]) ∈ F
        rw [← hk]
        exact F.algebraMap_mem k) tq
  have hchain : ∀ (t : E) (ns' : List UE), (∀ N ∈ ns', N ∈ ns) →
      Tower.ExpChain Kc x t (ns'.map ρ ++ [v]) := by
    intro t ns'
    induction ns' with
    | nil =>
      intro _
      refine ⟨trivial, hv0, UE.val x ρ a1, ?_, by rw [hlv']; exact hv⟩
      rw [hav]
      exact hFx _ (subset_adjoin Kc _ (Or.inl (Or.inl rfl))) _
    | cons N ns' ih =>
      intro hsub
      obtain ⟨hN0, tq, htq⟩ := hnode N (hsub N (List.mem_cons_self ..))
      refine ⟨ih fun N' hN' ↦ hsub N' (List.mem_cons_of_mem _ hN'), hN0, tq.ev g, ?_, htq⟩
      exact hFg _ (subset_adjoin Kc _ (Or.inl (Or.inl rfl)))
        (subset_adjoin Kc _ (Or.inr (List.mem_append_right _ (List.mem_singleton_self _)))) tq
  have genX : ∀ t : E, ∀ z : E,
      z ∈ adjoin Kc (({x, t} : Set E) ∪ {u | u ∈ ns.map ρ ++ [v]}) := by
    intro t z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · obtain ⟨k, hk⟩ := hconst _ hκ'
        rw [← hk]
        exact IntermediateField.algebraMap_mem _ k
      · rw [← hvdef]
        exact subset_adjoin Kc _ (Or.inr (List.mem_append_right _ (List.mem_singleton_self _)))
      · exact subset_adjoin Kc _ (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hs')))
  have hX : ∀ (s : XT) (b' : Bool), termDecX fIae (polysO fIae ns) s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    unfold termDecX at hb'
    obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    obtain ⟨q, hq, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    split_ifs at hb' with hda
    obtain rfl := Option.some.inj hb'
    have key := Tower.decideExp_chain (R := NFC.NF fIae) (Kc := Kc) (E := E) (fun _ ↦ rfl)
      q hda hC hconst ι x (Differential.mono gs s.1) hιc hx
      (by rw [Differential.XP.mono_deriv' gs s.1 hgs2, hgsdef, hlinq s.1 q hq]) (hm0 s.1)
      (ns.map ρ ++ [v]) (hchain _ ns fun _ h ↦ h) (genX _)
      (fun _ ↦ NFC.mk fIae [0, 1]) (ME.mul t (ME.atom 1))
    have hv' : (ME.mul t (ME.atom 1)).ev (Tower.envE ι x (Differential.mono gs s.1)
        fun _ ↦ NFC.mk fIae [0, 1]) = tvx x ρ ns s := by
      rw [ME.ev, toMEc_val x ρ _ rfl hιg s.2 t ht, tvx, hgsdef, mono_gsOf]
      rfl
    rw [hv'] at key
    exact key
  -- a coefficient alone
  have hZ : ∀ (c : UE) (bz : Bool), zDecB fIae (.exp a1) p (polysO fIae ns) tAs c = some bz →
      (HasElementaryIntegral (UE.val x ρ c) ↔ bz = true) := by
    intro c bz hbz
    unfold zDecB at hbz
    obtain ⟨t, ht, hbz⟩ := Option.bind_eq_some_iff.mp hbz
    obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some hbz
    have key := hGG u t bz hu
    rw [hvc c t _ ht] at key
    exact key
  -- one term
  have hT : ∀ (s : XT) (b' : Bool),
      decTB fIae (.exp a1) p (polysO fIae ns) tAs s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    unfold decTB at hb'
    obtain ⟨z, hz, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    have hzc := hch s.1 z hz
    split_ifs at hb' with hzt
    · -- the monomial is a constant
      have hK' : (Differential.mono gs s.1)′ = 0 := by
        rw [Differential.XP.mono_deriv' gs s.1 hgs2, hzc.mp hzt, zero_mul]
      have hval : tvx x ρ ns s = Differential.mono gs s.1 * UE.val x ρ s.2 := by
        rw [tvx, hgsdef, mono_gsOf, mul_comm]
      rw [hval, ← hZ s.2 b' hb']
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1.const_mul _ hK'⟩
      have h3 := h1.const_mul (Differential.mono gs s.1)⁻¹ (by
        rw [Derivation.leibniz_inv, hK', smul_zero])
      rwa [← mul_assoc, inv_mul_cancel₀ (hm0 s.1), one_mul] at h3
    · unfold termDecB at hb'
      have hB1 : ∀ b₁ : Bool, ((toMEb (.exp a1) s.2).bind fun t ↦
          termDecG fIae p (polysO fIae ns) tAs s.1 (ME.mul t (ME.atom 2))) = some b₁ →
          (HasElementaryIntegral (tvx x ρ ns s) ↔ b₁ = true) := by
        intro b₁ hb₁
        obtain ⟨t, ht, hb₁⟩ := Option.bind_eq_some_iff.mp hb₁
        have key := hGG s.1 (ME.mul t (ME.atom 2)) b₁ hb₁
        have hv' : (ME.mul t (ME.atom 2)).ev (Tower.envEE ι x v (Differential.mono gs s.1)
            (fun _ ↦ NFC.mk fIae [0, 1])) = tvx x ρ ns s := by
          rw [ME.ev, hvc s.2 t _ ht, tvx, hgsdef, mono_gsOf]
          rfl
        rw [hv'] at key
        exact key
      rcases h1 : ((toMEb (.exp a1) s.2).bind fun t ↦
          termDecG fIae p (polysO fIae ns) tAs s.1 (ME.mul t (ME.atom 2))) with _ | b1
      · rw [h1] at hb'
        exact hX s b' hb'
      · rw [h1] at hb'
        obtain rfl := Option.some.inj hb'
        exact hB1 _ h1
  have hlinQ : ∀ (c : List ℤ) (Q : List (CPoly (NFC.NF fIae))) (q : CPoly (NFC.NF fIae)),
      qcV fIae (.exp a1) ns c = some Q → qOfV Q = some q →
      Differential.lin gs c = eval₂ ι x (derivative (toPoly q)) := fun c Q q hQ hq ↦ by
    rw [hgsdef, qcV_lin fIae x ρ (.exp a1) ι hιg ns c Q hQ, qOfV_val ι x _ Q q hq,
      deriv_eval₂_const ι hιc x hx]
  have hT2 : ∀ (s : XT) (b' : Bool),
      decTB2 fIae (.exp a1) p (polysO fIae ns) tAs ns s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    unfold decTB2 at hb'
    split at hb'
    · -- the coefficient vanishes
      rename_i bz hz
      obtain rfl := Option.some.inj hb'
      obtain ⟨hb1, hval0⟩ := zeroC_val fIae x ρ (.exp a1) ι hιg inj₁ s.2 bz hz
      rw [hb1, tvx, hval0, zero_mul]
      exact ⟨fun _ ↦ rfl, fun _ ↦ hei_list_sum (fun a : E ↦ a) [] (fun a ha ↦ by cases ha)⟩
    · split at hb'
      · rename_i b1 h1
        obtain rfl := Option.some.inj hb'
        exact hT s _ h1
      · -- the exponent is free of the base after cancellation
        split at hb'
        · rename_i b3 h3
          cases hb'
          revert h3
          intro hb'
          unfold qDec at hb'
          obtain ⟨Q, hQ, hb'⟩ := Option.bind_eq_some_iff.mp hb'
          obtain ⟨q, hq, hb'⟩ := Option.bind_eq_some_iff.mp hb'
          have hlq := hlinQ s.1 Q q hQ hq
          split at hb'
          · rename_i b2 h2
            obtain rfl := Option.some.inj hb'
            obtain ⟨t, ht, h2⟩ := Option.bind_eq_some_iff.mp h2
            unfold termDecEq at h2
            split_ifs at h2 with hcert
            obtain rfl := Option.some.inj h2
            have key := Tower.decide3_expExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
              (fun _ ↦ rfl) p q (fun _ ↦ NFC.mk fIae [0, 1]) hcert
              hC hconst ι x v (Differential.mono gs s.1) hιc hx hvι hv0
              (by rw [Differential.XP.mono_deriv' gs s.1 hgs2, hlq]) (hm0 s.1) (ns.map ρ)
              (by rw [← hgdef]; exact hts) (genT _) (ME.mul t (ME.atom 2))
            have hv' : (ME.mul t (ME.atom 2)).ev (Tower.envEE ι x v (Differential.mono gs s.1)
                (fun _ ↦ NFC.mk fIae [0, 1])) = tvx x ρ ns s := by
              rw [ME.ev, hvc s.2 t _ ht, tvx, hgsdef, mono_gsOf]
              rfl
            rw [hv'] at key
            exact key
          · unfold termDecXq at hb'
            obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
            split_ifs at hb' with hda
            obtain rfl := Option.some.inj hb'
            have key := Tower.decideExp_chain (R := NFC.NF fIae) (Kc := Kc) (E := E) (fun _ ↦ rfl)
              q hda hC hconst ι x (Differential.mono gs s.1) hιc hx
              (by rw [Differential.XP.mono_deriv' gs s.1 hgs2, hlq]) (hm0 s.1)
              (ns.map ρ ++ [v]) (hchain _ ns fun _ h ↦ h) (genX _)
              (fun _ ↦ NFC.mk fIae [0, 1]) (ME.mul t (ME.atom 1))
            have hv' : (ME.mul t (ME.atom 1)).ev (Tower.envE ι x (Differential.mono gs s.1)
                fun _ ↦ NFC.mk fIae [0, 1]) = tvx x ρ ns s := by
              rw [ME.ev, toMEc_val x ρ _ rfl hιg s.2 t ht, tvx, hgsdef, mono_gsOf]
              rfl
            rw [hv'] at key
            exact key
        · -- the base in the coefficient: level by level in `v`
          exact vDec_tvx fIae x ρ ι hιg hιc hx a1 v lv hvdef p hv0 hlvdef hv hl hl0 hlp inj₁ ns
            (by rw [← hgsdef]; exact fun g' hg' ↦ (hgsB g' hg').1)
            (by rw [← hgsdef]; exact hspan) (by rw [← hgsdef]; exact gen)
            (by rw [← hgsdef]; exact hlinQ) s b' hb'
  obtain ⟨dT, hdT⟩ : ∃ dT : XT → Option Bool,
      dT = decTB2 fIae (.exp a1) p (polysO fIae ns) tAs ns := ⟨_, rfl⟩
  rw [← hdT] at h hT2
  have hT : ∀ s ∈ l', ∀ b' : Bool, dT s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := fun s _ ↦ hT2 s
  have hds : ∀ s ∈ l', (s, dT s) ∈ l'.map fun s ↦ (s, dT s) :=
    fun s hs ↦ List.mem_map.mpr ⟨s, hs, rfl⟩
  unfold clsAnsB at h
  split_ifs at h with hall hbt hany
  · -- every term is elementary
    obtain rfl := Option.some.inj h
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rw [hvale]
    refine hei_list_sum _ l' fun s hs ↦ ?_
    have h1 := List.all_eq_true.mp hbt _ (hds s hs)
    rw [beq_iff_eq] at h1
    exact (hT s hs true h1).mpr rfl
  · -- a term is not elementary, the others of its character are
    obtain rfl := Option.some.inj h
    refine ⟨fun h0 ↦ (by cases h0), fun hE ↦ ?_⟩
    exfalso
    obtain ⟨sd, hsd, hs'⟩ := List.any_eq_true.mp hany
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsd
    simp only [Bool.and_eq_true, beq_iff_eq] at hs'
    obtain ⟨⟨hsd', hsz⟩, hsing⟩ := hs'
    have hsz' : Differential.lin gs s.1 ≠ 0 := fun h0 ↦ by
      have := (hch s.1 false hsz).mpr h0
      cases this
    have hmain := Differential.XB.hei_term_of_class (Differential.XB.RXV x v)
      (fun c hc ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc)))
      gs hgs2
      (fun G c1 c2 w hw hw0 hEG ↦
        Differential.XB.hasElementaryIntegral_term_of_sum_expBase x hx v lv hv0 hv hl hl0 hlp gs
          (fun g' hg' ↦ (hgsB g' hg').1) hspan gen G c2 c1 w hw hw0 hEG)
      (l'.map fun s : XT ↦ (s.1, UE.val x ρ s.2))
      (fun q hq ↦ by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hq
        obtain ⟨-, t, ht⟩ := g1 s' hs'
        rw [hvdef]
        exact toMEb_RXV x ρ (.exp a1) hκ' s'.2 t ht)
      (by
        rw [List.map_map]
        exact g2)
      (s.1, UE.val x ρ s.2) (List.mem_map.mpr ⟨s, hs, rfl⟩) hsz'
      (fun q hq hne hc ↦ by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hq
        rw [htv]
        have h1 := List.all_eq_true.mp hsing _ (hds s' hs')
        rw [Bool.or_eq_true, beq_iff_eq] at h1
        rcases h1 with h1 | h1
        · exfalso
          rw [otherChB, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
          rcases h1 with h1 | h1
          · have := List.inj_on_of_nodup_map g2 hs' hs h1
            rw [this] at hne
            exact hne rfl
          · simp only at hc
            have h2 : Differential.lin gs (List.zipWith (· - ·) s'.1 s.1) = 0 := by
              rw [Differential.lin_sub gs s'.1 s.1 (by rw [hgslen]; exact (g1 s' hs').1)
                (by rw [hgslen]; exact (g1 s hs).1), hc, sub_self]
            have := (hch _ false h1).mpr h2
            cases this
        · exact (hT s' hs' true h1).mpr rfl)
      (by
        rw [List.map_map]
        have h1 : (l'.map (Differential.XP.termVal' gs ∘ fun s : XT ↦ (s.1, UE.val x ρ s.2))) =
            l'.map (tvx x ρ ns) := List.map_congr_left fun s' _ ↦ htv s'
        rw [h1, ← hvale]
        exact hE)
    rw [htv] at hmain
    have := (hT s hs false hsd').mp hmain
    cases this

/-- **`xbDecideR2` is correct** (the shape of `uDecideS_spec`). -/
theorem xbDecideR2_spec (e : UE) (ans : Bool) (h : xbDecideR2 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xbDecideR2 at h
  obtain ⟨N, -, hN⟩ := List.exists_of_findSome?_eq_some h
  split at hN
  · split_ifs at hN
    exact xbForR2_spec _ e ans hN hC hconst x ρ hx hR hG
  · cases hN

theorem xbDecideR2_ok : UOK xbDecideR2 :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    xbDecideR2_spec e₀ ans h hC hconst x ρ hx hR hG

/-- **Sines and cosines of several arguments in `ℚ[x, eˣ]` beside real exponentials of
`ℚ[x, eˣ]`** (`exp(x eˣ) cos(eˣ)`): an answer of `tDecideXBR2` is the decision, in every
differential field generated over its constants by `x`, the values `S j`, `C j` of the sines and
the cosines of the arguments `bⱼ` (`Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`) and the
values of the other nodes. -/
theorem tDecideXBR2_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideXBR2 bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXBR2 at h
  split_ifs at h
  exact runTrigN_spec xbDecideR2 xbDecideR2_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Spec

theorem tDecideXBR2_tok : TOK tDecideXBR2 :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideXBR2_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
