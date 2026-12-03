import RischTragerBronstein.Mixed.TraceCert
import RischTragerBronstein.Mixed.QuartPointDef

/-!
# A rational pole of a constant curve of odd degree, by a trace (a108): the check and soundness

`supPtsTC` checks, for `∫ (A₀ + A₁ y)/D` on `y² = f(x)` (`deg f` odd), with all the data given:

* a104's checks of the Hermite reduction over `ℚ` and of `L` (`T − f L = S Q′`, `deg L < deg S`);
* a **rational** pole `a₀` (`S(a₀) = 0`) with `L(a₀) ≠ 0`, `q₀ = f(a₀)`;
* the other poles: `(x − a₀) ∏ S_k = κ S`, every `S_k` irreducible with a prime certificate that
  `f/q₀` is not a square at its roots (`TC.facsOK`, `g = κ_g f`, `κ_g = q₀ t₀²`);
* `ℚ[θ]/(M₁)` with `β² = f(a₀)`, `β ≠ 0`, and the oracle on `2 (a₀, β)`: infinite order.

**`supPtsTC_soundF`** (over any field `F` containing the poles, their ordinates and a root of
`M₁`): the residue at `(a₀, β)` is `r₀ β`, `r₀ = L(a₀)/S′(a₀) ∈ ℚ*`, every other residue is
`cᵢ bᵢ` with `cᵢ ∈ ℚ(aᵢ)`, `bᵢ² = f(aᵢ)`, `f(aᵢ)/q₀` not a square in `ℚ(aᵢ)`: the trace
functional separates them (`TC.indep_of_trace`), whatever the relations between the other
ordinates. Then a104's proof: Abel for that functional, descent to `ℚ[θ]/(M₁)`, the oracle.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField

namespace Sup

/-- **The data** (proposed): `L`, the target `a₀`, the field `ℚ[θ]/(M₁)` and `β`, the other
factors with their certificates, the scalings. -/
structure TD where
  L : CPoly ℚ
  a0 : ℚ
  M1 : CPoly ℚ
  βr : CPoly ℚ
  cs : List TC.FC
  κF : ℚ
  gZ : List ℤ
  κg : ℚ
  t0 : ℚ

/-- The other factors and their certificates, around the target `a₀` of the poles `S` of a curve
`y² = f`. -/
def othersOK (f S : CPoly ℚ) (t : TD) : Bool :=
  decide (t.κF ≠ 0) &&
    decide (trim (mul [-t.a0, 1] (TC.prodL (t.cs.map fun c ↦ c.1))) = trim (smul t.κF S)) &&
    decide (trim (t.gZ.map fun z : ℤ ↦ (z : ℚ)) = trim (smul t.κg f)) &&
    decide (t.κg = evalC f t.a0 * t.t0 * t.t0) && TC.facsOK t.gZ t.cs

/-- **The check with all the data given** (`deg f` odd). `true`: not elementary. -/
def supPtsTC (f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (t : TD) (B np maxOrd : ℕ) :
    Bool :=
  let S := nbPartK f D
  if squarefreeCheck f && decide (f.getD (f.length - 1) 0 ≠ 0) && decide (0 < f.length - 1) &&
      decide (Nat.Coprime 2 (f.length - 1)) && !isZero D && squarefreeCheck S &&
      decide (t.L.length < (trim S).length) && QP.gcdOne S f &&
      decide (evalC S t.a0 = 0) && decide (evalC t.L t.a0 ≠ 0) && othersOK f S t then
    match hermQ f (A.getD 1 []) D with
    | some (_, T) =>
      if isZero (divMod (sub T (mul f t.L)) S).2 then
        if hM : Kron.irredQ t.M1 = true then
          haveI : Fact (Irreducible (toPoly t.M1)) := ⟨Kron.irredQ_sound t.M1 hM⟩
          let α : NF t.M1 := (t.a0 : NF t.M1)
          let β := NFC.mk t.M1 t.βr
          decide (β * β = evalC (liftK (K := NF t.M1) f) α) && decide (β ≠ 0) &&
            pointNonTors t.M1 f α β B np maxOrd
        else false
      else false
    | none => false
  else false

section Others

variable {F : Type*} [Field F] [CharZero F]

lemma aeval_ratF (q : ℚ) (P : ℚ[X]) : aeval (q : F) P = ((P.eval q : ℚ) : F) := by
  rw [← eq_ratCast (algebraMap ℚ F), aeval_algebraMap_apply_eq_algebraMap_eval, eq_ratCast]

/-- **What `othersOK` gives**: at a root `t ≠ a₀` of `S`, `f/q₀` is not a square in `ℚ(t)`. -/
theorem othersOK_ns {f S : CPoly ℚ} {t : TD} (h : othersOK f S t = true) (z : F)
    (hz : aeval z (toPoly S) = 0) (hne : z ≠ (t.a0 : F)) (s : ℚ[X]) :
    aeval z s * aeval z s * ((evalC f t.a0 : ℚ) : F) ≠ aeval z (toPoly f) := by
  unfold othersOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hκF, hprod⟩, hgZ⟩, hκg⟩, hfacs⟩ := h
  refine TC.facs_ns t.gZ t.cs hfacs f t.κg (evalC f t.a0) t.t0 hgZ hκg z ?_ s
  have h1 : aeval z (toPoly (trim (mul [-t.a0, 1] (TC.prodL (t.cs.map fun c ↦ c.1))))) =
      aeval z (toPoly (trim (smul t.κF S))) := by rw [hprod]
  rw [toPoly_trim, toPoly_trim, toPoly_mul, toPoly_smul, map_mul, map_mul, aeval_C, hz,
    mul_zero] at h1
  have h2 : z - (t.a0 : F) ≠ 0 := sub_ne_zero.mpr hne
  have h3 : aeval z (toPoly ([-t.a0, 1] : CPoly ℚ)) = z - (t.a0 : F) := by
    simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, map_add, map_mul, aeval_C, aeval_X,
      eq_ratCast, map_one, mul_one, Rat.cast_neg]
    ring
  rw [h3] at h1
  exact (mul_eq_zero.mp h1).resolve_left h2

end Others

section FrontT

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 8000000 in
/-- **The check is sound over any field containing the poles, their ordinates and a root of
`M₁`.** -/
theorem supPtsTC_soundF (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly ℚ) (hy : y ^ 2 = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ) (t : TD) (B np maxOrd : ℕ)
    {m : ℕ} (a : Fin m → F) (ha : Function.Injective a) (κ : F)
    (hSa : (toPoly (nbPartK f D)).map (algebraMap ℚ F) =
      Polynomial.C κ * ∏ i, (X - Polynomial.C (a i)))
    (b : Fin m → F) (hb : ∀ i, b i * b i = aeval (a i) (toPoly f))
    (hδ : ∃ δ : F, aeval δ (toPoly t.M1) = 0)
    (h : supPtsTC f A D t B np maxOrd = true) :
    ¬ HasElementaryIntegral (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  classical
  unfold supPtsTC at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsqc, hlc⟩, hpd⟩, hcop⟩, hDz⟩, hsqS⟩, hLlen⟩, hcopS⟩, hSa0⟩, hLa0⟩,
    hoth⟩ := hchk
  split at h
  swap
  · cases h
  rename_i W T hWT
  split at h
  swap
  · cases h
  rename_i hLz
  split at h
  swap
  · cases h
  rename_i hM
  haveI : Fact (Irreducible (toPoly t.M1)) := ⟨Kron.irredQ_sound t.M1 hM⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hβf, hβ0⟩, hnt⟩ := h
  -- notation and facts over `ℚ`
  set S := nbPartK f D with hS_def
  set A1 := A.getD 1 [] with hA1
  have hφι : ∀ P : ℚ[X], (P.map (algebraMap ℚ F)).map ι = P.map (algebraMap ℚ Kc) := fun P ↦ by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_rat _ _
  have hsqf : Squarefree (toPoly f) := squarefreeCheck_sound hsqc
  have hS0 : toPoly S ≠ 0 := (squarefreeCheck_sound hsqS).ne_zero
  have hD0 : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hDz; cases hDz
  -- the Hermite reduction over `ℚ`
  unfold hermQ at hWT
  simp only at hWT
  obtain ⟨cs, hcs, hWTe⟩ := Option.map_eq_some_iff.mp hWT
  simp only [Prod.mk.injEq] at hWTe
  obtain ⟨rfl, rfl⟩ := hWTe
  have hH := hermiteS_of_linSolve halfQ f (mul f A1) D S D.length _ cs hcs
  rw [toPoly_mul] at hH
  have hL1 := divMod_spec (sub (cs.drop D.length) (mul f t.L)) S
  rw [(isZero_iff _).mp hLz, add_zero, toPoly_sub, toPoly_mul] at hL1
  have hQ := divMod_spec (divMod (sub (cs.drop D.length) (mul f t.L)) S).1 f
  set Q' := (divMod (sub (cs.drop D.length) (mul f t.L)) S).1 with hQ'
  set Bq := (divMod Q' f).1 with hBq
  set B₁q := (divMod Q' f).2 with hB₁q
  set Wq := cs.take D.length with hWq
  set Tq := cs.drop D.length with hTq
  -- the poles over `F`
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    rw [Polynomial.C_0, zero_mul, Polynomial.map_eq_zero_iff (algebraMap ℚ F).injective] at hSa
    exact hS0 hSa
  set Si : Fin m → F[X] := fun i ↦
    Polynomial.C κ * ∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (a j)) with hSi
  have h2 : ∀ i, (toPoly S).map (algebraMap ℚ F) = (X - Polynomial.C (a i)) * Si i := fun i ↦ by
    rw [hSa, hSi, ← Finset.mul_prod_erase Finset.univ (fun j ↦ X - Polynomial.C (a j))
      (Finset.mem_univ i)]
    ring
  have hroot : ∀ i, aeval (a i) (toPoly S) = 0 := fun i ↦ by
    rw [aeval_def, ← eval_map, h2 i, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hSii : ∀ i, (Si i).eval (a i) ≠ 0 := by
    intro i
    rw [hSi, eval_mul, eval_C, eval_prod]
    refine mul_ne_zero hκ0 (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun h ↦ (Finset.mem_erase.mp hj).1 (ha h).symm
  have hder : ∀ i, aeval (a i) (derivative (toPoly S)) = (Si i).eval (a i) := by
    intro i
    rw [aeval_def, ← eval_map, ← derivative_map, h2 i, derivative_mul]
    simp
  -- the target `a₀` among the poles
  obtain ⟨δ, hδ⟩ := hδ
  set e := embG t.M1 hδ with he
  set α : NF t.M1 := (t.a0 : NF t.M1) with hα
  set β : NF t.M1 := NFC.mk t.M1 t.βr with hβ
  have heα : e α = (t.a0 : F) := by rw [hα, map_ratCast]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, a i₀ = e α := by
    have h0 : ((toPoly S).map (algebraMap ℚ F)).eval (e α) = 0 := by
      rw [eval_map, ← aeval_def, heα, aeval_ratF, ← evalC_eq, hSa0, Rat.cast_zero]
    rw [hSa, eval_mul, eval_C, eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at h0
    rcases h0 with h0 | ⟨i, -, hi⟩
    · exact absurd h0 hκ0
    · refine ⟨i, ?_⟩
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      exact hi.symm
  have hm : 0 < m := Fin.pos i₀
  -- `L` and the residues `cᵢ`
  have hLdeg : ((toPoly t.L).map (algebraMap ℚ F)).natDegree < m := by
    rw [natDegree_map]
    have hdegS : (toPoly S).natDegree = m := by
      rw [← natDegree_map (algebraMap ℚ F), hSa, natDegree_C_mul hκ0,
        natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _)]
      simp
    have h1 : (toPoly t.L).natDegree ≤ t.L.length - 1 := natDegree_toPoly_le_length t.L
    have htr : trim S ≠ [] := fun h0 ↦ hS0 (by rw [← toPoly_trim, h0]; rfl)
    have h3 := length_trim htr
    omega
  set c : Fin m → F := fun i ↦ ((toPoly t.L).map (algebraMap ℚ F)).eval (a i) / (Si i).eval (a i)
    with hc
  have hcd : ∀ i, c i = aeval (a i) (toPoly t.L) / aeval (a i) (derivative (toPoly S)) := by
    intro i
    rw [hder]
    simp only [hc, eval_map, aeval_def]
  have hLag : (toPoly t.L).map (algebraMap ℚ F) = ∑ i, Polynomial.C (c i) * Si i :=
    lagrange_split a ha κ hκ0 _ hLdeg
  -- the three identities of `component_identity` over `F`
  have h1 : (toPoly f).map (algebraMap ℚ F) * (toPoly A1).map (algebraMap ℚ F) *
      (toPoly D).map (algebraMap ℚ F) * (toPoly S).map (algebraMap ℚ F) =
      (toPoly S).map (algebraMap ℚ F) * LDS (((1 : ℕ) : F) / ((2 : ℕ) : F))
        ((toPoly f).map (algebraMap ℚ F)) ((toPoly D).map (algebraMap ℚ F))
        ((toPoly Wq).map (algebraMap ℚ F)) +
      ((toPoly D).map (algebraMap ℚ F)) ^ 2 * (toPoly Tq).map (algebraMap ℚ F) := by
    have e := congrArg (Polynomial.map (algebraMap ℚ F)) hH
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, LDS_map] at e
    rw [show (algebraMap ℚ F) halfQ = ((1 : ℕ) : F) / ((2 : ℕ) : F) by simp [halfQ]] at e
    exact e
  have h3 : (toPoly Tq).map (algebraMap ℚ F) = (toPoly f).map (algebraMap ℚ F) *
      ∑ i, Polynomial.C (c i) * Si i + (toPoly S).map (algebraMap ℚ F) *
        ((toPoly f).map (algebraMap ℚ F) * (toPoly Bq).map (algebraMap ℚ F) +
          (toPoly B₁q).map (algebraMap ℚ F)) := by
    rw [← hLag]
    have e1 := congrArg (Polynomial.map (algebraMap ℚ F)) hL1
    have e2 := congrArg (Polynomial.map (algebraMap ℚ F)) hQ
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add] at e1 e2
    linear_combination e1 + (toPoly S).map (algebraMap ℚ F) * e2
  -- transcendence of `x`
  have htr : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hev0 : ∀ P : F[X], P ≠ 0 → aeval x (P.map ι) ≠ 0 := fun P hP h0 ↦
    htr ⟨_, (Polynomial.map_ne_zero_iff ι.injective).mpr hP, h0⟩
  have hmap0 : ∀ P : ℚ[X], P ≠ 0 → P.map (algebraMap ℚ F) ≠ 0 := fun P hP ↦
    (Polynomial.map_ne_zero_iff (algebraMap ℚ F).injective).mpr hP
  have hyF : y ^ 2 = aeval x (((toPoly f).map (algebraMap ℚ F)).map ι) := by rw [hφι]; exact hy
  have hy0 : y ≠ 0 := by
    intro h0; apply hev0 _ (hmap0 _ hsqf.ne_zero)
    rw [← hyF, h0, zero_pow two_ne_zero]
  have hxa : ∀ i, x - algebraMap Kc E (ι (a i)) ≠ 0 := fun i h0 ↦ by
    have := congrArg (fun t : E ↦ t′) h0
    simp only [map_sub, hx, deriv_algebraMap, hC, map_zero, sub_zero] at this
    exact one_ne_zero this
  have hk := component_identity hC x y hx ι ((toPoly f).map (algebraMap ℚ F)) (n := 2)
    (by norm_num) hy0 hyF 1 _ _ _ _ _ _ _ a c Si (hev0 _ (hmap0 _ hD0)) (hev0 _ (hmap0 _ hS0))
    (hev0 _ (hmap0 _ hsqf.ne_zero)) hxa h1 h2 h3
  simp only [hφι] at hk
  -- the ordinates, with `b_{i₀}` the image of `β`
  have hβf' : β * β = aeval α (toPoly f) := by rw [← aeval_liftK_evalC]; exact hβf
  set b' : Fin m → F := Function.update b i₀ (e β) with hb'
  have hb'i₀ : b' i₀ = e β := by rw [hb', Function.update_self]
  have hb'o : ∀ i, i ≠ i₀ → b' i = b i := fun i hi ↦ by rw [hb', Function.update_of_ne hi]
  have hb'sq : ∀ i, b' i * b' i = aeval (a i) (toPoly f) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [hb'i₀, ← map_mul, hβf', map_aeval_rat, hi₀]
    · rw [hb'o i hi]; exact hb i
  have hfa0 : ∀ i, aeval (a i) (toPoly f) ≠ 0 := fun i ↦ QP.gcdOne_root hcopS (a i) (hroot i)
  have hb'0 : ∀ i, b' i ≠ 0 := fun i h0 ↦ hfa0 i (by rw [← hb'sq i, h0, mul_zero])
  -- the residue at the target: `r₀ γ`, `r₀ = L(a₀)/S′(a₀)`
  set q0 : ℚ := evalC f t.a0 with hq0
  set r0 : ℚ := (toPoly t.L).eval t.a0 / (derivative (toPoly S)).eval t.a0 with hr0
  have hγ : b' i₀ * b' i₀ = (q0 : F) := by
    rw [hb'sq, hi₀, heα, aeval_ratF, hq0, evalC_eq]
  have hS'0 : (derivative (toPoly S)).eval t.a0 ≠ 0 := by
    intro h0
    apply hSii i₀
    rw [← hder, hi₀, heα, aeval_ratF, h0, Rat.cast_zero]
  have hr00 : r0 ≠ 0 := div_ne_zero (by rw [← evalC_eq]; exact hLa0) hS'0
  have hc₀ : c i₀ = (r0 : F) := by
    rw [hcd, hi₀, heα, aeval_ratF, aeval_ratF, hr0, Rat.cast_div]
  -- `ρ` outside the span of the other residues: the trace functional
  have hindep : c i₀ * b' i₀ ∉
      Submodule.span ℚ (Set.range fun i : {i // i ≠ i₀} ↦ c i * b' i) := by
    have hfam : (fun i : {i // i ≠ i₀} ↦ c i * b' i) = fun i : {i // i ≠ i₀} ↦
        aeval (a i) (toPoly t.L) / aeval (a i) (derivative (toPoly S)) * b' i := by
      funext i; rw [hcd]
    rw [hfam, hc₀]
    refine TC.indep_of_trace (b' i₀) q0 hγ (hb'0 i₀) r0 hr00 (fun i : {i // i ≠ i₀} ↦ a i)
      (fun i : {i // i ≠ i₀} ↦ b' i) (fun _ ↦ toPoly f) (fun _ ↦ toPoly t.L)
      (fun _ ↦ derivative (toPoly S))
      (fun i ↦ IsAlgebraic.isIntegral ⟨toPoly S, hS0, hroot i⟩) (fun i ↦ hb'sq i) ?_
    intro i s
    refine othersOK_ns hoth (a i) (hroot i) ?_ s
    rw [← heα, ← hi₀]
    exact fun h0 ↦ i.2 (ha h0)
  -- the functional
  obtain ⟨ℓ₀, hℓ₀x, hℓ₀p⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hindep inferInstance
  set ℓ : F →ₗ[ℚ] ℚ := (ℓ₀ (c i₀ * b' i₀))⁻¹ • ℓ₀ with hℓ
  have hℓx : ℓ (c i₀ * b' i₀) = 1 := by
    rw [hℓ, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hℓ₀x]
  have hℓo : ∀ i, i ≠ i₀ → ℓ (c i * b' i) = 0 := by
    intro i hi
    have hmem : c i * b' i ∈ Submodule.span ℚ (Set.range fun i : {i // i ≠ i₀} ↦ c i * b' i) :=
      Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have h6 := Submodule.mem_map_of_mem (f := ℓ₀) hmem
    rw [hℓ₀p, Submodule.mem_bot] at h6
    rw [hℓ, LinearMap.smul_apply, h6, smul_zero]
  -- the divisor `(a_{i₀}, b_{i₀}) − (a_{i₀}, −b_{i₀})`
  set zz : Fin m → ℕ → ℤ := fun i k ↦ if i = i₀ then (if k = 0 then 1 else -1) else 0 with hzz
  set G : Fin m → BPoly F := fun i ↦ [[], [c i]] with hG
  have hz : ∀ i k, k < 2 → ℓ (resK (-1 : F) a b' G i k) = zz i k := by
    intro i k hk
    rw [hG, resK_two]
    interval_cases k
    · rw [pow_zero, one_mul]
      by_cases hi : i = i₀
      · subst hi; simp [hzz, hℓx]
      · simp [hzz, hi, hℓo i hi]
    · rw [show c i * ((-1 : F) ^ 1 * b' i) = -(c i * b' i) by ring, map_neg]
      by_cases hi : i = i₀
      · subst hi; simp [hzz, hℓx]
      · simp [hzz, hi, hℓo i hi]
  -- the curve over `F`
  set fL := liftK (K := F) f with hfL
  have hfLp : toPoly fL = (toPoly f).map (algebraMap ℚ F) := toPoly_liftK f
  have hlenL : fL.length = f.length := by simp [hfL, liftK]
  -- no principal multiple: descend to `ℚ[θ]/(M₁)`, where the oracle answered
  have hnt' : ∀ N, 1 ≤ N → ¬ PrincipalMulN (toPoly fL) 2 (fL.length - 1) (ptA 2 a)
      (ptB 2 (-1) b') (mqZ 2 zz) N := by
    intro N hN hP
    set q₀ : Fin (m * 2) := finProdFinEquiv (i₀, 0) with hq₀
    have hmq : ∀ q, mqZ 2 zz q = if q = q₀ then 2 else 0 := by
      intro q
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective q
      simp only [mqZ, negZ, fibI_equiv, fibK_equiv, Fin.sum_univ_two, hzz, hq₀,
        EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      by_cases hi : i = i₀
      · subst hi
        fin_cases k <;> simp
      · simp [hi]
    have hP1 : PrincipalMulN (toPoly fL) 2 (fL.length - 1) (fun _ : Fin 1 ↦ a i₀)
        (fun _ ↦ b' i₀) (fun _ ↦ 2) N := by
      obtain ⟨W, hW0, hWs, hWv⟩ := hP
      have hsum : ∑ q, mqZ 2 zz q = 2 := by
        rw [Finset.sum_congr rfl fun q _ ↦ hmq q, Finset.sum_ite_eq']
        simp
      refine ⟨W, hW0, fun j a' ha' ↦ ?_, fun _ ↦ ?_⟩
      · have h8 := hWs j a' ha'
        rw [hsum] at h8
        simpa using h8
      · have h8 := hWv q₀
        rw [hmq q₀, if_pos rfl] at h8
        simpa [ptA, ptB, hq₀] using h8
    set f1 := liftK (K := NF t.M1) f with hf1
    have hfe : (toPoly f1).map e = toPoly fL := embG_liftK t.M1 hδ f
    have hlen1 : fL.length = f1.length := by simp [hfL, hf1, liftK]
    have hP2 : PrincipalMulN ((toPoly f1).map e) 2 (f1.length - 1) (fun _ : Fin 1 ↦ e α)
        (fun _ ↦ e β) (fun _ ↦ 2) N := by
      rw [hfe, ← hlen1, ← hi₀, ← hb'i₀]; exact hP1
    have hβev : β ^ 2 = (toPoly f1).eval α := by
      rw [sq, hβf', hf1, toPoly_liftK, eval_map, aeval_def]
    have hΓ : ∀ _ : Fin 1, ((2 : ℕ) : NF t.M1) * β ^ (2 - 1) ≠ 0 ∧ β ^ 2 = (toPoly f1).eval α :=
      fun _ ↦ ⟨mul_ne_zero (Nat.cast_ne_zero.mpr two_ne_zero) (by simpa using hβ0), hβev⟩
    have hP3 := principalMulN_descend e (toPoly f1) (by norm_num : 0 < 2) (f1.length - 1)
      (fun _ : Fin 1 ↦ α) (fun _ ↦ β) (fun _ ↦ 2) hΓ N hP2
    unfold pointNonTors at hnt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnt
    obtain ⟨⟨hsq1, hcop1⟩, hor⟩ := hnt
    split at hor
    · rename_i hin
      have hmZ : toPoly t.M1 = (toPoly (t.M1.map Rat.num)).map (Int.castRingHom ℚ) :=
        (Kron.polyZ_map t.M1 (int_of_irredQ hM)).symm
      have hT := torsOracleF_spec (nfRedAt (M := t.M1) (t.M1.map Rat.num)) (searchCert f1 2)
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR)
        (ptHint t.M1 f B np maxOrd) (squarefreeCheck_sound hsq1) hcop1
      have h9 := (hT 1 (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ 2) (fun _ ↦ ⟨hβ0, hβev⟩)
        (fun _ _ _ ↦ Subsingleton.elim _ _)).2
      have hgl : gammaL (fun _ : Fin 1 ↦ α) (fun _ ↦ β) (fun _ ↦ 2) 1 = [(α, β, 2)] := by
        simp [gammaL]
      rw [hgl] at h9
      exact h9 hin N hN hP3
    · cases hor
  -- not elementary: the integrand of the logarithmic part
  have hsqL : Squarefree (toPoly fL) := by
    rw [hfLp]; exact ((PerfectField.separable_iff_squarefree.mpr hsqf).map).squarefree
  have hdegL : (toPoly fL).natDegree = fL.length - 1 := by
    rw [hfLp, natDegree_map, hlenL]; exact natDegree_of_last hlc
  have hyL : y ^ 2 = aeval x ((toPoly fL).map ι) := by rw [hfL, map_liftK_comp]; exact hy
  have hbf' : ∀ i, b' i ^ 2 = (toPoly fL).eval (a i) := fun i ↦ by
    rw [sq, hb'sq, hfLp, eval_map, aeval_def]
  have hlog := superLogP_sound hC x y hx ι fL (n := 2) (by norm_num) hsqL hdegL
    (by rw [hlenL]; exact hpd) (by rw [hlenL]; exact hcop) hyL hgen (ζ := (-1 : F))
    (IsPrimitiveRoot.neg_one 0 (by norm_num)) [[], liftK (K := F) Bq] [[], liftK (K := F) B₁q]
    (by simp) (by simp) a b' G (fun i ↦ by simp [hG]) ha hb'0 hbf' ℓ zz hz hnt'
  -- the decomposition
  have hint : integrandE ι x y fL [[], liftK (K := F) Bq] [[], liftK (K := F) B₁q] a G =
      (aeval x ((toPoly Bq).map (algebraMap ℚ Kc)) +
        aeval x ((toPoly B₁q).map (algebraMap ℚ Kc)) /
          aeval x ((toPoly f).map (algebraMap ℚ Kc)) +
        ∑ i, algebraMap Kc E (ι (c i)) / (x - algebraMap Kc E (ι (a i)))) * y := by
    unfold integrandE exC
    simp only [evalE_two, hG, map_liftK_comp, hfL]
    simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, Polynomial.map_C, aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [add_mul, add_mul, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  set v : E := aeval x ((toPoly Wq).map (algebraMap ℚ Kc)) /
    aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ 1 with hv
  set r : E := aeval x ((toPoly (A.getD 0 [])).map (algebraMap ℚ Kc)) /
    aeval x ((toPoly D).map (algebraMap ℚ Kc)) with hr
  have hdecomp : (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) =
      integrandE ι x y fL [[], liftK (K := F) Bq] [[], liftK (K := F) B₁q] a G + (v′ + r) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, ← hA1, hk, hint]
    simp only [pow_one]
    ring
  have hin : HasElementaryIntegralIn (v′ + r) := hasElementaryIntegralIn_ratKc hC x hx _ _
    ((Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr hD0) v
  rw [hdecomp]
  intro hh
  have h10 := hh.sub_in hin
  rw [add_sub_cancel_right] at h10
  exact hlog h10

end FrontT

end Sup
