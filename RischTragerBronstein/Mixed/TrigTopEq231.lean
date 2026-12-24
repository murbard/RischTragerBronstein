import RischTragerBronstein.Mixed.TrigTopCore231

/-!
# The equations `y′ + i n u′ y = c` over the last generator of a tower (a231)

`u = ∑ bⱼ tₖʲ` a polynomial in the last generator `tₖ` of a realization of height `k + 1`, with
coefficients codes of level `k` (`bn`), whose derivative has positive degree in `tₖ` (`degOK`).
For an integer `n ≠ 0` and `A`, `D` polynomials in `tₖ` with pair coefficients (`D ≠ 0`):

`MTower.rdeTop_iff`: `y′ + κ n u′ y = A / D` has a solution in `F (k+1)` **iff** `rdeTop`
succeeds — in every realization whose level `k` is certified. The equation is in the
non-cancellation case, so the solver divides from the top; at an exponential level `tₖ = exp a`
the hypothesis at the place `tₖ = 0` (no `e ≠ 0` in `F k` with `e′ + (κ n b₀′ − r a′) e = 0`,
`r > 0`) follows from the certificate of the level: `b₀ + μ a` with `μ = κ r / n` would have a
derivative that is a constant multiple of a logarithmic derivative, and such a `μ` is rational
(`pldX_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

section Defs

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- The code of `κ n u′`, a polynomial in `tₖ` with pair coefficients. -/
def gCode (k : ℕ) (bn : GPoly (LC k)) (n : ℤ) : GPoly (LC k × LC k) :=
  embIm (MO Fc ks k) (mcst Fc ks k n)
    (GPoly.derivT (MO Fc ks k) (wKC (MO Fc ks k) (ks k)) bn)

/-- `u′` has positive degree in `tₖ`. -/
def degOK (k : ℕ) (bn : GPoly (LC k)) : Bool :=
  decide (2 ≤ (GPoly.trim (MO Fc ks k)
    (GPoly.derivT (MO Fc ks k) (wKC (MO Fc ks k) (ks k)) bn)).length)

/-- **The solver of `y′ + κ n u′ y = A / D`** over the last generator. -/
def rdeTop (k : ℕ) (bn : GPoly (LC k)) (n : ℤ) (A D : GPoly (LC k × LC k)) :
    Option (GPoly (LC k × LC k)) :=
  match ks k with
  | .prim η => RTB231.rdeP (MO Fc ks k).cplx (embRe (MO Fc ks k) (wKC (MO Fc ks k) (.prim η)))
      (gCode Fc ks k bn n) A D
  | .exp a => RTB231.rdeE (MO Fc ks k).cplx ((MO Fc ks k).deriv a, (MO Fc ks k).zero)
      (embRe (MO Fc ks k) (wKC (MO Fc ks k) (.exp a))) (gCode Fc ks k bn n) A D

end Defs

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

lemma toPoly_gCode (k : ℕ) (h : T.Tr k) (κ : Cc) (hκ : κ ^ 2 = -1) (bn : GPoly (LC k)) (n : ℤ) :
    GPoly.toPoly (T.MC k h κ hκ) (gCode Fc ks k bn n) =
      C (algebraMap Cc (T.F k) κ * ((n : ℚ) : T.F k)) *
        implicitDeriv (GPoly.toPoly (T.MP k h) (wKC (MO Fc ks k) (ks k)))
          (GPoly.toPoly (T.MP k h) bn) := by
  rw [gCode, T.toPoly_embIm, T.sem_mcst, GPoly.toPoly_derivT]

lemma natDegree_gCode (k : ℕ) (h : T.Tr k) (κ : Cc) (hκ : κ ^ 2 = -1) (bn : GPoly (LC k))
    (hdb : degOK Fc ks k bn = true) (n : ℤ) (hn : n ≠ 0) :
    1 ≤ (GPoly.toPoly (T.MC k h κ hκ) (gCode Fc ks k bn n)).natDegree := by
  have hκ0 : algebraMap Cc (T.F k) κ ≠ 0 := by
    rw [_root_.map_ne_zero]
    intro h0
    rw [h0] at hκ
    norm_num at hκ
  have hn0 : ((n : ℚ) : T.F k) ≠ 0 := by exact_mod_cast hn
  rw [T.toPoly_gCode, natDegree_C_mul (mul_ne_zero hκ0 hn0), ← GPoly.toPoly_derivT]
  simp only [degOK, decide_eq_true_eq] at hdb
  have hne : GPoly.trim (MO Fc ks k)
      (GPoly.derivT (MO Fc ks k) (wKC (MO Fc ks k) (ks k)) bn) ≠ [] := fun h0 ↦ by
    rw [h0] at hdb; simp at hdb
  obtain ⟨hm, -, -⟩ := GPoly.natDegree_toPoly_of_trim_ne_nil (T.MP k h) hne
  omega

set_option maxHeartbeats 1600000 in
/-- **The top-level equations are decided**, in every realization. -/
theorem rdeTop_iff (k : ℕ) (hM : T.MixHyp (k + 1))
    (hck : ∀ a, ks k = .exp a →
      ∀ u ∈ mrel Fc ks k ((MO Fc ks k).deriv a :: gensDC Fc ks k), u.getD 0 0 = 0)
    (κ : Cc) (hκ : κ ^ 2 = -1) (bn : GPoly (LC k)) (hdb : degOK Fc ks k bn = true)
    (n : ℤ) (hn : n ≠ 0) (A D : GPoly (LC k × LC k))
    (hD0 : GPoly.toPoly (T.MC k hM.tr.of_succ κ hκ) D ≠ 0) :
    (∃ y : L, y ∈ T.F (k + 1) ∧
      y′ + aeval (T.ts k) (GPoly.toPoly (T.MC k hM.tr.of_succ κ hκ) (gCode Fc ks k bn n)) * y =
        aeval (T.ts k) (GPoly.toPoly (T.MC k hM.tr.of_succ κ hκ) A) /
          aeval (T.ts k) (GPoly.toPoly (T.MC k hM.tr.of_succ κ hκ) D)) ↔
      (rdeTop Fc ks k bn n A D).isSome = true := by
  classical
  have hk : T.Tr k := hM.tr.of_succ
  have htr : Transcendental (T.F k) (T.ts k) := hM.tr k (by omega)
  have hkn : k < T.n := T.lt_of_transcendental htr
  have hsemM : ∀ a, (((T.MP k hk).sem a : T.F k) : L) = T.ev k a := T.sem_MP k hk
  set O := MO Fc ks k with hO
  set M := T.MP k hk with hMdef
  set M₂ := T.MC k hk κ hκ with hM₂
  set t := T.ts k with htdef
  have hg := T.natDegree_gCode k hk κ hκ bn hdb n hn
  have hGp := T.toPoly_gCode k hk κ hκ bn n
  set g := gCode Fc ks k bn n with hgdef
  rcases hka : ks k with η | a
  · -- a primitive level
    simp only [rdeTop, hka]
    set ηv := M.sem η with hηv
    have ht' : t′ = algebraMap (T.F k) L ηv := by
      rw [htdef, T.ht k hkn, hka]
      exact (hsemM η).symm
    have hw : t′ = aeval t (C ηv) := by rw [aeval_C, ht']
    have hWp : GPoly.toPoly M₂ (embRe O (wKC O (.prim η))) = C ηv := by
      rw [hM₂, T.toPoly_embRe]
      simp [wKC, hηv, hMdef]
    letI := algebraAdjoinSimple (F := T.F k) t
    letI dP : Differential (T.F k)[X] := polynomialOfDeriv (C ηv)
    letI : Differential (T.F k)⟮t⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple t _ hw)
    haveI hFR : IsFractionRing (T.F k)[X] (T.F k)⟮t⟯ := isFractionRing_adjoin_simple t htr
    haveI hDAL : DifferentialAlgebra (T.F k)[X] (T.F k)⟮t⟯ :=
      differentialAlgebra_adjoin_simple t _ hw
    have hDW : ∀ P : (T.F k)[X], P′ = implicitDeriv (GPoly.toPoly M₂ (embRe O (wKC O (.prim η)))) P :=
      fun P ↦ by rw [hWp]; rfl
    have hφ : ∀ P : (T.F k)[X], (((algebraMap (T.F k)[X] (T.F k)⟮t⟯ P) : (T.F k)⟮t⟯) : L) =
        aeval t P := fun P ↦ algebraMap_adjoinSimple t P
    have hnormAll : ∀ p : (T.F k)[X], Irreducible p → ¬p ∣ p′ := fun p hp h ↦
      T.normal_prim k htr hka p hp (by
        rw [T.wPoly_prim hkn hka, ← T.sem_MP_F k hk]
        exact h)
    have hder : ∀ P : (T.F k)[X], (P′).natDegree ≤ P.natDegree := fun P ↦
      Tower.natDegree_implicitDeriv_C_le ηv P
    constructor
    · rintro ⟨y, hyF, hy⟩
      set y₂ : (T.F k)⟮t⟯ := ⟨y, (T.mem_F_succ).mp hyF⟩ with hy₂
      refine RTB231.rdeP_complete M₂ _ g A D hDW hnormAll hder hg hD0 y₂ (Subtype.ext ?_)
      rw [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_div, hφ,
        hφ, hφ]
      exact hy
    · intro h
      obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp h
      have hs := RTB231.rdeP_sound (K₂ := (T.F k)⟮t⟯) M₂ _ g A D hDW hD0 hY
      obtain ⟨z, hz⟩ : ∃ z : (T.F k)⟮t⟯, z = algebraMap (T.F k)[X] (T.F k)⟮t⟯ (GPoly.toPoly M₂ Y) /
        algebraMap (T.F k)[X] (T.F k)⟮t⟯ (GPoly.toPoly M₂ D) := ⟨_, rfl⟩
      rw [← hz] at hs
      refine ⟨(z : L), (T.mem_F_succ).mpr z.2, ?_⟩
      have := congrArg Subtype.val hs
      rw [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_div, hφ,
        hφ, hφ] at this
      exact this
  · -- an exponential level
    simp only [rdeTop, hka]
    set ηv : T.F k := (M.sem a)′ with hηv
    have ht0 : t ≠ 0 := T.hts0 k hkn a hka
    have htraw : t′ = (T.ev k a)′ * t := by
      rw [htdef, T.ht k hkn, hka]
      rfl
    have hηE : algebraMap (T.F k) L ηv = (T.ev k a)′ := by
      rw [← hsemM a]
      rfl
    have ht' : t′ = algebraMap (T.F k) L ηv * t := by rw [htraw, hηE]
    have hw : t′ = aeval t (C ηv * X) := by rw [map_mul, aeval_C, aeval_X, ht']
    have hsemη : M₂.sem (O.deriv a, O.zero) = ηv := by
      rw [hM₂, T.sem_MC, ← hMdef, M.sem_zero, mul_zero, add_zero, M.sem_deriv]
    have hWp : GPoly.toPoly M₂ (embRe O (wKC O (.exp a))) = C (M₂.sem (O.deriv a, O.zero)) * X := by
      rw [hsemη, hM₂, T.toPoly_embRe]
      simp only [wKC, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero]
      rw [← hMdef, M.sem_zero, M.sem_deriv, C_0, zero_add, mul_comm]
    letI := algebraAdjoinSimple (F := T.F k) t
    letI dP : Differential (T.F k)[X] := polynomialOfDeriv (C ηv * X)
    letI : Differential (T.F k)⟮t⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple t _ hw)
    haveI hFR : IsFractionRing (T.F k)[X] (T.F k)⟮t⟯ := isFractionRing_adjoin_simple t htr
    haveI hDAL : DifferentialAlgebra (T.F k)[X] (T.F k)⟮t⟯ :=
      differentialAlgebra_adjoin_simple t _ hw
    have hD₂ : ∀ P : (T.F k)[X], P′ = implicitDeriv (C (M₂.sem (O.deriv a, O.zero)) * X) P :=
      fun P ↦ by rw [hsemη]; rfl
    have hφ : ∀ P : (T.F k)[X], (((algebraMap (T.F k)[X] (T.F k)⟮t⟯ P) : (T.F k)⟮t⟯) : L) =
        aeval t P := fun P ↦ algebraMap_adjoinSimple t P
    have hnorm' : ∀ p : (T.F k)[X], p.Monic → Irreducible p → p ≠ X → ¬p ∣ p′ :=
      fun p hm hp hpX hdvd ↦ T.normal_exp k htr hka p hp
        (fun hX ↦ hpX (eq_of_monic_of_associated hm monic_X
          (associated_of_dvd_dvd (irreducible_X.dvd_symm hp hX) hX))) (by
        rw [T.wPoly_exp hkn hka, ← T.sem_MP_F k hk]
        exact hdvd)
    constructor
    · rintro ⟨y, hyF, hy⟩
      set y₂ : (T.F k)⟮t⟯ := ⟨y, (T.mem_F_succ).mp hyF⟩ with hy₂
      refine RTB231.rdeE_complete M₂ _ _ hWp hD₂ hnorm' g A D hg ?_ hD0 y₂ (Subtype.ext ?_)
      · -- the place `t = 0`
        intro r hr e he h0
        have hWr : GPoly.toPoly M (wKC O (ks k)) = C ηv * X := by
          rw [hka]
          simp only [wKC, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero]
          rw [M.sem_zero, M.sem_deriv, C_0, zero_add, mul_comm]
        have hc0 : (GPoly.toPoly M₂ g).coeff 0 =
            algebraMap Cc (T.F k) κ * ((n : ℚ) : T.F k) * (M.sem (bn.getD 0 O.zero))′ := by
          rw [hGp, coeff_C_mul, hWr, coeff_implicitDeriv_C_mul_X,
            Tower.NestP.coeff_toPoly_getD' M bn 0, Nat.cast_zero, zero_mul, mul_zero, add_zero]
        rw [hc0, hsemη] at h0
        set V := bn.getD 0 O.zero with hV
        have hK : ∀ c : Cc, (algebraMap Cc L c)′ = 0 := fun c ↦ by
          rw [deriv_algebraMap, T.hC, map_zero]
        have hnC : (n : Cc) ≠ 0 := by exact_mod_cast hn
        have hnL : (n : L) ≠ 0 := by exact_mod_cast hn
        have heL : (e : L) ≠ 0 := fun h ↦ he (Subtype.ext h)
        have hκL : algebraMap Cc L κ ^ 2 = -1 := by rw [← map_pow, hκ, map_neg, map_one]
        have h0L : (e : L)′ + (algebraMap Cc L κ * (n : L) * (T.ev k V)′ -
            (r : L) * (T.ev k a)′) * (e : L) = 0 := by
          have h1 := congrArg Subtype.val h0
          push_cast at h1
          have h2 : ((ηv : T.F k) : L) = (T.ev k a)′ := hηE
          rw [T.coe_deriv, T.coe_deriv, hsemM, h2] at h1
          exact h1
        obtain ⟨q, -, hq⟩ := T.pldX_spec k hM.mono (hck a hka) V (κ * (r : Cc) / (n : Cc))
          ({0} : Finset ℕ) (fun _ ↦ κ / (n : Cc)) (fun _ ↦ (e : L))
          (fun _ _ ↦ ⟨e.2, heL⟩) (by
            rw [Finset.sum_singleton, map_add, Derivation.leibniz, hK, smul_zero, add_zero,
              smul_eq_mul, logDeriv]
            have hμ : algebraMap Cc L (κ * (r : Cc) / (n : Cc)) * (n : L) =
                algebraMap Cc L κ * (r : L) := by
              rw [← map_intCast (algebraMap Cc L) n, ← map_natCast (algebraMap Cc L) r, ← map_mul,
                ← map_mul]
              congr 1
              field_simp
            have hc : (n : L) * algebraMap Cc L (κ / (n : Cc)) = algebraMap Cc L κ := by
              rw [← map_intCast (algebraMap Cc L) n, ← map_mul]
              congr 1
              field_simp
            have hdiv : (e : L) * ((e : L)′ / (e : L)) = (e : L)′ := by field_simp
            apply mul_left_cancel₀ (mul_ne_zero hnL heL)
            linear_combination ((e : L) * (T.ev k a)′) * hμ - ((e : L) * ((e : L)′ / (e : L))) * hc
              - algebraMap Cc L κ * hdiv - algebraMap Cc L κ * h0L
              + ((n : L) * (T.ev k V)′ * (e : L)) * hκL)
        have hrC : (r : Cc) ≠ 0 := by exact_mod_cast hr.ne'
        refine no_rat_sqrt hκ (q * n / r) ?_
        push_cast
        rw [← hq]
        field_simp
      · rw [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_div, hφ,
          hφ, hφ]
        exact hy
    · intro h
      obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp h
      have hs := RTB231.rdeE_sound (K₂ := (T.F k)⟮t⟯) M₂ _ _ hWp hD₂ g A D hD0 hY
      obtain ⟨z, hz⟩ : ∃ z : (T.F k)⟮t⟯, z = algebraMap (T.F k)[X] (T.F k)⟮t⟯ (GPoly.toPoly M₂ Y) /
        algebraMap (T.F k)[X] (T.F k)⟮t⟯ (GPoly.toPoly M₂ D) := ⟨_, rfl⟩
      rw [← hz] at hs
      refine ⟨(z : L), (T.mem_F_succ).mpr z.2, ?_⟩
      have := congrArg Subtype.val hs
      rw [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_div, hφ,
        hφ, hφ] at this
      exact this

end MTower

end Curves.MT
