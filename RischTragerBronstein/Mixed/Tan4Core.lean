import RischTragerBronstein.Mixed.Tan4Residue

/-!
# The two answers at the top of `C(x)(v)(τ₁)(τ₂)`

* `restrictT`: a model whose values lie in a derivation-closed intermediate field `T` is a model
  of `T`;
* `models3`: the models of `R(x)`, `R(x)(v)`, `R(x)(v)(τ₁)` in a differential field with the
  tower of `tower_cert`, their values in the levels;
* **`nCore`**: an integrand `tf` with `nTest = true` (a non-constant residue at a factor of its
  denominator in `τ₂`) has no Liouville form over `C(x)(v)(τ₁)(τ₂)` (`res_core`);
* **`t4_not`**: hence, in a differential field generated over its constants by `x`, `v`, `τ₁`,
  `τ₂`, it has no elementary integral (the strong Liouville theorem);
* **`t4_el`**: a candidate checked by `gCheck` over the model of the four levels proves that it
  has one.
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace T4

open GenAnti GPoly

/-! ### Restricting a model to an intermediate field -/

section Restrict

variable {α : Type*} {O : COps α} {F E : Type*} [Field F] [Field E] [Algebra F E]
  [Differential F] [Differential E] [DifferentialAlgebra F E]

/-- A model whose values lie in a derivation-closed intermediate field is a model of it. -/
noncomputable def restrictT (T : IntermediateField F E) (hcl : DerivClosed T) (M : CField α E O)
    (hT : ∀ c, M.sem c ∈ T) :
    @CField α T _ (differentialOfDerivClosed hcl) O :=
  letI := differentialOfDerivClosed hcl
  { sem := fun c ↦ ⟨M.sem c, hT c⟩
    sem_zero := Subtype.ext M.sem_zero
    sem_one := Subtype.ext M.sem_one
    sem_add := fun a b ↦ Subtype.ext (show M.sem (O.add a b) = M.sem a + M.sem b from M.sem_add a b)
    sem_neg := fun a ↦ Subtype.ext (show M.sem (O.neg a) = -M.sem a from M.sem_neg a)
    sem_mul := fun a b ↦ Subtype.ext (show M.sem (O.mul a b) = M.sem a * M.sem b from M.sem_mul a b)
    sem_inv := fun a ↦ Subtype.ext (show M.sem (O.inv a) = (M.sem a)⁻¹ from M.sem_inv a)
    sem_deriv := fun a ↦ Subtype.ext (show M.sem (O.deriv a) = (M.sem a)′ from M.sem_deriv a)
    sem_natCast := fun n ↦ Subtype.ext (show M.sem (O.natCast n) = (n : E) from M.sem_natCast n)
    isZero_iff := fun a ↦ by
      rw [M.isZero_iff]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩ }

lemma sem_restrictT (T : IntermediateField F E) (hcl : DerivClosed T) (M : CField α E O)
    (hT : ∀ c, M.sem c ∈ T) (c : α) :
    letI := differentialOfDerivClosed hcl
    ((restrictT T hcl M hT).sem c : E) = M.sem c := rfl

end Restrict

/-! ### Expressions under a morphism -/

lemma ME_ev_map {L L' : Type*} [Field L] [Differential L] [CharZero L] [Field L']
    [Differential L'] [CharZero L'] (ψ : L →+* L') (g : ℕ → L) :
    ∀ e : ME, e.ev (fun n ↦ ψ (g n)) = ψ (e.ev g)
  | .atom _ => rfl
  | .cst q => by simp [ME.ev]
  | .add a b => by simp [ME.ev, ME_ev_map ψ g a, ME_ev_map ψ g b]
  | .mul a b => by simp [ME.ev, ME_ev_map ψ g a, ME_ev_map ψ g b]
  | .neg a => by simp [ME.ev, ME_ev_map ψ g a]
  | .inv a => by simp [ME.ev, ME_ev_map ψ g a]

/-! ### The models of the three levels below the top -/

section Models3

variable {R : Type} [Field R] [DecidableEq R] [CharZero R]
variable {E : Type} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

lemma toPoly_two {α : Type*} {O : COps α} (M : CField α E O) (a b : α) (t : E) :
    (GPoly.toPoly M [a, b]).eval t = M.sem a + t * M.sem b := by
  simp only [GPoly.toPoly_cons, GPoly.toPoly_nil, eval_add, eval_C, eval_mul, eval_X, mul_zero,
    add_zero]

lemma g4_ne (x v t₁ κ t₂ : E) (n : ℕ) (h4 : n ≠ 4) :
    g4 x v t₁ κ t₂ n = if n = 2 then t₁ else g2 x v κ n := by
  simp [g4, h4]

set_option maxHeartbeats 1600000 in
-- three steps of `stepMod`
/-- **The models of `R(x)`, `R(x)(v)`, `R(x)(v)(τ₁)`** in a differential field with the tower of
`tower_cert`, their values in `C(x)(v)(τ₁)`: the atoms, the rational constants, and the code of
`(i b₂)′`. -/
theorem models3 (ι : R →+* constants E) (iR : R) (x κ : E) (hx : x′ = 1)
    (hι : ((ι iR : constants E) : E) = κ)
    (pq : CPoly ℚ) (v : E) (hv : v′ = aeval x (CPoly.toPoly (CPoly.deriv pq)) * v)
    (t₁ : E) (tb₁ : ME) (ht₁ : t₁′ = (κ * tb₁.ev (g2 x v κ))′ * t₁)
    (htrv : Transcendental (Fl x []) v) (htr1 : Transcendental (Fl x [v]) t₁) :
    ∃ M : CField (GFrac (GFrac (GFrac R))) E (O3 iR pq tb₁),
      (∀ c, M.sem c ∈ Fl x [t₁, v]) ∧
      (∀ n, M.sem (at3 iR pq n) = if n = 2 then t₁ else g2 x v κ n) ∧
      (∀ r : ℚ, M.sem (cstC pq r) = (r : E)) ∧
      (∀ tb : ME, M.sem (lift (O2 pq) (etaC iR pq tb)) = (κ * tb.ev (g2 x v κ))′) := by
  set M1 := mod1 ι x hx with hM1
  have hT1 : ∀ c, M1.sem c ∈ Fl x [] := mem_mod1 ι x hx
  have ht2 : v′ = (GPoly.toPoly M1 (w2 (R := R) pq)).eval v := by
    rw [w2, toPoly_two, M1.sem_zero, hM1, sem_a1d, hv]
    ring
  have htr2 := htr_of M1 (Fl x []) hT1 htrv
  set M2 := stepMod M1 (w2 (R := R) pq) v ht2 htr2 with hM2
  have hT2 : ∀ c, M2.sem c ∈ Fl x [v] :=
    mem_stepMod M1 _ v ht2 htr2 (Fl x []) (Fl x [v]) hT1 le_sup_left
      (mem_Fl_of_mem x [v] (List.mem_singleton_self _))
  have hat2 : ∀ n, M2.sem (at2 iR n) = g2 x v κ n := by
    intro n
    match n with
    | 0 =>
      rw [at2, hM2, sem_lift, hM1, sem_mod1_tv]
      rfl
    | 1 =>
      rw [at2, hM2, sem_tv]
      rfl
    | n + 2 =>
      have h2 : at2 iR (n + 2) = lift (O1 R) (lift (O0 R) iR) := rfl
      rw [h2, hM2, sem_lift, hM1, sem_mod1_lift, ← hι]
      rfl
  have hη : ∀ tb : ME, M2.sem (etaC iR pq tb) = (κ * tb.ev (g2 x v κ))′ := by
    intro tb
    rw [etaC, M2.sem_deriv, sem_comp M2 (at2 iR) (g2 x v κ) hat2]
    rfl
  have ht3 : t₁′ = (GPoly.toPoly M2 (w3 iR pq tb₁)).eval t₁ := by
    rw [w3, toPoly_two, M2.sem_zero, hη, ht₁]
    ring
  have htr3 := htr_of M2 (Fl x [v]) hT2 htr1
  set M3 := stepMod M2 (w3 iR pq tb₁) t₁ ht3 htr3 with hM3
  have hT3 : ∀ c, M3.sem c ∈ Fl x [t₁, v] :=
    mem_stepMod M2 _ t₁ ht3 htr3 (Fl x [v]) (Fl x [t₁, v]) hT2 le_sup_left
      (mem_Fl_of_mem x [t₁, v] (List.mem_cons_self))
  refine ⟨M3, hT3, ?_, ?_, ?_⟩
  · intro n
    by_cases h2 : n = 2
    · subst h2
      rw [at3, hM3, sem_tv]
      rfl
    · rw [if_neg h2]
      have : at3 iR pq n = lift (O2 pq) (at2 iR n) := by
        unfold at3
        split
        · exact absurd rfl h2
        · rfl
      rw [this, hM3, sem_lift, hat2]
  · intro r
    rw [cstC, hM3, sem_lift, hM2, sem_lift, hM1, sem_mod1_lift, map_ratCast]
    rfl
  · intro tb
    rw [hM3, sem_lift, hη]

end Models3

/-! ### The residue argument with the codes -/

section NCore2

variable {R : Type} [Field R] [DecidableEq R] [CharZero R]
variable {E : Type} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

lemma coeff0_toPoly {α : Type*} {K : Type*} [Field K] [Differential K] {O : COps α}
    (M : CField α K O) (p : GPoly α) : (GPoly.toPoly M p).coeff 0 = M.sem (p.headD O.zero) := by
  cases p with
  | nil => simp [M.sem_zero]
  | cons a p => simp [GPoly.toPoly_cons]

set_option maxHeartbeats 6400000 in
-- the certificate identities read in `C(x)(v)(τ₁)[τ₂]`, then `res_core`
/-- **No Liouville form**: an integrand `tf` (a tree over `x`, `v`, `τ₁`, `i`, `τ₂`) with
`nTest = true` is not `∑ cᵢ uᵢ′/uᵢ + w′` with constants `cᵢ` and `uᵢ`, `w` in
`C(x)(v)(τ₁)(τ₂)`. -/
theorem nCore (ι : R →+* constants E) (iR : R) (x κ : E) (hx : x′ = 1)
    (hι : ((ι iR : constants E) : E) = κ) (hκ : κ ^ 2 = -1)
    (pq : CPoly ℚ) (hpq : CPoly.toPoly (CPoly.deriv pq) ≠ 0)
    (v : E) (hv0 : v ≠ 0) (hv : v′ = aeval x (CPoly.toPoly (CPoly.deriv pq)) * v)
    (l₁ l₂ : List (CPoly ℚ)) (t₁ t₂ : E) (ht₁0 : t₁ ≠ 0) (ht₂0 : t₂ ≠ 0)
    (ht₁ : t₁′ = κ * (Uni.evV (algebraMap ℚ E) x v l₁)′ * t₁)
    (ht₂ : t₂′ = κ * (Uni.evV (algebraMap ℚ E) x v l₂)′ * t₂)
    (hcert : indOK (Uni.dVx (CPoly.deriv pq) 0 l₁) (Uni.dVx (CPoly.deriv pq) 0 l₂) = true)
    (tb₁ tb₂ : ME) (hb₁ : tb₁.ev (g2 x v κ) = Uni.evV (algebraMap ℚ E) x v l₁)
    (hb₂ : tb₂.ev (g2 x v κ) = Uni.evV (algebraMap ℚ E) x v l₂)
    (tf : ME) (cc : NCert (GFrac (GFrac (GFrac R)))) (hN : nTest iR pq tb₁ tb₂ tf cc = true)
    {ιs : Type*} (s : Finset ιs) (c : ιs → E) (u : ιs → E)
    (hu : ∀ i ∈ s, u i ∈ Fl x [t₂, t₁, v] ∧ u i ≠ 0) (hc : ∀ i ∈ s, (c i)′ = 0)
    (w : E) (hw : w ∈ Fl x [t₂, t₁, v])
    (h : tf.ev (g4 x v t₁ κ t₂) = ∑ i ∈ s, c i * logDeriv (u i) + w′) : False := by
  classical
  have hκ' : κ′ = 0 := by rw [← hι]; exact (ι iR).2
  obtain ⟨-, hcl2, htrv, htr1, htr2⟩ := tower_cert x hx κ hκ hκ' pq hpq v hv0 hv l₁ l₂ t₁ t₂
    ht₁0 ht₂0 ht₁ ht₂ hcert
  have hd : ∀ e : E, (κ * e)′ = κ * e′ := fun e ↦ by
    rw [Derivation.leibniz, hκ', smul_zero, add_zero, smul_eq_mul]
  have ht₁' : t₁′ = (κ * tb₁.ev (g2 x v κ))′ * t₁ := by rw [ht₁, hb₁, hd]
  obtain ⟨M3, hT3, hat3, hcst, hηc⟩ := models3 ι iR x κ hx hι pq v hv t₁ tb₁ ht₁' htrv htr1
  set T := Fl x [t₁, v] with hTdef
  letI : Differential T := differentialOfDerivClosed hcl2
  haveI : DifferentialAlgebra T E := differentialAlgebra_of_derivClosed hcl2
  haveI : CharZero T := ⟨fun a b hab ↦ by exact_mod_cast congrArg Subtype.val hab⟩
  set MT := restrictT T hcl2 M3 hT3 with hMT
  have hsemT : ∀ c, ((MT.sem c : T) : E) = M3.sem c := fun c ↦ rfl
  have hcoe : ∀ a : T, algebraMap T E a = (a : E) := fun a ↦ rfl
  -- evaluation at `τ₂`
  have hinj : Function.Injective (aeval t₂ : T[X] →ₐ[T] E) :=
    transcendental_iff_injective.mp htr2
  set ev : T[X] →+* E := (aeval t₂ : T[X] →ₐ[T] E).toRingHom with hev
  have hevp : ∀ p, ev (GPoly.toPoly MT p) = 0 → GPoly.toPoly MT p = 0 := fun p h0 ↦
    hinj (by rw [map_zero]; exact h0)
  have hevC : ∀ a : T, ev (Polynomial.C a) = (a : E) := fun a ↦ by
    rw [hev]
    exact aeval_C _ _
  have hevX : ev X = t₂ := by rw [hev]; exact aeval_X _
  have hone : GPoly.toPoly MT [(O3 iR pq tb₁).one] = 1 := by
    simp [GPoly.toPoly_cons, MT.sem_one]
  have hatP : ∀ n, GPoly.toPoly MT (atP iR pq tb₁ n).2 ≠ 0 ∧
      g4 x v t₁ κ t₂ n = ev (GPoly.toPoly MT (atP iR pq tb₁ n).1) /
        ev (GPoly.toPoly MT (atP iR pq tb₁ n).2) := by
    intro n
    unfold atP
    split_ifs with h4
    · subst h4
      refine ⟨by rw [hone]; exact one_ne_zero, ?_⟩
      rw [hone, map_one, div_one]
      simp [GPoly.toPoly_cons, MT.sem_zero, MT.sem_one, hevX, g4]
    · refine ⟨by rw [hone]; exact one_ne_zero, ?_⟩
      rw [hone, map_one, div_one, g4_ne _ _ _ _ _ n h4, ← hat3 n]
      simp only [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, hevC]
      rfl
  have hcsP : ∀ q : ℚ, GPoly.toPoly MT (cstP iR pq tb₁ q).2 ≠ 0 ∧
      (q : E) = ev (GPoly.toPoly MT (cstP iR pq tb₁ q).1) /
        ev (GPoly.toPoly MT (cstP iR pq tb₁ q).2) := by
    intro q
    have hc1 : ∀ r : ℚ, GPoly.toPoly MT [cstC (R := R) pq r] = Polynomial.C (MT.sem (cstC pq r)) :=
      fun r ↦ by simp [GPoly.toPoly_cons]
    have hc2 : ∀ r : ℚ, ((MT.sem (cstC (R := R) pq r) : T) : E) = (r : E) := fun r ↦ by
      rw [hsemT, hcst]
    unfold cstP
    rw [hc1, hc1, hevC, hevC, hc2, hc2]
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · rw [Polynomial.C_eq_zero] at h0
      have h1 := congrArg Subtype.val h0
      rw [hc2] at h1
      have : ((q.den : ℚ) : E) ≠ 0 := by exact_mod_cast q.den_nz
      exact this h1
    · rw [Rat.cast_natCast, Rat.cast_intCast]
      exact Rat.cast_def q
  have hrd := rdC_spec MT ev hevp (atP iR pq tb₁) (cstP iR pq tb₁) (g4 x v t₁ κ t₂) hatP hcsP tf
  -- the certificate
  unfold nTest rd4 at hN
  simp only [nChk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hN
  generalize hBD : rdC (O3 iR pq tb₁) (atP iR pq tb₁) (cstP iR pq tb₁) tf = BD at hN hrd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hRm, hD⟩, hX⟩, hc0⟩, h0⟩, hc1⟩, h1⟩, hc2⟩, h2⟩, hr⟩, hdeg⟩ := hN
  have hnz : ∀ a, (O3 iR pq tb₁).isZero a = false → MT.sem a ≠ 0 := fun a ha h0 ↦ by
    rw [(MT.isZero_iff a).mpr h0] at ha
    exact Bool.noConfusion ha
  -- `η`
  set η : T := MT.sem (lift (O2 pq) (etaC iR pq tb₂)) with hηdef
  have hηE : (η : E) = κ * (Uni.evV (algebraMap ℚ E) x v l₂)′ := by
    rw [hηdef, hsemT, hηc, hb₂, hd]
  have hw4 : GPoly.toPoly MT (w4 iR pq tb₁ tb₂) = Polynomial.C η * X := by
    rw [w4, GPoly.toPoly_cons, GPoly.toPoly_cons, GPoly.toPoly_nil, MT.sem_zero, ← hηdef,
      map_zero, zero_add, mul_zero, add_zero, mul_comm]
  have hdT : ∀ p, GPoly.toPoly MT (derivT (O3 iR pq tb₁) (w4 iR pq tb₁ tb₂) p) =
      mapCoeffs (GPoly.toPoly MT p) + Polynomial.C η * X * derivative (GPoly.toPoly MT p) :=
    fun p ↦ by rw [toPoly_derivT, hw4, implicitDeriv_apply']
  set ℓ := MT.sem (lead (O3 iR pq tb₁) (trim (O3 iR pq tb₁) cc.sd)) with hℓ
  have hD' := (GPoly.isZero_iff MT _).mp hD
  rw [toPoly_sub, toPoly_shiftX, sub_eq_zero] at hD'
  have hsd0 : GPoly.toPoly MT cc.sd ≠ 0 := fun h0 ↦ by
    have := hnz _ hX
    rw [← coeff0_toPoly, h0, Polynomial.coeff_zero] at this
    exact this rfl
  have hℓ0 : ℓ ≠ 0 := lead_ne_zero MT hsd0
  have e0 := congChk_spec MT h0
  have e1 := congChk_spec MT h1
  have e2 := congChk_spec MT h2
  have er := remChk_spec MT hr
  simp only [toPoly_sub, toPoly_mul, toPoly_smul, hdT, toPoly_shiftX, GPoly.toPoly_cons,
    GPoly.toPoly_nil, mul_zero, add_zero, MT.sem_one, map_one, mul_one] at e0 e1 e2
  rw [toPoly_tTil, MT.sem_mul] at er
  have hadj : ∀ z ∈ Fl x [t₂, t₁, v], z ∈ (↥T)⟮t₂⟯ := by
    intro z hz
    let S : IntermediateField (constants E) E :=
      { ((↥T)⟮t₂⟯).toSubfield with
        algebraMap_mem' := fun r ↦ ((↥T)⟮t₂⟯).algebraMap_mem ⟨(r : E), const_mem_Fl x _ r.2⟩ }
    have hle : Fl x [t₂, t₁, v] ≤ S := by
      show Fl x [t₁, v] ⊔ (constants E)⟮t₂⟯ ≤ S
      refine sup_le (fun y hy ↦ ((↥T)⟮t₂⟯).algebraMap_mem ⟨y, hy⟩) ?_
      rw [adjoin_simple_le_iff]
      exact mem_adjoin_simple_self (↥T) t₂
    exact hle hz
  refine res_core (F := T) t₂ htr2 η (by rw [hcoe, hηE, ht₂])
    (fun z _ hz ↦ ⟨⟨z, const_mem_Fl x _ hz⟩, rfl⟩)
    (GPoly.toPoly MT BD.1) (GPoly.toPoly MT cc.sd) (GPoly.toPoly MT cc.u0)
    (GPoly.toPoly MT cc.u1) (GPoly.toPoly MT cc.u2) (GPoly.toPoly MT cc.Q0)
    (GPoly.toPoly MT cc.Q1) (GPoly.toPoly MT cc.Q2) (GPoly.toPoly MT cc.Qr)
    (GPoly.toPoly MT cc.Rm) cc.k cc.e0 cc.e1 cc.e2 cc.er ℓ (MT.sem cc.c0) (MT.sem cc.c1)
    (MT.sem cc.c2) hℓ0 (hnz _ hc0) (hnz _ hc1) (hnz _ hc2)
    (by rw [coeff0_toPoly]; exact hnz _ hX)
    (by linear_combination e0) (by linear_combination e1) (by linear_combination e2)
    (by linear_combination er)
    (degree_lt_of_trim_length_lt MT hdeg)
    (fun h0 ↦ by rw [(GPoly.isZero_iff MT _).mpr h0] at hRm; exact Bool.noConfusion hRm)
    s (fun i ↦ if hi : i ∈ s then (⟨c i, const_mem_Fl x _ (hc i hi)⟩ : T) else 0) u
    (fun i hi ↦ ⟨?_, (hu i hi).2⟩)
    (fun i hi ↦ by
      rw [dif_pos hi]
      exact Subtype.ext (hc i hi))
    w (hadj w hw) ?_
  · exact hadj _ (hu i hi).1
  · have hfe := hrd.2
    rw [hD', map_mul, map_pow, hevX] at hfe
    have hsum : ∑ i ∈ s, algebraMap T E
        (if hi : i ∈ s then (⟨c i, const_mem_Fl x _ (hc i hi)⟩ : T) else 0) * logDeriv (u i) =
        ∑ i ∈ s, c i * logDeriv (u i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [dif_pos hi]; rfl
    rw [hsum, ← h, hfe, mul_comm]
    rfl

end NCore2

/-! ### The two answers in the field of the integrand -/

section Answers

variable {R : Type} [Field R] [DecidableEq R] [CharZero R]
variable {L : Type} [Field L] [Differential L] [CharZero L]

attribute [local instance] constDiff constDA constCharZero

/-- The constants `R → C`, from a morphism to `L` with constant values. -/
noncomputable def toConst (ι : R →+* L) (hιc : ∀ r, (ι r)′ = 0) : R →+* constants L :=
  ι.codRestrict (constants L) hιc

/-- The operations of the four levels `R(x)(v)(τ₁)(τ₂)`. -/
abbrev O4 (iR : R) (pq : CPoly ℚ) (tb₁ tb₂ : ME) : COps (GFrac (GFrac (GFrac (GFrac R)))) :=
  (O3 iR pq tb₁).monomial (w4 iR pq tb₁ tb₂)

/-- The atoms at the four levels: `4 ↦ τ₂`, the others from the level below. -/
def at4 (iR : R) (pq : CPoly ℚ) (tb₁ : ME) (n : ℕ) : GFrac (GFrac (GFrac (GFrac R))) :=
  if n = 4 then tv (O3 iR pq tb₁) else lift (O3 iR pq tb₁) (at3 iR pq n)

set_option maxHeartbeats 3200000 in
-- the model of the four levels, then `gCheck_elementary`
/-- **The elementary side**: a candidate checked by `gCheck` over the model of
`R(x)(v)(τ₁)(τ₂)` proves that the integral is elementary. -/
theorem t4_el (ι : R →+* L) (hιc : ∀ r, (ι r)′ = 0) (iR : R) (x κ : L) (hx : x′ = 1)
    (hι : ι iR = κ) (hκ : κ ^ 2 = -1)
    (pq : CPoly ℚ) (hpq : CPoly.toPoly (CPoly.deriv pq) ≠ 0)
    (v : L) (hv0 : v ≠ 0) (hv : v′ = aeval x (CPoly.toPoly (CPoly.deriv pq)) * v)
    (l₁ l₂ : List (CPoly ℚ)) (t₁ t₂ : L) (ht₁0 : t₁ ≠ 0) (ht₂0 : t₂ ≠ 0)
    (ht₁ : t₁′ = κ * (Uni.evV (algebraMap ℚ L) x v l₁)′ * t₁)
    (ht₂ : t₂′ = κ * (Uni.evV (algebraMap ℚ L) x v l₂)′ * t₂)
    (hcert : indOK (Uni.dVx (CPoly.deriv pq) 0 l₁) (Uni.dVx (CPoly.deriv pq) 0 l₂) = true)
    (tb₁ tb₂ : ME) (hb₁ : tb₁.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l₁)
    (hb₂ : tb₂.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l₂)
    (A : GAnti) (tf : ME) (hA : gCheck (O4 iR pq tb₁ tb₂) (at4 iR pq tb₁) A tf = true) :
    HasElementaryIntegral (tf.ev (g4 x v t₁ κ t₂)) := by
  have hκ' : κ′ = 0 := by rw [← hι]; exact hιc iR
  obtain ⟨-, -, htrv, htr1, htr2⟩ := tower_cert x hx κ hκ hκ' pq hpq v hv0 hv l₁ l₂ t₁ t₂
    ht₁0 ht₂0 ht₁ ht₂ hcert
  have hd : ∀ e : L, (κ * e)′ = κ * e′ := fun e ↦ by
    rw [Derivation.leibniz, hκ', smul_zero, add_zero, smul_eq_mul]
  have ht₁' : t₁′ = (κ * tb₁.ev (g2 x v κ))′ * t₁ := by rw [ht₁, hb₁, hd]
  obtain ⟨M3, hT3, hat3, -, hηc⟩ := models3 (toConst ι hιc) iR x κ hx hι pq v hv t₁ tb₁ ht₁'
    htrv htr1
  have ht4 : t₂′ = (GPoly.toPoly M3 (w4 iR pq tb₁ tb₂)).eval t₂ := by
    rw [w4, toPoly_two, M3.sem_zero, hηc, hb₂, hd, ht₂]
    ring
  have htr4 := htr_of M3 (Fl x [t₁, v]) hT3 htr2
  set M4 := stepMod M3 (w4 iR pq tb₁ tb₂) t₂ ht4 htr4 with hM4
  have hat : ∀ n, M4.sem (at4 iR pq tb₁ n) = g4 x v t₁ κ t₂ n := by
    intro n
    unfold at4
    split_ifs with h4
    · subst h4
      rw [hM4, sem_tv]
      rfl
    · rw [hM4, sem_lift, hat3, g4_ne _ _ _ _ _ n h4]
  exact gCheck_elementary M4 (at4 iR pq tb₁) (g4 x v t₁ κ t₂) hat A tf hA

set_option maxHeartbeats 3200000 in
-- the strong Liouville theorem in an elementary extension, then `nCore` there
/-- **The not-elementary side**: in a differential field generated over its constants by `x`,
`v`, `τ₁`, `τ₂`, an integrand with `nTest = true` has no elementary integral. -/
theorem t4_not (ι : R →+* L) (hιc : ∀ r, (ι r)′ = 0) (iR : R) (x κ : L) (hx : x′ = 1)
    (hι : ι iR = κ) (hκ : κ ^ 2 = -1)
    (pq : CPoly ℚ) (hpq : CPoly.toPoly (CPoly.deriv pq) ≠ 0)
    (v : L) (hv0 : v ≠ 0) (hv : v′ = aeval x (CPoly.toPoly (CPoly.deriv pq)) * v)
    (l₁ l₂ : List (CPoly ℚ)) (t₁ t₂ : L) (ht₁0 : t₁ ≠ 0) (ht₂0 : t₂ ≠ 0)
    (ht₁ : t₁′ = κ * (Uni.evV (algebraMap ℚ L) x v l₁)′ * t₁)
    (ht₂ : t₂′ = κ * (Uni.evV (algebraMap ℚ L) x v l₂)′ * t₂)
    (hcert : indOK (Uni.dVx (CPoly.deriv pq) 0 l₁) (Uni.dVx (CPoly.deriv pq) 0 l₂) = true)
    (tb₁ tb₂ : ME) (hb₁ : tb₁.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l₁)
    (hb₂ : tb₂.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l₂)
    (gen : ∀ z : L, z ∈ Subfield.closure
      (insert x (insert v (insert t₁ (insert t₂ {c : L | c′ = 0})))))
    (tf : ME) (cc : NCert (GFrac (GFrac (GFrac R)))) (hN : nTest iR pq tb₁ tb₂ tf cc = true) :
    ¬HasElementaryIntegral (tf.ev (g4 x v t₁ κ t₂)) := by
  classical
  rintro ⟨E, _, _, _, _, hE, G, hG⟩
  have hcharE : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  set ψ := algebraMap L E with hψ
  have hψd : ∀ a : L, (ψ a)′ = ψ a′ := fun a ↦ deriv_algebraMap a
  have hψc : ∀ a : L, a′ = 0 → (ψ a)′ = 0 := fun a ha ↦ by rw [hψd, ha, map_zero]
  have hκ' : κ′ = 0 := by rw [← hι]; exact hιc iR
  -- the data in `E`
  have hιE : ∀ r, ((ψ.comp ι) r)′ = 0 := fun r ↦ hψc _ (hιc r)
  have hevV : ∀ l : List (CPoly ℚ), ψ (Uni.evV (algebraMap ℚ L) x v l) =
      Uni.evV (algebraMap ℚ E) (ψ x) (ψ v) l := fun l ↦ by
    rw [Uni.evV_map]
    congr 1
    exact RingHom.ext_rat _ _
  have hg2 : ∀ n, g2 (ψ x) (ψ v) (ψ κ) n = ψ (g2 x v κ n) := fun n ↦ by
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => rfl
  have hg4 : ∀ n, g4 (ψ x) (ψ v) (ψ t₁) (ψ κ) (ψ t₂) n = ψ (g4 x v t₁ κ t₂ n) := fun n ↦ by
    unfold g4
    split_ifs
    · rfl
    · rfl
    · exact hg2 n
  have hbE : ∀ (tb : ME) (l : List (CPoly ℚ)), tb.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l →
      tb.ev (g2 (ψ x) (ψ v) (ψ κ)) = Uni.evV (algebraMap ℚ E) (ψ x) (ψ v) l := fun tb l hb ↦ by
    rw [show g2 (ψ x) (ψ v) (ψ κ) = fun n ↦ ψ (g2 x v κ n) from funext hg2, ME_ev_map, hb,
      hevV]
  have htE : ∀ (t : L) (l : List (CPoly ℚ)), t′ = κ * (Uni.evV (algebraMap ℚ L) x v l)′ * t →
      (ψ t)′ = ψ κ * (Uni.evV (algebraMap ℚ E) (ψ x) (ψ v) l)′ * ψ t := fun t l ht ↦ by
    rw [hψd, ht, ← hevV, hψd, map_mul, map_mul]
  have hvE : (ψ v)′ = aeval (ψ x) (CPoly.toPoly (CPoly.deriv pq)) * ψ v := by
    rw [hψd, hv, map_mul, aeval_def, aeval_def, hom_eval₂]
    congr 2
    exact RingHom.ext_rat _ _
  -- the strong Liouville theorem
  obtain ⟨ιs, s, c, u, w, hdata, hw, heq⟩ := liouville_strong hE _ G hG
  -- `L` and the constant field land in `C(x)(v)(τ₁)(τ₂)`
  set Ftop := Fl (ψ x) [ψ t₂, ψ t₁, ψ v] with hFtop
  have hLin : ∀ a : L, ψ a ∈ Ftop := by
    intro a
    have hle : Subfield.closure (insert x (insert v (insert t₁ (insert t₂ {c : L | c′ = 0})))) ≤
        Ftop.toSubfield.comap ψ := by
      rw [Subfield.closure_le]
      intro z hz
      change ψ z ∈ Ftop
      rcases hz with h | h | h | h | hz
      · rw [h]; exact x_mem_Fl (ψ x) _
      · rw [h]; exact mem_Fl_of_mem (ψ x) _ (by simp)
      · rw [h]; exact mem_Fl_of_mem (ψ x) _ (by simp)
      · rw [h]; exact mem_Fl_of_mem (ψ x) _ (by simp)
      · exact const_mem_Fl (ψ x) _ (hψc z hz)
    exact hle (gen a)
  have hcf : ∀ z ∈ Differential.constField L E, z ∈ Ftop := by
    let N : IntermediateField L E := { Ftop.toSubfield with algebraMap_mem' := hLin }
    have : Differential.constField L E ≤ N :=
      adjoin_le_iff.mpr fun z hz ↦ const_mem_Fl (ψ x) _ hz
    exact fun z hz ↦ this hz
  refine nCore (toConst (ψ.comp ι) hιE) iR (ψ x) (ψ κ) (by rw [hψd, hx, map_one])
    (by change ψ (ι iR) = ψ κ; rw [hι]) (by rw [← map_pow, hκ, map_neg, map_one]) pq hpq (ψ v)
    ((map_ne_zero_iff _ ψ.injective).mpr hv0) hvE l₁ l₂ (ψ t₁) (ψ t₂)
    ((map_ne_zero_iff _ ψ.injective).mpr ht₁0) ((map_ne_zero_iff _ ψ.injective).mpr ht₂0)
    (htE t₁ l₁ ht₁) (htE t₂ l₂ ht₂) hcert tb₁ tb₂ (hbE tb₁ l₁ hb₁) (hbE tb₂ l₂ hb₂) tf cc hN s c u
    (fun i hi ↦ ⟨hcf _ (hdata i hi).2.1, (hdata i hi).2.2⟩) (fun i hi ↦ (hdata i hi).1) w
    (hcf _ hw) ?_
  rw [show g4 (ψ x) (ψ v) (ψ t₁) (ψ κ) (ψ t₂) = fun n ↦ ψ (g4 x v t₁ κ t₂ n) from funext hg4,
    ME_ev_map]
  exact heq

end Answers

end T4

end Differential
