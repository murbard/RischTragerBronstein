import RischTragerBronstein.Mixed.UnifiedExpSumBaseR2
import RischTragerBronstein.Mixed.MonoModels

/-!
# Four levels `C(x)(v)(τ₁)(τ₂)`: transcendence and the models of the codes

The field of `x/(2 + cos(eˣ) cos x)` after the reading through `τⱼ = exp(i bⱼ)` is
`C(x)(v)(τ₁)(τ₂)`, `v = exp a₁(x)`, `τⱼ′ = i bⱼ′ τⱼ` with `bⱼ ∈ ℚ[x, v]`: a tower of height 4,
outside `Tower.decide3`.

* `tower_trans`: in any differential field, `v` is transcendental over `C(x)`, `τ₁` over
  `C(x)(v)` and `τ₂` over `C(x)(v)(τ₁)` (`C` all the constants) when the characters `i b₁′`,
  `i b₂′` are independent over `ℤ` and no integer combination of them is an integer multiple
  `n a₁′`, `n ≠ 0` (the base `XB.BaseOK` of `C(x)(v)`, `XB.hom_zero_b` for the tower);
* `tower_cert`: the same from polynomial data: `a₁ ∈ ℚ[x]`, `bⱼ ∈ ℚ[x, v]` given by their
  coefficient lists, and a `2 × 2` minor certificate of the independence of `b₁′`, `b₂′`
  (`indOK`);
* the computable models of the codes of `R(x)`, `R(x)(v)`, `R(x)(v)(τ₁)` in the field
  (`CField.monomialVia`, `GenAnti.stepMod`), and the lemmas that their values lie in the levels.
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace T4

open XP XB

/-! ### Polynomials with coefficients in a level -/

section Gen

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

lemma eval_mem_of_coeff (T : IntermediateField K E) (P : E[X]) (hP : ∀ i, P.coeff i ∈ T)
    {t : E} (ht : t ∈ T) : P.eval t ∈ T := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ ↦ mul_mem (hP i) (pow_mem ht i)

lemma eq_zero_of_eval (T : IntermediateField K E) {t : E} (htr : Transcendental T t)
    (P : E[X]) (hP : ∀ i, P.coeff i ∈ T) (h : P.eval t = 0) : P = 0 := by
  have hl : P ∈ Polynomial.lifts (algebraMap T E) :=
    (Polynomial.lifts_iff_coeff_lifts P).mpr fun n ↦ ⟨⟨P.coeff n, hP n⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := hl
  rw [coe_mapRingHom] at hQ
  have h1 : aeval t Q = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hQ, h]
  have h2 : Q = 0 := by
    by_contra hne
    exact htr ⟨Q, hne, h1⟩
  rw [← hQ, h2, Polynomial.map_zero]

lemma toPoly_coeff_mem {α : Type*} [Differential E] {O : COps α} (M : CField α E O)
    (T : IntermediateField K E) (hT : ∀ c, M.sem c ∈ T) :
    ∀ (p : GPoly α) (i : ℕ), (GPoly.toPoly M p).coeff i ∈ T
  | [], i => by simp
  | c :: p, 0 => by simp [hT c]
  | c :: p, i + 1 => by
    rw [GPoly.toPoly_cons, coeff_add, coeff_C_succ, zero_add, coeff_X_mul]
    exact toPoly_coeff_mem M T hT p i

end Gen

/-! ### Transcendence -/

section Trans

variable {E : Type} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

variable (x : E)

set_option maxHeartbeats 1600000 in
-- the base `C(x)(v)` and the tower of two exponentials above it
/-- **The tower is a tower of transcendental monomials.** -/
theorem tower_trans (hx : x′ = 1) (v lv : E) (hv0 : v ≠ 0) (hv : v′ = lv * v)
    (hl : lv ∈ PX x) (hl0 : lv ≠ 0) (hlp : ∃ p ∈ PX x, p′ = lv)
    (t₁ l₁ t₂ l₂ : E)
    (hg : ∀ g ∈ [(t₂, l₂), (t₁, l₁)], g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 ∧ g.2 ∈ PXV x v ∧
      ∃ p ∈ RXV x v, p′ = g.2)
    (hspan : ∀ (c : List ℤ) (n : ℤ), lin [(t₂, l₂), (t₁, l₁)] c = n * lv → n = 0)
    (hind : Ind [(t₂, l₂), (t₁, l₁)]) :
    DerivClosed (Fl x [v]) ∧ DerivClosed (Fl x [t₁, v]) ∧
      Transcendental (Fl x []) v ∧ Transcendental (Fl x [v]) t₁ ∧
      Transcendental (Fl x [t₁, v]) t₂ := by
  classical
  obtain ⟨A, hAdef⟩ : ∃ A : AddSubgroup E, A = (XP.Vsp [(t₂, l₂), (t₁, l₁)]).toAddSubgroup :=
    ⟨_, rfl⟩
  have hAmem : ∀ μ ∈ A, ∃ c : List ℤ, μ = lin [(t₂, l₂), (t₁, l₁)] c := by
    intro μ hμ
    rw [hAdef] at hμ
    obtain ⟨c, -, hc⟩ := XP.exists_lin_of_mem_Vsp [(t₂, l₂), (t₁, l₁)] (y := μ) hμ
    exact ⟨c, hc.symm⟩
  have hgsV : ∀ g ∈ [(t₂, l₂), (t₁, l₁)], g.2 ∈ PXV x v := fun g hg' ↦ (hg g hg').2.2.1
  have hgenV : GenP x [(v, lv)] := fun g hg' ↦ by
    rw [List.mem_singleton.mp hg']
    exact ⟨hv0, hv, hl, hlp⟩
  have hB : BaseOK x [v] A :=
    { closed := derivClosed_Fl' x [(v, lv)] hgenV hx
      sub := fun μ hμ ↦ by
        obtain ⟨c, rfl⟩ := hAmem μ hμ
        exact PXV_le_Fl x v (lin_mem_PXV x v _ hgsV c)
      hom := fun μ hμ hμ0 e he heq ↦ by
        obtain ⟨c, rfl⟩ := hAmem μ hμ
        refine hom_expBase x hx v lv hv0 hv hl hl0 hlp _ (lin_mem_PXV x v _ hgsV c)
          (fun n hn ↦ ?_) e he heq
        have h2 := hspan c n hn
        rw [h2] at hn
        exact hμ0 (by rw [hn]; simp) }
  have hl₁A : l₁ ∈ A := by
    rw [hAdef]
    exact Submodule.subset_span (by simp)
  have hl₂A : l₂ ∈ A := by
    rw [hAdef]
    exact Submodule.subset_span (by simp)
  obtain ⟨ht₁0, ht₁, -, p₁, hp₁, hp₁'⟩ := hg (t₁, l₁) (by simp)
  obtain ⟨ht₂0, ht₂, -, -⟩ := hg (t₂, l₂) (by simp)
  have hgB : GenB x [v] A [(t₁, l₁)] := fun g hg' ↦ by
    rw [List.mem_singleton.mp hg']
    exact ⟨ht₁0, ht₁, hl₁A, p₁, RXV_le_Fl x v hp₁, hp₁'⟩
  have hcl1 : DerivClosed (Fl x [v]) := hB.closed
  have hcl2 : DerivClosed (Fl x [t₁, v]) := derivClosed_FlB hB [(t₁, l₁)] hgB
  -- `n l₁ ≠ 0`
  have hl₁n : ∀ n : ℕ, n ≠ 0 → (n : E) * l₁ ≠ 0 := fun n hn h0 ↦ by
    have := hind [0, (n : ℤ)] rfl (by rw [lin_cons, lin_cons, lin_nil]; push_cast; simp [h0])
      (n : ℤ) (by simp)
    exact hn (by exact_mod_cast this)
  refine ⟨hcl1, hcl2, transcendental_expBase x hx v lv hv0 hv hl hl0, ?_, ?_⟩
  · let _ : Differential (Fl x [v]) := differentialOfDerivClosed hcl1
    have _ : DifferentialAlgebra (Fl x [v]) E := differentialAlgebra_of_derivClosed hcl1
    have _ : CharZero (Fl x [v]) :=
      ⟨fun a b hab ↦ by exact_mod_cast congrArg Subtype.val hab⟩
    set η : Fl x [v] := ⟨l₁, hB.sub _ hl₁A⟩ with hη
    have ht' : t₁′ = algebraMap (Fl x [v]) E η * t₁ := ht₁
    refine transcendental_exponential η ht₁0 ht' fun n hn b hb ↦ ?_
    have hb' := congrArg Subtype.val hb
    rw [coe_deriv_of_derivClosed] at hb'
    refine Subtype.ext (hB.hom ((n : E) * l₁) (nmul_mem hl₁A n) (hl₁n n hn) b b.2 ?_)
    rw [hb']
    rfl
  · let _ : Differential (Fl x [t₁, v]) := differentialOfDerivClosed hcl2
    have _ : DifferentialAlgebra (Fl x [t₁, v]) E := differentialAlgebra_of_derivClosed hcl2
    have _ : CharZero (Fl x [t₁, v]) :=
      ⟨fun a b hab ↦ by exact_mod_cast congrArg Subtype.val hab⟩
    set η : Fl x [t₁, v] := ⟨l₂, base_le x [v] [t₁] (hB.sub _ hl₂A)⟩ with hη
    have ht' : t₂′ = algebraMap (Fl x [t₁, v]) E η * t₂ := ht₂
    refine transcendental_exponential η ht₂0 ht' fun n hn b hb ↦ ?_
    have hb' := congrArg Subtype.val hb
    rw [coe_deriv_of_derivClosed] at hb'
    refine Subtype.ext (hom_zero_b hB [(t₁, l₁)] hgB (ind_cons hind) ((n : E) * l₂)
      (nmul_mem hl₂A n)
      (by have := out_of_ind hind n (by exact_mod_cast hn); simpa using this) b b.2 ?_)
    rw [hb']
    rfl

end Trans


/-! ### The certificates: rational polynomials in `x` and `v` -/

section Cert

open CPoly

/-- The coefficient of `xᵃ vʲ`. -/
def cf (D : List (CPoly ℚ)) (j a : ℕ) : ℚ := (D.getD j []).getD a 0

/-- The positions of the coefficients. -/
def posL (D₁ D₂ : List (CPoly ℚ)) : List (ℕ × ℕ) :=
  (List.range (max D₁.length D₂.length)).flatMap fun j ↦
    (List.range (max (D₁.getD j []).length (D₂.getD j []).length)).map fun a ↦ (j, a)

/-- **A nonzero `2 × 2` minor**: `D₁`, `D₂` are linearly independent over `ℚ`. -/
def indOK (D₁ D₂ : List (CPoly ℚ)) : Bool :=
  (posL D₁ D₂).any fun p ↦ (posL D₁ D₂).any fun p' ↦
    cf D₂ p.1 p.2 * cf D₁ p'.1 p'.2 - cf D₁ p.1 p.2 * cf D₂ p'.1 p'.2 != 0

variable {E : Type} [Field E] [Differential E] [CharZero E]

lemma coeff_T2 (D : List (CPoly ℚ)) (j a : ℕ) : ((Uni.T2 D).coeff j).coeff a = cf D j a := by
  rw [Uni.T2_coeff, CPoly.coeff_toPoly]
  rfl

lemma ind_of_indOK (x v : E)
    (hinj : ∀ P : ℚ[X][X], eval₂ ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v P = 0 → P = 0)
    (D₁ D₂ : List (CPoly ℚ)) (hc : indOK D₁ D₂ = true) (c₁ c₂ : ℤ)
    (h : (c₂ : E) * Uni.evV (algebraMap ℚ E) x v D₂ + (c₁ : E) * Uni.evV (algebraMap ℚ E) x v D₁
      = 0) : c₁ = 0 ∧ c₂ = 0 := by
  obtain ⟨p, -, hp⟩ := List.any_eq_true.mp hc
  obtain ⟨p', -, hp'⟩ := List.any_eq_true.mp hp
  have hdet : cf D₂ p.1 p.2 * cf D₁ p'.1 p'.2 - cf D₁ p.1 p.2 * cf D₂ p'.1 p'.2 ≠ 0 := by
    simpa using hp'
  set Q : ℚ[X][X] := C (C (c₂ : ℚ)) * Uni.T2 D₂ + C (C (c₁ : ℚ)) * Uni.T2 D₁ with hQ
  have hQ0 : Q = 0 := hinj Q (by
    rw [hQ, eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, ← Uni.evV_T2, ← Uni.evV_T2]
    simpa using h)
  have hco : ∀ j a : ℕ, (c₂ : ℚ) * cf D₂ j a + (c₁ : ℚ) * cf D₁ j a = 0 := fun j a ↦ by
    have := congrArg (fun P : ℚ[X][X] ↦ (P.coeff j).coeff a) hQ0
    simp only [hQ, coeff_add, coeff_C_mul, Polynomial.coeff_zero] at this
    rw [coeff_T2, coeff_T2] at this
    exact this
  have h1 := hco p.1 p.2
  have h2 := hco p'.1 p'.2
  have hc2 : (c₂ : ℚ) = 0 := by
    have : (c₂ : ℚ) * (cf D₂ p.1 p.2 * cf D₁ p'.1 p'.2 - cf D₁ p.1 p.2 * cf D₂ p'.1 p'.2) = 0 := by
      linear_combination cf D₁ p'.1 p'.2 * h1 - cf D₁ p.1 p.2 * h2
    exact (mul_eq_zero.mp this).resolve_right hdet
  have hc1 : (c₁ : ℚ) = 0 := by
    have : (c₁ : ℚ) * (cf D₂ p.1 p.2 * cf D₁ p'.1 p'.2 - cf D₁ p.1 p.2 * cf D₂ p'.1 p'.2) = 0 := by
      linear_combination cf D₂ p.1 p.2 * h2 - cf D₂ p'.1 p'.2 * h1
    exact (mul_eq_zero.mp this).resolve_right hdet
  exact ⟨by exact_mod_cast hc1, by exact_mod_cast hc2⟩

attribute [local instance] constDiff constDA constCharZero

lemma SQ_le_PXV (x v : E) {z : E} (hz : z ∈ Uni.SQ ({x, v} : Set E)) : z ∈ PXV x v := by
  have hle : Uni.SQ ({x, v} : Set E) ≤ PXV x v := by
    rw [Uni.SQ, Subring.closure_le]
    rintro w ((rfl | rfl) | ⟨q, rfl⟩)
    · exact PX_le_PXV _ _ (Subring.subset_closure (Set.mem_insert _ _))
    · exact Subring.subset_closure (Set.mem_insert _ _)
    · exact PX_le_PXV _ _ (Subring.subset_closure
        (Set.mem_insert_of_mem _ (Differential.deriv_ratCast_L q)))
  exact hle hz

lemma SQ_le_RXV (x v : E) {z : E} (hz : z ∈ Uni.SQ ({x, v} : Set E)) : z ∈ RXV x v := by
  have hle : Uni.SQ ({x, v} : Set E) ≤ (RXV x v).toSubring := by
    rw [Uni.SQ, Subring.closure_le]
    rintro w ((rfl | rfl) | ⟨q, rfl⟩)
    · exact Subfield.subset_closure (Set.mem_insert _ _)
    · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact SubfieldClass.ratCast_mem (RXV x v) q
  exact hle hz

lemma hιQ : ∀ r : ℚ, (algebraMap ℚ E r)′ = 0 := fun r ↦ by
  rw [eq_ratCast]
  exact Differential.deriv_ratCast_L r

set_option maxHeartbeats 1600000 in
-- the characters `κ sⱼ`, `sⱼ` rational polynomials in `x`, `v`
/-- **The tower from polynomial data**: `v′ = a₁′ v` (`a₁ ∈ ℚ[x]`), `τⱼ′ = κ bⱼ′ τⱼ`
(`bⱼ ∈ ℚ[x, v]` given by its coefficient lists), `κ² = −1`, and the certificate `indOK` of
the independence of `b₁′`, `b₂′`. -/
theorem tower_cert (x : E) (hx : x′ = 1) (κ : E) (hκ : κ ^ 2 = -1) (hκ' : κ′ = 0)
    (pq : CPoly ℚ) (hpq : toPoly (CPoly.deriv pq) ≠ 0)
    (v : E) (hv0 : v ≠ 0) (hv : v′ = aeval x (toPoly (CPoly.deriv pq)) * v)
    (l₁ l₂ : List (CPoly ℚ)) (t₁ t₂ : E) (ht₁0 : t₁ ≠ 0) (ht₂0 : t₂ ≠ 0)
    (ht₁ : t₁′ = κ * (Uni.evV (algebraMap ℚ E) x v l₁)′ * t₁)
    (ht₂ : t₂′ = κ * (Uni.evV (algebraMap ℚ E) x v l₂)′ * t₂)
    (hcert : indOK (Uni.dVx (CPoly.deriv pq) 0 l₁) (Uni.dVx (CPoly.deriv pq) 0 l₂) = true) :
    DerivClosed (Fl x [v]) ∧ DerivClosed (Fl x [t₁, v]) ∧
      Transcendental (Fl x []) v ∧ Transcendental (Fl x [v]) t₁ ∧
      Transcendental (Fl x [t₁, v]) t₂ := by
  set lv := aeval x (toPoly (CPoly.deriv pq)) with hlvdef
  have hl : lv ∈ PX x := by
    rw [hlvdef, aeval_def]
    exact Uni.eval₂_mem_PX (algebraMap ℚ E) hιQ x _
  have hl0 : lv ≠ 0 := fun h0 ↦ hpq (Uni.eval₂_x_inj (algebraMap ℚ E) hιQ x hx _
    (by rw [← aeval_def]; exact h0))
  have hlp : ∃ p ∈ PX x, p′ = lv := by
    refine ⟨aeval x (toPoly pq), by rw [aeval_def]; exact Uni.eval₂_mem_PX _ hιQ x _, ?_⟩
    rw [aeval_def, Uni.deriv_eval₂_const _ hιQ x hx, hlvdef, aeval_def, CPoly.toPoly_deriv]
  have hv' : v′ = lv * v := hv
  have hvι : v′ = eval₂ (algebraMap ℚ E) x (toPoly (CPoly.deriv pq)) * v := by
    rw [hv', hlvdef, aeval_def]
  have hinjQ := Uni.ev2_inj x hx v lv hv0 hv' hl hl0
  have hd : ∀ l : List (CPoly ℚ), (Uni.evV (algebraMap ℚ E) x v l)′ =
      Uni.evV (algebraMap ℚ E) x v (Uni.dVx (CPoly.deriv pq) 0 l) := fun l ↦ by
    have := Uni.evV_dVx (algebraMap ℚ E) hιQ x v hx (CPoly.deriv pq) hvι l 0
    simpa using this
  set s₁ := Uni.evV (algebraMap ℚ E) x v (Uni.dVx (CPoly.deriv pq) 0 l₁) with hs₁
  set s₂ := Uni.evV (algebraMap ℚ E) x v (Uni.dVx (CPoly.deriv pq) 0 l₂) with hs₂
  have hκP : κ ∈ PXV x v := PX_le_PXV _ _ (Subring.subset_closure (Set.mem_insert_of_mem _ hκ'))
  have hκR : κ ∈ RXV x v :=
    Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hκ'))
  have hgen : ∀ (t : E) (l : List (CPoly ℚ)), t ≠ 0 →
      t′ = κ * (Uni.evV (algebraMap ℚ E) x v l)′ * t →
      t ≠ 0 ∧ t′ = (κ * Uni.evV (algebraMap ℚ E) x v (Uni.dVx (CPoly.deriv pq) 0 l)) * t ∧
        κ * Uni.evV (algebraMap ℚ E) x v (Uni.dVx (CPoly.deriv pq) 0 l) ∈ PXV x v ∧
        ∃ p ∈ RXV x v, p′ = κ * Uni.evV (algebraMap ℚ E) x v (Uni.dVx (CPoly.deriv pq) 0 l) := by
    intro t l h0 ht
    refine ⟨h0, by rw [ht, hd], mul_mem hκP (SQ_le_PXV x v (Uni.evV_mem_SQ x v _)),
      κ * Uni.evV (algebraMap ℚ E) x v l,
      mul_mem hκR (SQ_le_RXV x v (Uni.evV_mem_SQ x v _)), ?_⟩
    rw [Derivation.leibniz, hκ', hd]
    simp
  have hg : ∀ g ∈ [(t₂, κ * s₂), (t₁, κ * s₁)], g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 ∧
      g.2 ∈ PXV x v ∧ ∃ p ∈ RXV x v, p′ = g.2 := by
    intro g hg'
    rcases List.mem_cons.mp hg' with rfl | hg''
    · exact hgen t₂ l₂ ht₂0 ht₂
    · rw [List.mem_singleton.mp hg'']
      exact hgen t₁ l₁ ht₁0 ht₁
  have hlvS : lv ∈ Uni.SQ ({x, v} : Set E) := by
    rw [hlvdef]
    exact Uni.aeval_mem_SQ x _ (Or.inl rfl) _
  have hspan : ∀ (c : List ℤ) (n : ℤ), lin [(t₂, κ * s₂), (t₁, κ * s₁)] c = n * lv → n = 0 := by
    intro c n hcn
    obtain ⟨s, hs, hlin⟩ := Uni.lin_kappa (Uni.SQ ({x, v} : Set E)) κ [(t₂, κ * s₂), (t₁, κ * s₁)]
      (fun g' hg' ↦ by
        rcases List.mem_cons.mp hg' with rfl | hg''
        · exact ⟨s₂, Uni.evV_mem_SQ x v _, rfl⟩
        · rw [List.mem_singleton.mp hg'']
          exact ⟨s₁, Uni.evV_mem_SQ x v _, rfl⟩) c
    rw [hlin] at hcn
    exact Uni.kappa_span x v κ hκ hinjQ s lv hs hlvS hl0 n hcn
  have hκ0 : κ ≠ 0 := fun h0 ↦ by rw [h0] at hκ; norm_num at hκ
  have hind : Ind [(t₂, κ * s₂), (t₁, κ * s₁)] := by
    intro c hc h0 k hk
    match c, hc with
    | [c₂, c₁], _ =>
      rw [lin_cons, lin_cons, lin_nil] at h0
      have h1 : κ * ((c₂ : E) * s₂ + (c₁ : E) * s₁) = 0 := by linear_combination h0
      have h2 := (mul_eq_zero.mp h1).resolve_left hκ0
      obtain ⟨hc1, hc2⟩ := ind_of_indOK x v hinjQ _ _ hcert c₁ c₂ h2
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact hc2
      · rw [List.mem_singleton.mp hk']
        exact hc1
  exact tower_trans x hx v lv hv0 hv' hl hl0 hlp t₁ (κ * s₁) t₂ (κ * s₂) hg hspan hind

end Cert

/-! ### The models of the codes -/

section Models

variable {R : Type} [Field R] [DecidableEq R]
variable {E : Type} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

/-- The operations of `R`. -/
abbrev O0 (R : Type) [Field R] [DecidableEq R] : COps R := COps.ofDecidableField R

/-- The operations of `R(x)`. -/
abbrev O1 (R : Type) [Field R] [DecidableEq R] : COps (GFrac R) := (O0 R).monomial [(O0 R).one]

@[simp] lemma O0_one : (O0 R).one = 1 := rfl
@[simp] lemma O0_zero : (O0 R).zero = 0 := rfl

/-- `R` in the constants. -/
noncomputable def mod0 (ι : R →+* constants E) : CField R (constants E) (O0 R) :=
  CField.ofHom ι (fun _ ↦ rfl)

lemma toPoly_mod0 (ι : R →+* constants E) (l : List R) :
    GPoly.toPoly (mod0 ι) l = (CPoly.toPoly l).map ι := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [GPoly.toPoly_cons, ih, CPoly.toPoly_cons, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X]
    rfl

/-- **The model of `R(x)`** in a differential field with `x′ = 1`. -/
noncomputable def mod1 (ι : R →+* constants E) (x : E) (hx : x′ = 1) :
    CField (GFrac R) E (O1 R) :=
  (mod0 ι).monomialVia [(O0 R).one] (aeval x).toRingHom
    (fun p hp ↦ by
      have htr : Transcendental (constants E) x :=
        transcendental_of_deriv_ne_zero (fun _ ↦ rfl) (by rw [hx]; exact one_ne_zero)
      by_contra h0
      exact htr ⟨_, h0, hp⟩)
    (fun P ↦ by
      refine deriv_aeval_eq_implicitDeriv x _ ?_ P
      rw [hx]
      simp [mod0, GPoly.toPoly_cons, CField.ofHom])

lemma sem_mod1 (ι : R →+* constants E) (x : E) (hx : x′ = 1) (q : GFrac R) :
    (mod1 ι x hx).sem q =
      aeval x (GPoly.toPoly (mod0 ι) q.1) / aeval x (GPoly.toPoly (mod0 ι) q.2) := rfl

lemma aeval_mem_Fl (x : E) (ts : List E) (P : (constants E)[X]) : aeval x P ∈ Fl x ts := by
  rw [aeval_def, eval₂_eq_eval_map]
  exact eval_mem_of_coeff _ _ (fun i ↦ by
    rw [coeff_map]
    exact (Fl x ts).algebraMap_mem _) (x_mem_Fl x ts)

lemma mem_mod1 (ι : R →+* constants E) (x : E) (hx : x′ = 1) (q : GFrac R) :
    (mod1 ι x hx).sem q ∈ Fl x [] := by
  rw [sem_mod1]
  exact div_mem (aeval_mem_Fl x [] _) (aeval_mem_Fl x [] _)

lemma sem_mod1_tv (ι : R →+* constants E) (x : E) (hx : x′ = 1) :
    (mod1 ι x hx).sem (GenAnti.tv (O0 R)) = x := by
  rw [sem_mod1]
  simp [GenAnti.tv, mod0, GPoly.toPoly_cons, CField.ofHom]

lemma sem_mod1_lift (ι : R →+* constants E) (x : E) (hx : x′ = 1) (c : R) :
    (mod1 ι x hx).sem (GenAnti.lift (O0 R) c) = algebraMap (constants E) E (ι c) := by
  rw [sem_mod1]
  simp [GenAnti.lift, mod0, GPoly.toPoly_cons, CField.ofHom]

/-- The values of a step lie in the next level. -/
lemma mem_stepMod {α : Type*} {O : COps α} (M : CField α E O) (w : GPoly α) (t : E)
    (ht : t′ = (GPoly.toPoly M w).eval t)
    (htr : ∀ p : GPoly α, (GPoly.toPoly M p).eval t = 0 → GPoly.toPoly M p = 0)
    (T T' : IntermediateField (constants E) E) (hT : ∀ c, M.sem c ∈ T) (hTT : T ≤ T')
    (htT : t ∈ T') (q : GFrac α) : (GenAnti.stepMod M w t ht htr).sem q ∈ T' := by
  rw [GenAnti.sem_stepMod]
  exact div_mem (eval_mem_of_coeff T' _ (fun i ↦ hTT (toPoly_coeff_mem M T hT _ i)) htT)
    (eval_mem_of_coeff T' _ (fun i ↦ hTT (toPoly_coeff_mem M T hT _ i)) htT)

/-- `htr` of a step from the transcendence over the level of the values. -/
lemma htr_of {α : Type*} {O : COps α} (M : CField α E O) (T : IntermediateField (constants E) E)
    (hT : ∀ c, M.sem c ∈ T) {t : E} (htrans : Transcendental T t) :
    ∀ p : GPoly α, (GPoly.toPoly M p).eval t = 0 → GPoly.toPoly M p = 0 := fun p h ↦
  eq_zero_of_eval T htrans _ (toPoly_coeff_mem M T hT p) h

/-- The polynomial over a level of a list of codes whose values lie in it. -/
noncomputable def liftS {α : Type*} {O : COps α} (M : CField α E O)
    (T : IntermediateField (constants E) E) (hT : ∀ c, M.sem c ∈ T) : GPoly α → T[X]
  | [] => 0
  | c :: p => Polynomial.C ⟨M.sem c, hT c⟩ + X * liftS M T hT p

lemma map_liftS {α : Type*} {O : COps α} (M : CField α E O)
    (T : IntermediateField (constants E) E) (hT : ∀ c, M.sem c ∈ T) :
    ∀ p : GPoly α, (liftS M T hT p).map (algebraMap T E) = GPoly.toPoly M p
  | [] => by simp [liftS]
  | c :: p => by
    rw [liftS, GPoly.toPoly_cons, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, map_liftS M T hT p]
    rfl

end Models

end T4

end Differential
