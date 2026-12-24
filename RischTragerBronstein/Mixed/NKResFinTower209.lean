import RischTragerBronstein.Mixed.NKResFinBr209
import RischTragerBronstein.Mixed.NKTrace
import RischTragerBronstein.Mixed.NKLogRes

/-!
# (a209) The residue criterion at a finite place, over a logarithm: the checked certificate

The integrand is in the reduced form of a189/a193, `f = ∑ⱼ (fpⱼ(t)/D(t)) θʲ` over the curve
`θⁿ + ∑ aᵢ(t) θⁱ = 0`, `t = tₘ` a logarithm over `Fₘ` (`t′ = η`). All finite poles of `f` lie over
the roots of `D`. A finite place is given by untrusted data over a number field `Fₘ[X]/μ`
(`FinPl`):

* `μ` with constant coefficients (`μ^δ = 0`), squarefree (Bezout `U₁ μ′ + V₁ μ = 1`),
  non-constant (`μ′ ≠ 0`); `α` is *any* root of `μ` in the algebraic closure of `Fₘ`, so
  `α′ = 0`;
* `t₀ = pa(α)`, `θ₀ = pb(α)` (`pa` with constant coefficients, so `t₀′ = 0`);
* `D(pa) = μ q_D`, `F(pa, pb) = μ q_F` (the point is on the curve over a root of `D`);
* Bezout identities with `μ` for `F_θ(pa, pb)` (the place is unramified over `t`: Hensel gives the
  branch `t = t₀ + T`, `θ = θ₀ + O(T)`), for `D′(pa)` (`t₀` a simple root: the pole is simple), and
  for `G = A^δ η D′(pa) − A (η′ D′(pa) + η (D′(pa))^δ)`, `A = ∑ⱼ fpⱼ(pa) pbʲ`.

Then the residue `A(α)/(η D′(t₀))` is not a constant and `∫ f` is not elementary
(`MTower.nk_not_elem_finRes`). Only `Bool` checks on codes (exact arithmetic in `Fₘ[X]`) are
trusted; no irreducibility of `μ` is needed.
-/

open Polynomial IntermediateField Differential

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

namespace FR

section Codes

variable {α : Type} (O : COps α)

/-- Horner composition `p(q)`. -/
def compG (p q : GPoly α) : GPoly α :=
  p.foldr (fun c acc ↦ GPoly.add O [c] (GPoly.mul O acc q)) []

/-- `qᵏ`. -/
def powG (q : GPoly α) : ℕ → GPoly α
  | 0 => [O.one]
  | k + 1 => GPoly.mul O (powG q k) q

/-- `∑ⱼ cⱼ(pa) · pw · pbʲ`. -/
def evAtGAux (pa pb : GPoly α) : List (GPoly α) → GPoly α → GPoly α
  | [], _ => []
  | c :: cs, pw =>
    GPoly.add O (GPoly.mul O (compG O c pa) pw) (evAtGAux pa pb cs (GPoly.mul O pw pb))

/-- `∑ⱼ cⱼ(pa) pbʲ` for a list of coefficient polynomials `cⱼ`. -/
def evAtG (cs : List (GPoly α)) (pa pb : GPoly α) : GPoly α := evAtGAux O pa pb cs [O.one]

/-- `a · b + c · d − 1 = 0` exactly. -/
def bezoutG (a b c d : GPoly α) : Bool :=
  GPoly.isZero O (GPoly.sub O (GPoly.add O (GPoly.mul O a b) (GPoly.mul O c d)) [O.one])

/-- `p − μ q = 0` exactly. -/
def divG (p μ q : GPoly α) : Bool := GPoly.isZero O (GPoly.sub O p (GPoly.mul O μ q))

/-- **A finite place over a number field** (untrusted data). -/
structure FinPl (α : Type) where
  μ : GPoly α
  u1 : GPoly α
  v1 : GPoly α
  pa : GPoly α
  pb : GPoly α
  qD : GPoly α
  qF : GPoly α
  uF : GPoly α
  vF : GPoly α
  uD : GPoly α
  vD : GPoly α
  uG : GPoly α
  vG : GPoly α

/-- The curve `Yⁿ + ∑ aᵢ Yⁱ` at `(pa, pb)`. -/
def curveAt (Pp : List (GPoly α)) (pa pb : GPoly α) : GPoly α :=
  GPoly.add O (powG O pb Pp.length) (evAtG O Pp pa pb)

/-- The coefficients of the `Y`-derivative of the curve: `(i + 1) aᵢ₊₁`, `aₙ = 1`. -/
def curveDCs (Pp : List (GPoly α)) : List (GPoly α) :=
  (List.range Pp.length).map fun i ↦
    GPoly.smul O (O.natCast (i + 1)) (if i + 1 < Pp.length then Pp.getD (i + 1) [] else [O.one])

/-- `G = A^δ η D₁ − A (η′ D₁ + η D₁^δ)`. -/
def resG (η : α) (A D1 : GPoly α) : GPoly α :=
  GPoly.sub O (GPoly.mul O (GPoly.mul O (GPoly.mapD O A) [η]) D1)
    (GPoly.mul O A (GPoly.add O (GPoly.mul O [O.deriv η] D1) (GPoly.mul O [η] (GPoly.mapD O D1))))

/-- **The checks of a finite place with a non-constant residue**, for the integrand
`∑ⱼ (fpⱼ/D) Yʲ` on the curve `Yⁿ + ∑ Ppᵢ Yⁱ` over a logarithm of derivative `η`. -/
def finResChkG (η : α) (Pp fp : List (GPoly α)) (D : GPoly α) (c : FinPl α) : Bool :=
  let D1 := compG O (GPoly.derivX O D) c.pa
  let A := evAtG O fp c.pa c.pb
  GPoly.isZero O (GPoly.mapD O c.μ) && !GPoly.isZero O (GPoly.derivX O c.μ) &&
    bezoutG O c.u1 (GPoly.derivX O c.μ) c.v1 c.μ &&
    GPoly.isZero O (GPoly.mapD O c.pa) &&
    !GPoly.isZero O D &&
    divG O (compG O D c.pa) c.μ c.qD &&
    divG O (curveAt O Pp c.pa c.pb) c.μ c.qF &&
    bezoutG O c.uF (evAtG O (curveDCs O Pp) c.pa c.pb) c.vF c.μ &&
    bezoutG O c.uD D1 c.vD c.μ &&
    bezoutG O c.uG (resG O η A D1) c.vG c.μ

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- `finResChkG` with the reduced operations of level `m`. -/
def finResChk (m : ℕ) (η : LC m) (Pp fp : List (GPoly (LC m))) (D : GPoly (LC m))
    (c : FinPl (LC m)) : Bool :=
  finResChkG (MOr Fc ks m) η Pp fp D c

end Codes

section Sem

variable {α : Type} {O : COps α} {K : Type*} [Field K] [Differential K] (M : CField α K O)

lemma toPoly_one1 : GPoly.toPoly M [O.one] = 1 := by
  rw [GPoly.toPoly_cons, GPoly.toPoly_nil, M.sem_one, mul_zero, add_zero, map_one]

lemma toPoly_single (a : α) : GPoly.toPoly M [a] = Polynomial.C (M.sem a) := by
  rw [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero]

lemma toPoly_compG (p q : GPoly α) :
    GPoly.toPoly M (compG O p q) = (GPoly.toPoly M p).comp (GPoly.toPoly M q) := by
  induction p with
  | nil => simp [compG]
  | cons a p ih =>
    have e : compG O (a :: p) q = GPoly.add O [a] (GPoly.mul O (compG O p q) q) := rfl
    rw [e, GPoly.toPoly_add, GPoly.toPoly_mul, ih, toPoly_single, GPoly.toPoly_cons, add_comp,
      C_comp, mul_comp, X_comp]
    ring

lemma toPoly_powG (q : GPoly α) (k : ℕ) :
    GPoly.toPoly M (powG O q k) = (GPoly.toPoly M q) ^ k := by
  induction k with
  | zero => rw [powG, toPoly_one1, pow_zero]
  | succ k ih => rw [powG, GPoly.toPoly_mul, ih, pow_succ]

lemma toPoly_evAtGAux (pa pb : GPoly α) (cs : List (GPoly α)) (pw : GPoly α) :
    GPoly.toPoly M (evAtGAux O pa pb cs pw) = ∑ j ∈ Finset.range cs.length,
      (GPoly.toPoly M (cs.getD j [])).comp (GPoly.toPoly M pa) * GPoly.toPoly M pw *
        (GPoly.toPoly M pb) ^ j := by
  induction cs generalizing pw with
  | nil => simp [evAtGAux]
  | cons c cs ih =>
    rw [evAtGAux, GPoly.toPoly_add, GPoly.toPoly_mul, ih, List.length_cons,
      Finset.sum_range_succ', toPoly_compG]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, GPoly.toPoly_mul,
      pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

lemma toPoly_evAtG (cs : List (GPoly α)) (pa pb : GPoly α) :
    GPoly.toPoly M (evAtG O cs pa pb) = ∑ j ∈ Finset.range cs.length,
      (GPoly.toPoly M (cs.getD j [])).comp (GPoly.toPoly M pa) * (GPoly.toPoly M pb) ^ j := by
  rw [evAtG, toPoly_evAtGAux]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toPoly_one1, mul_one]

lemma bezoutG_spec {a b c d : GPoly α} (h : bezoutG O a b c d = true) :
    GPoly.toPoly M a * GPoly.toPoly M b + GPoly.toPoly M c * GPoly.toPoly M d = 1 := by
  unfold bezoutG at h
  rw [GPoly.isZero_iff M, GPoly.toPoly_sub, GPoly.toPoly_add, GPoly.toPoly_mul,
    GPoly.toPoly_mul, toPoly_one1, sub_eq_zero] at h
  exact h

lemma divG_spec {p μ q : GPoly α} (h : divG O p μ q = true) :
    GPoly.toPoly M p = GPoly.toPoly M μ * GPoly.toPoly M q := by
  unfold divG at h
  rw [GPoly.isZero_iff M, GPoly.toPoly_sub, GPoly.toPoly_mul, sub_eq_zero] at h
  exact h

lemma toPoly_resG (η : α) (A D1 : GPoly α) :
    GPoly.toPoly M (resG O η A D1) =
      mapCoeffs (GPoly.toPoly M A) * Polynomial.C (M.sem η) * GPoly.toPoly M D1 -
        GPoly.toPoly M A * (Polynomial.C (M.sem η)′ * GPoly.toPoly M D1 +
          Polynomial.C (M.sem η) * mapCoeffs (GPoly.toPoly M D1)) := by
  rw [resG, GPoly.toPoly_sub, GPoly.toPoly_mul, GPoly.toPoly_mul, GPoly.toPoly_mul,
    GPoly.toPoly_add, GPoly.toPoly_mul, GPoly.toPoly_mul, GPoly.toPoly_mapD, GPoly.toPoly_mapD,
    toPoly_single, toPoly_single, M.sem_deriv]

end Sem

end FR

open FR

section Eval

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

/-- The constant coefficient of `Q(a + T, C β)` is `Q(a, β)`. -/
lemma constCoeff_subPS (a β : K) (Q : C[X][X]) :
    PowerSeries.constantCoeff ((Q.map (CurveData.subPS a)).eval (PowerSeries.C β)) =
      (Q.map ((Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (algebraMap C K)))).eval β := by
  have hc : (PowerSeries.constantCoeff (R := K)).comp (CurveData.subPS (C := C) a) =
      (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (algebraMap C K)) := by
    ext P
    · simp [CurveData.subPS]
    · simp [CurveData.subPS]
  rw [eval_map, eval_map, Polynomial.hom_eval₂, PowerSeries.constantCoeff_C, hc]

/-- The coefficients `0` and `1` of `D(a + T)`. -/
lemma coeff_subPS (a : K) (D : C[X]) :
    PowerSeries.coeff 0 (CurveData.subPS a D) = aeval a D ∧
      PowerSeries.coeff 1 (CurveData.subPS a D) = aeval a (derivative D) := by
  have e : CurveData.subPS a D = ((taylor a (D.map (algebraMap C K)) : K[X]) : PowerSeries K) := by
    simp only [CurveData.subPS, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.coeToPowerSeries.ringHom_apply]
    rw [taylor_apply, pow_one, add_comm]
    rfl
  rw [e, Polynomial.coeff_coe, Polynomial.coeff_coe, taylor_coeff_zero, taylor_coeff_one,
    derivative_map, aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map]
  exact ⟨rfl, rfl⟩

/-- `Q(a)` for `a = pa(α)`. -/
lemma evalHom_comp (α₀ : K) (pa q : C[X]) :
    ((Polynomial.evalRingHom (aeval α₀ pa)).comp (Polynomial.mapRingHom (algebraMap C K))) q =
      aeval α₀ (q.comp pa) := by
  rw [aeval_comp]
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom, aeval_def,
    eval₂_eq_eval_map]

end Eval

universe u

section Tower

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- The reduced model reads polynomial codes as the plain one. -/
lemma toPoly_MPr_eq (m : ℕ) (h : T.Tr m) (p : GPoly (LC m)) :
    GPoly.toPoly (T.MPr m h) p = GPoly.toPoly (T.MP m h) p := by
  induction p with
  | nil => simp [GPoly.toPoly_nil]
  | cons a p ih => rw [GPoly.toPoly_cons, GPoly.toPoly_cons, ih, MPr_sem]

/-- The value of a polynomial code with the reduced model. -/
lemma aeval_toPoly_MPr (m : ℕ) (h : T.Tr m) (p : GPoly (LC m)) :
    aeval (T.ts m) (GPoly.toPoly (T.MPr m h) p) = T.evP m p := by
  rw [T.toPoly_MPr_eq m h p]
  exact T.aeval_toPoly (T.MP m h) (T.sem_MP m h) p

set_option maxHeartbeats 16000000 in
-- the proof lifts the tower to the elementary extension
/-- **The residue criterion at a finite place over a logarithm** (a209): if the checks
`finResChk` pass, the reduced integrand `∑ⱼ (fpⱼ/D) θʲ` has no elementary integral. -/
theorem nk_not_elem_finRes (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {η : LC m} (hk : ks m = .prim η)
    (Pp : List (GPoly (LC m))) (hsh : nkShape Fc ks m Pp = true) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (fp : List (GPoly (LC m))) (hfl : fp.length = Pp.length) (D : GPoly (LC m))
    (cp : FinPl (LC m)) (hck : finResChk Fc ks m η Pp fp D cp = true) :
    ¬ HasElementaryIntegral
      (∑ j ∈ Finset.range Pp.length, T.evP m (fp.getD j []) / T.evP m D * θ ^ j) := by
  classical
  intro hf
  set n := Pp.length with hnn
  set f := ∑ j ∈ Finset.range n, T.evP m (fp.getD j []) / T.evP m D * θ ^ j with hfdef
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  obtain ⟨E₁, _, _, _, _, hE₁, g, hg⟩ := hf
  haveI : CharZero E₁ := charZero_of_injective_algebraMap (algebraMap L E₁).injective
  obtain ⟨ι, s', c, u, v, hdata, hv, heqL⟩ := liouville_strong hE₁ _ g hg
  obtain ⟨TE, hTEn, hTEts, hTEev, hTEmem⟩ := T.exists_lift E₁
  set ψ := algebraMap L E₁ with hψ
  have MSE := TE.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTE : TE.Tr (m + 1) := MSE.hyp.tr
  have hTEm : TE.Tr m := hTE.of_succ
  have hPE : ∀ P : GPoly (LC m), TE.evP m P = ψ (T.evP m P) := fun P ↦ by
    rw [← TE.sem_poly_code m hTE, ← T.sem_poly_code m hTr]
    exact (TE.sem_MP (m + 1) hTE _).trans ((hTEev (m + 1) _).trans
      (congrArg ψ (T.sem_MP (m + 1) hTr _).symm))
  have hθE : (ψ θ) ^ n + ∑ i ∈ Finset.range n, TE.evP m (Pp.getD i []) * (ψ θ) ^ i = 0 := by
    simp only [hPE, ← map_pow, ← map_mul, ← map_sum, ← map_add, hθ, map_zero]
  set S₁ := TE.nkCurve m hTE Pp hsh (ψ θ) hθE with hS₁
  have hsp := TE.nkShape_spec m hTEm Pp hsh
  have hn0 : 0 < n := hsp.1
  set MM := TE.MPr m hTEm with hMM
  set η₁ : TE.F m := TE.val m η with hη₁
  have hηs : MM.sem η = η₁ := by rw [hMM, MPr_sem]; exact TE.sem_MP_F m hTEm η
  have hxη : S₁.x′ = algebraMap (TE.F m) E₁ η₁ := by
    change (TE.ts m)′ = _
    rw [TE.ht m (by omega), hk]
    rfl
  have hconstC : ∀ z : E₁, z′ = 0 → z ∈ Set.range (algebraMap (TE.F m) E₁) := fun z hz ↦ by
    obtain ⟨c0, hc0⟩ := TE.hconst z hz
    exact ⟨⟨z, hc0 ▸ TE.const_mem m c0⟩, rfl⟩
  set T₁ := (TE.F m)⟮S₁.x⟯⟮S₁.y⟯ with hT₁
  have hxT : ∀ w ∈ TE.F (m + 1), w ∈ T₁ := fun w hw ↦
    IntermediateField.algebraMap_mem T₁ (⟨w, (TE.mem_F_succ).mp hw⟩ : (TE.F m)⟮S₁.x⟯)
  have hLT : ∀ z : L, ψ z ∈ T₁ := by
    intro z
    have hz := hgen z
    induction hz using IntermediateField.adjoin_induction with
    | mem w hw =>
      rw [Set.mem_singleton_iff] at hw
      subst hw
      exact mem_adjoin_simple_self _ _
    | algebraMap w => exact hxT _ (hTEmem (m + 1) _ w.2)
    | add w₁ w₂ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | mul w₁ w₂ _ _ h₁ h₂ => rw [map_mul]; exact mul_mem h₁ h₂
    | inv w _ h₁ => rw [map_inv₀]; exact inv_mem h₁
  have hCT : ∀ w ∈ Differential.constField L E₁, w ∈ T₁ := by
    intro w hw
    induction hw using IntermediateField.adjoin_induction with
    | mem w hw =>
      obtain ⟨c0, hc0⟩ := hconstC w hw
      rw [← hc0]
      exact S₁.const_mem c0
    | algebraMap z => exact hLT z
    | add w₁ w₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | mul w₁ w₂ _ _ h₁ h₂ => exact mul_mem h₁ h₂
    | inv w _ h₁ => exact inv_mem h₁
  -- the Liouville form with constants in `Fₘ`
  set U : ι → E₁ := fun i ↦ if i ∈ s' then u i else 1 with hU
  have hUm : ∀ i, U i ∈ T₁ := fun i ↦ by
    simp only [hU]; split_ifs with hi
    · exact hCT _ (hdata i hi).2.1
    · exact one_mem _
  have hU0 : ∀ i, U i ≠ 0 := fun i ↦ by
    simp only [hU]; split_ifs with hi
    · exact (hdata i hi).2.2
    · exact one_ne_zero
  set c₁ : ι → TE.F m := fun i ↦ if h : i ∈ s' then Classical.choose (hconstC (c i) (hdata i h).1)
    else 0 with hc₁
  have hc₁v : ∀ i ∈ s', algebraMap (TE.F m) E₁ (c₁ i) = c i := fun i hi ↦ by
    simp only [hc₁, dif_pos hi]
    exact Classical.choose_spec (hconstC (c i) (hdata i hi).1)
  have hc₁d : ∀ i, (c₁ i)′ = 0 := fun i ↦ by
    by_cases hi : i ∈ s'
    · apply (algebraMap (TE.F m) E₁).injective
      rw [← deriv_algebraMap, hc₁v i hi, (hdata i hi).1, map_zero]
    · simp only [hc₁, dif_neg hi, Derivation.map_zero]
  have hfT : ψ f ∈ T₁ := hLT f
  have heqT : ψ f = v′ + ∑ i ∈ s', algebraMap (TE.F m) E₁ (c₁ i) * ((U i)′ / U i) := by
    rw [show ψ f = _ from heqL, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [hU, if_pos hi, hc₁v i hi, logDeriv]
  -- the certificate, read in `Fₘ[X]`
  simp only [finResChk, finResChkG, Bool.and_eq_true, Bool.not_eq_true'] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hμc, hμ'⟩, hb1⟩, hpac⟩, hD0⟩, hdD⟩, hdF⟩, hbF⟩, hbD⟩, hbG⟩ := hck
  have hμc' : mapCoeffs (GPoly.toPoly MM cp.μ) = 0 := by
    rw [← GPoly.toPoly_mapD]; exact (GPoly.isZero_iff MM _).mp hμc
  have hμd : derivative (GPoly.toPoly MM cp.μ) ≠ 0 := by
    rw [← GPoly.toPoly_derivX]
    intro h0
    rw [← GPoly.isZero_iff MM, hμ'] at h0
    exact Bool.false_ne_true h0
  have hμdeg : (GPoly.toPoly MM cp.μ).degree ≠ 0 := by
    intro h0
    apply hμd
    rw [eq_C_of_degree_eq_zero h0, derivative_C]
  set Kb := AlgebraicClosure (TE.F m) with hKb
  obtain ⟨α₀, hα₀⟩ := IsAlgClosed.exists_aeval_eq_zero Kb (GPoly.toPoly MM cp.μ) hμdeg
  have hb1' := bezoutG_spec MM hb1
  rw [GPoly.toPoly_derivX] at hb1'
  have hα' : α₀′ = 0 := deriv_root_eq_zero (GPoly.toPoly MM cp.μ) hμc' _ _ hb1' α₀ hα₀
  set a : Kb := aeval α₀ (GPoly.toPoly MM cp.pa) with ha
  have hpac' : mapCoeffs (GPoly.toPoly MM cp.pa) = 0 := by
    rw [← GPoly.toPoly_mapD]; exact (GPoly.isZero_iff MM _).mp hpac
  have ha' : a′ = 0 := deriv_aeval_constCoeffs _ hpac' α₀ hα'
  set β : Kb := aeval α₀ (GPoly.toPoly MM cp.pb) with hβ
  have hK : ∀ z : TE.F m, (algebraMap (TE.F m) Kb z)′ = algebraMap (TE.F m) Kb z′ :=
    fun z ↦ deriv_algebraMap z
  -- `η₁ ≠ 0`
  have hη0 : algebraMap (TE.F m) Kb η₁ ≠ 0 := by
    rw [Ne, map_eq_zero]
    intro h0
    refine MSE.hyp.nd m (by omega) η hk 0 ?_
    rw [Derivation.map_zero]
    exact h0.symm
  -- the integrand as `A/B`
  set Af : (TE.F m)[X][X] := ∑ j ∈ Finset.range n, Polynomial.C (GPoly.toPoly MM (fp.getD j [])) * X ^ j
    with hAf
  set Bf : (TE.F m)[X][X] := Polynomial.C (GPoly.toPoly MM D) with hBf
  have hevP : ∀ p : GPoly (LC m), aeval S₁.x (GPoly.toPoly MM p) = TE.evP m p := fun p ↦
    TE.aeval_toPoly_MPr m hTEm p
  have hBv : S₁.evXY Bf = TE.evP m D := by
    rw [CurveData.evXY, hBf, Polynomial.map_C, eval_C]; exact hevP D
  have hAv : S₁.evXY Af = ∑ j ∈ Finset.range n, TE.evP m (fp.getD j []) * (ψ θ) ^ j := by
    rw [CurveData.evXY, hAf, Polynomial.map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eval_mul,
      eval_C, eval_pow, eval_X]
    congr 1
    exact hevP _
  have hD0' : GPoly.toPoly MM D ≠ 0 := by
    rw [Ne, ← GPoly.isZero_iff MM, hD0]
    exact Bool.false_ne_true
  have hB0 : S₁.evXY Bf ≠ 0 := by
    rw [hBv, ← hevP D]
    intro h0
    exact hTE m (by omega) ⟨GPoly.toPoly MM D, hD0', h0⟩
  have hψf : ψ f = ∑ j ∈ Finset.range n, TE.evP m (fp.getD j []) / TE.evP m D * (ψ θ) ^ j := by
    simp only [hfdef, map_sum, map_mul, map_div₀, map_pow, hPE]
  have hfAB : ψ f * S₁.evXY Bf = S₁.evXY Af := by
    have hne : TE.evP m D ≠ 0 := by rw [← hBv]; exact hB0
    rw [hψf, hAv, hBv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  -- the branch data
  set ρ := (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (algebraMap (TE.F m) Kb))
    with hρ
  have hρv : ∀ q : (TE.F m)[X], ρ q = aeval α₀ (q.comp (GPoly.toPoly MM cp.pa)) := fun q ↦
    evalHom_comp α₀ (GPoly.toPoly MM cp.pa) q
  have hSF : S₁.F = polyF (fun i ↦ GPoly.toPoly MM (Pp.getD i [])) n := by
    change TE.nkF m hTEm Pp = _
    unfold MTower.nkF
    congr 1
    funext i
    exact (TE.toPoly_MPr_eq m hTEm _).symm
  -- `F(pa, pb)(α) = 0`
  have hFeval : (S₁.F.map ρ).eval β = aeval α₀ (GPoly.toPoly MM (curveAt (MOr Fc ks m) Pp cp.pa cp.pb)) := by
    rw [hSF, polyF_eval_map, curveAt, GPoly.toPoly_add, toPoly_powG, toPoly_evAtG, map_add,
      map_pow, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hρv, map_mul, map_pow]
  have hM : (PowerSeries.X : PowerSeries Kb) ^ 1 ∣ (S₁.F.map (CurveData.subPS a)).eval
      (PowerSeries.C β) := by
    rw [pow_one, PowerSeries.X_dvd_iff, constCoeff_subPS, hFeval, divG_spec MM hdF, map_mul,
      hα₀, zero_mul]
  -- `F_θ(pa, pb)(α) ≠ 0`
  have hSFd : S₁.F.natDegree = n := by rw [hSF]; exact polyF_natDegree _ _
  have hdlt : (derivative S₁.F).natDegree < n := by
    rw [← hSFd]
    exact natDegree_derivative_lt (by rw [hSFd]; exact hn0.ne')
  have hcoeffF : ∀ i < n, S₁.F.coeff (i + 1) =
      if i + 1 < n then GPoly.toPoly MM (Pp.getD (i + 1) []) else 1 := by
    intro i hi
    split_ifs with h1
    · rw [hSF, polyF_coeff _ _ _ h1]
    · have hin : i + 1 = n := by omega
      have hmn : S₁.F.Monic := by rw [hSF]; exact polyF_monic _ _
      rw [hin, ← hSFd]
      exact hmn.coeff_natDegree
  have hFdeval : ((derivative S₁.F).map ρ).eval β =
      aeval α₀ (GPoly.toPoly MM (evAtG (MOr Fc ks m) (curveDCs (MOr Fc ks m) Pp) cp.pa cp.pb)) := by
    rw [eval_map, eval₂_eq_sum_range' ρ hdlt, toPoly_evAtG, map_sum]
    have hlen : (curveDCs (MOr Fc ks m) Pp).length = n := by
      rw [curveDCs, List.length_map, List.length_range]
    rw [hlen]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [coeff_derivative, hcoeffF i hi', hρv, map_mul, map_pow]
    congr 1
    congr 1
    have hget : (curveDCs (MOr Fc ks m) Pp).getD i [] = GPoly.smul (MOr Fc ks m)
        ((MOr Fc ks m).natCast (i + 1))
        (if i + 1 < n then Pp.getD (i + 1) [] else [(MOr Fc ks m).one]) := by
      unfold curveDCs
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi']
      rfl
    rw [hget, GPoly.toPoly_smul, MM.sem_natCast]
    split_ifs with h1
    · rw [mul_comm, Polynomial.C_eq_natCast, Nat.cast_add, Nat.cast_one]
    · rw [toPoly_one1, mul_comm, Polynomial.C_eq_natCast, Nat.cast_add, Nat.cast_one]
  have hu : PowerSeries.constantCoeff ((derivative (S₁.F.map (CurveData.subPS a))).eval
      (PowerSeries.C β)) ≠ 0 := by
    rw [derivative_map, constCoeff_subPS, hFdeval]
    intro h0
    have h1 := congrArg (aeval α₀) (bezoutG_spec MM hbF)
    rw [map_add, map_mul, map_mul, h0, hα₀, mul_zero, mul_zero, add_zero, map_one] at h1
    exact zero_ne_one h1
  -- `B(a + T) = D(a + T)`
  have hBe' : ((Polynomial.C (GPoly.toPoly MM D)).map (CurveData.subPS a)).eval (PowerSeries.C β) =
      CurveData.subPS a (GPoly.toPoly MM D) := by
    rw [Polynomial.map_C, eval_C]
  obtain ⟨hco0, hco1⟩ := coeff_subPS (C := TE.F m) a (GPoly.toPoly MM D)
  have hDa : aeval a (GPoly.toPoly MM D) = 0 := by
    rw [ha, ← aeval_comp, ← toPoly_compG, divG_spec MM hdD, map_mul, hα₀, zero_mul]
  have hD1 : aeval a (derivative (GPoly.toPoly MM D)) = aeval α₀ (GPoly.toPoly MM (compG (MOr Fc ks m)
      (GPoly.derivX (MOr Fc ks m) D) cp.pa)) := by
    rw [ha, ← aeval_comp, toPoly_compG, GPoly.toPoly_derivX]
  have hD1ne : aeval α₀ (GPoly.toPoly MM (compG (MOr Fc ks m) (GPoly.derivX (MOr Fc ks m) D) cp.pa)) ≠ 0 := by
    intro h0
    have h1 := congrArg (aeval α₀) (bezoutG_spec MM hbD)
    rw [map_add, map_mul, map_mul, h0, hα₀, mul_zero, mul_zero, add_zero, map_one] at h1
    exact zero_ne_one h1
  -- `A(a + T, β)` at `T⁰`
  have hA0 : PowerSeries.coeff 0 ((Af.map (CurveData.subPS a)).eval (PowerSeries.C β)) =
      aeval α₀ (GPoly.toPoly MM (evAtG (MOr Fc ks m) fp cp.pa cp.pb)) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constCoeff_subPS, hAf, Polynomial.map_sum,
      eval_finsetSum, toPoly_evAtG, map_sum, hfl]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eval_mul,
      eval_C, eval_pow, eval_X, hρv, map_mul, map_pow]
  have hfAB' : ψ f * S₁.evXY (Polynomial.C (GPoly.toPoly MM D)) = S₁.evXY Af := hfAB
  obtain ⟨ρ₀, hρ₀, hres⟩ := S₁.residue_trunc_logD hK η₁ hxη a ha' hη0 (PowerSeries.C β) 1 le_rfl hM
    hu Af (GPoly.toPoly MM D) (ψ f) hfT hB0 hfAB' 1 le_rfl le_rfl
    (fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      rw [hBe', hco0, hDa])
    (by rw [hBe', hco1, hD1]; exact hD1ne)
    (fun j hj ↦ by omega)
    s' c₁ (fun i _ ↦ hc₁d i) U hUm hU0 v (hCT v hv) heqT
  rw [Nat.sub_self, hA0, hBe', hco1, hD1] at hres
  -- the Bezout certificate for `G`
  have hG := bezoutG_spec MM hbG
  rw [toPoly_resG, hηs] at hG
  exact not_const_of_bezout (GPoly.toPoly MM cp.μ) _ _ _ _ η₁ hG α₀ hα' hα₀ ρ₀ hρ₀ hres

end MTower

end Tower

end Curves.MT
