import RischTragerBronstein.Mixed.KXNotElemMW
import RischTragerBronstein.Mixed.PellEvenAdapter

/-!
# The Mordell–Weil exception of `kxDecide` by the Manin certificate, radicand of any degree

`kx_forward_pellE`: `kx_forward_pellD` without `Nat.Coprime 2 (deg A)` and without `√A(0) ∈ Fₘ`
(`kxZ`): for `θ² = A(t)` over `t = exp(…)`, any number of poles, a pole `q₁` of non-zero
multiplicity and a certificate `PellManin.CertD A g (0 :: poles) c_{q₁}` with `deg A ≤ 2g + 1`,
there is no Liouville form. The square root `β₀` of `A(0)` is taken in the algebraic closure
(`kxe_norel` asks for nothing more), and `hnorel_multi_gen` excludes the relations whatever the
orders at infinity: for `deg A` even this is the independence of the pole class from both
`P₊ − P₋` above `t = 0` and `∞₊ − ∞₋`.

`kx_not_elementary_pellE`: the same at the decider's level, the certificate holding in every
realization of the tower (as produced by a check on codes).

`kx_forward_const_gen`: a Liouville form forces the squared residues at the poles to be
constants (`kxConst`), for a radicand of any degree.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

variable [Fact (Irreducible (toPoly (fKc Fc)))]

open Classical in
/-- **Forward, the squared residues are constant**, for a radicand of any degree
(`kx_forward_const` without `Nat.Coprime 2 (deg A)`, which its proof does not use). -/
theorem kx_forward_const_gen (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (hok : kxOK Fc ks m A B kt l cs = true)
    (θ : L) (hθ : θ ^ 2 = T.evP m A) {ι : Type} (sI : Finset ι)
    (c u : ι → L) (hcd : ∀ i ∈ sI, (c i)′ = 0)
    (hu : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (v : L) (hv : v ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (heq : T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ =
      v′ + ∑ i ∈ sI, c i * logDeriv (u i)) :
    kxConst Fc ks m g A B kt l cs = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hsq := GPoly.squarefreeCheck_sound (T.MP m hTm) hsqc
  have hdeg1 : (GPoly.toPoly (T.MP m hTm) A).natDegree = degG (MO Fc ks m) A :=
    (degG_eq (T.MP m hTm) A).symm
  have hdegA : 0 < (GPoly.toPoly (T.MP m hTm) A).natDegree := by rw [hdeg1]; exact hdegpos
  have hA0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
  obtain ⟨hb, hby, hbm, hDR, hDoff, hbP⟩ :=
    T.kx_data m hTr A hsq hdegA θ hθ (by omega) B kt l cs hA0
  set S := T.keS m hTr A hsq hdegA θ hθ 1 one_ne_zero with hS
  refine T.kxConst_of m hTm g A B kt l cs fun q hq ↦ ?_
  have hok' := (T.kxOK_spec m hTm A B kt l cs hok).2
  have hp : S.p = Polynomial.C ((1 : T.F m) ^ 2) * GPoly.toPoly (T.MP m hTm) A := rfl
  have hpc : ∀ q' : Fin cs.length, S.p.eval ((T.MP m hTm).sem (kqC Fc ks m cs q')) ≠ 0 :=
    fun q' ↦ by
    rw [hp, eval_mul, eval_C, one_pow, one_mul]; exact (hok' q' q'.2).2.2.1
  have hbadc : ∀ q' : Fin cs.length,
      ¬ algebraMap (T.F m) (AlgebraicClosure (T.F m)) ((T.MP m hTm).sem (kqC Fc ks m cs q')) = 0 :=
    fun q' h0 ↦ (hok' q' q'.2).1 ((map_eq_zero_iff _ (algebraMap (T.F m) _).injective).mp h0)
  obtain ⟨ζ, hζ, hζe⟩ := S.kx_resid_const (K := AlgebraicClosure (T.F m))
    (Polynomial.C (T.val m g)′ * X)
    (T.keS_hx m hTr A hsq hdegA θ hθ 1 one_ne_zero (by omega) hk) (fun c ↦ deriv_algebraMap c)
    (fun α ↦ α = 0) (T.kxS_good m MS.hyp hk) (T.keS_constC m)
    (fun q' : Fin cs.length ↦ (T.MP m hTm).sem (kqC Fc ks m cs q')) hbadc
    (Polynomial.C ((1 : T.F m) ^ (2 * l) / 1) * GPoly.toPoly (T.MP m hTm) B) l _ hb
    _ (fun q' ↦ X ^ kt * GPoly.toPoly (T.MP m hTm) (prodLinG Fc ks m (cs.eraseIdx q'))) hDR
    (T.kx_Rne m hTm A B kt l cs hok) hDoff hbP hpc
    rfl hbm sI c u hcd
    (fun i hi ↦ ⟨(hu i hi).1, T.keS_mem m hTr A hsq hdegA θ hθ 1 one_ne_zero _ (hu i hi).2⟩) v
    (T.keS_mem m hTr A hsq hdegA θ hθ 1 one_ne_zero _ hv) (by rw [hby]; exact heq) ⟨q, hq⟩
  have hQ : (T.MP m hTm).sem (kxQ Fc ks m g A B kt l cs q) = ζ := by
    rw [T.sem_kxQ m hTm, T.sem_kxD m hTm, T.sem_kxR m hTm, T.sem_eq_val m hTm g]
    simp only [hp, eval_mul, eval_C, one_pow, div_one, one_mul, eval_pow, eval_X] at hζe
    have hne : ((T.val m g)′ * (T.MP m hTm).sem (kqC Fc ks m cs q) -
        ((T.MP m hTm).sem (kqC Fc ks m cs q))′) *
        ((GPoly.toPoly (T.MP m hTm) (prodLinG Fc ks m (cs.eraseIdx q))).eval
          ((T.MP m hTm).sem (kqC Fc ks m cs q)) * (T.MP m hTm).sem (kqC Fc ks m cs q) ^ kt *
        (GPoly.toPoly (T.MP m hTm) A).eval ((T.MP m hTm).sem (kqC Fc ks m cs q)) ^ l) ≠ 0 := by
      have h1 := (hok' q hq).2.1
      rw [T.sem_kxR m hTm] at h1
      have h2 := T.kxD_ne m MS.hyp hk cs q (hok' q hq).1
      rw [T.sem_kxD m hTm, T.sem_eq_val m hTm g] at h2
      exact mul_ne_zero h2 h1
    rw [div_eq_iff (pow_ne_zero 2 hne)]
    rw [hζe]
    ring
  rw [hQ, hζ]

set_option maxHeartbeats 2000000 in
-- the same set-up as `kx_forward_pell`
open Classical in
/-- **Forward, by the Manin certificate with `diff` steps**: no Liouville form when
`√A(0) ∈ Fₘ`. -/
theorem kx_forward_pellE (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (hok : kxOK Fc ks m A B kt l cs = true)
    (hcst : kxConst Fc ks m g A B kt l cs = true) (hrep : kxRepOK Fc ks m g A B kt l cs = true)
    (gg : ℕ) (hgg : degG (MO Fc ks m) A ≤ 2 * gg + 1) (hTm : T.Tr m)
    (q1 : Fin cs.length) (hmq1 : kxMNm Fc ks m g A B kt l cs q1 ≠ 0)
    (hcert : PellManin.CertD (GPoly.toPoly (T.MP m hTm) A) gg
      (0 :: List.ofFn fun q : Fin cs.length ↦ (T.MP m hTm).sem (kqC Fc ks m cs q))
      ((T.MP m hTm).sem (kqC Fc ks m cs q1)))
    (θ : L) (hθ : θ ^ 2 = T.evP m A) {ι : Type} (sI : Finset ι)
    (c u : ι → L) (hcd : ∀ i ∈ sI, (c i)′ = 0)
    (hu : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (v : L) (hv : v ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (heq : T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ =
      v′ + ∑ i ∈ sI, c i * logDeriv (u i))
    (rts : List L) (hrl : rts.length = (kxGens Fc ks m g A B kt l cs).length)
    (hrts : ∀ i (hi : i < rts.length) (hi' : i < (kxGens Fc ks m g A B kt l cs).length),
      rts[i] ^ 2 = ((kxGens Fc ks m g A B kt l cs)[i] : L) ∧ rts[i]′ = 0) : False := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hsq := GPoly.squarefreeCheck_sound (T.MP m hTm) hsqc
  have hdeg1 : (GPoly.toPoly (T.MP m hTm) A).natDegree = degG (MO Fc ks m) A :=
    (degG_eq (T.MP m hTm) A).symm
  have hdegA : 0 < (GPoly.toPoly (T.MP m hTm) A).natDegree := by rw [hdeg1]; exact hdegpos
  have hA0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
  obtain ⟨rtsF, hFl, hFv⟩ := T.roots_F m rts (fun i hi ↦ (hrts i hi (by omega)).2)
  have hrlF : rtsF.length = (kxGens Fc ks m g A B kt l cs).length := by rw [hFl, hrl]
  have hrsF : ∀ i (hi : i < rtsF.length) (hi' : i < (kxGens Fc ks m g A B kt l cs).length),
      rtsF[i] ^ 2 = ((kxGens Fc ks m g A B kt l cs)[i] : T.F m) := fun i hi hi' ↦ Subtype.ext (by
    rw [IntermediateField.coe_pow, hFv i hi (by omega), (hrts i (by omega) hi').1]; simp)
  obtain ⟨hb, hby, hbm, hDR, hDoff, hbP⟩ :=
    T.kx_data m hTr A hsq hdegA θ hθ (by omega) B kt l cs hA0
  set S := T.keS m hTr A hsq hdegA θ hθ 1 one_ne_zero with hS
  have hok0 := T.kxOK_spec m hTm A B kt l cs hok
  have hc0 : ∀ q : Fin cs.length, (T.MP m hTm).sem (kqC Fc ks m cs q) ≠ 0 := fun q ↦
    (hok0.2 q q.2).1
  have hRne := T.kx_Rne m hTm A B kt l cs hok
  have hcinj := T.kx_cinj m hTm A B kt l cs hok
  obtain ⟨hβ, hres, hρ⟩ := T.kxm_abs m MS.hyp hk A B kt l cs hok hcst hrep rtsF hrlF hrsF
  set k : Fin (kxCls Fc ks m g A B kt l cs).length := kxCl m g A B kt l cs q1 with hkdef
  have hp0v : (S.p.map (algebraMap (T.F m) (AlgebraicClosure (T.F m)))).eval 0 =
      algebraMap (T.F m) _ ((T.MP m hTm).sem (A.getD 0 (MO Fc ks m).zero)) := by
    rw [eval_map, ← map_zero (algebraMap (T.F m) (AlgebraicClosure (T.F m))), eval₂_at_apply]
    congr 1
    change (Polynomial.C ((1 : T.F m) ^ 2) * _).eval 0 = _
    rw [eval_mul, eval_C, one_pow, one_mul, T.toPoly_eval_zero m hTm]
  have hc0K : ∀ q : Fin cs.length, (T.MP m hTm).sem (kqC Fc ks m cs q) ≠ 0 := hc0
  have ha0v : (T.MP m hTm).sem (A.getD 0 (MO Fc ks m).zero) ≠ 0 := hok0.1
  -- `β₀ = √A(0)` in the algebraic closure
  obtain ⟨β₀, hβ₀2⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap (T.F m) (AlgebraicClosure (T.F m))
      ((T.MP m hTm).sem (A.getD 0 (MO Fc ks m).zero))) (n := 2) two_pos
  have hβ0 : β₀ ≠ 0 := fun h ↦ by
    rw [h, zero_pow two_ne_zero] at hβ₀2
    exact ha0v ((map_eq_zero_iff _ (algebraMap (T.F m) _).injective).mp hβ₀2.symm)
  have hv0 : β₀ ^ S.n = (S.p.map (algebraMap (T.F m) (AlgebraicClosure (T.F m)))).eval 0 := by
    rw [hp0v]; exact hβ₀2
  -- the certificate
  have hSp : S.p = GPoly.toPoly (T.MP m hTm) A := by
    change Polynomial.C ((1 : T.F m) ^ 2) * GPoly.toPoly (T.MP m hTm) A = _
    rw [one_pow, map_one, one_mul]
  have hgS : S.p.natDegree ≤ 2 * gg + 1 := by rw [hSp, hdeg1]; exact hgg
  have hnorel := S.hnorel_multi_gen (K := AlgebraicClosure (T.F m)) (fun c ↦ deriv_algebraMap c)
    rfl gg hgS (fun q : Fin cs.length ↦ (T.MP m hTm).sem (kqC Fc ks m cs q)) _ hcinj hc0K
    (fun q ↦ ⟨(hβ q).1, (hβ q).2⟩) (fun q ↦ kxMNm Fc ks m g A B kt l cs q) (kxCl m g A B kt l cs)
    β₀ hβ0 hv0 k q1 rfl hmq1 (by rw [hSp]; exact hcert)
  exact S.kxe_norel (K := (AlgebraicClosure (T.F m))) (T.val m g)′
    (T.keS_hx m hTr A hsq hdegA θ hθ 1 one_ne_zero (by omega) hk) (fun c ↦ deriv_algebraMap c)
    (T.kxS_good m MS.hyp hk) (T.keS_constC m)
    (fun q : Fin cs.length ↦ (T.MP m hTm).sem (kqC Fc ks m cs q)) _ hcinj hc0K
    (fun q ↦ ⟨(hβ q).1, (hβ q).2⟩) (fun q ↦ kxMNm Fc ks m g A B kt l cs q) (kxCl m g A B kt l cs) _
    (Polynomial.C ((1 : T.F m) ^ (2 * l) / 1) * GPoly.toPoly (T.MP m hTm) B) l _ hb
    _ (fun q' ↦ X ^ kt * GPoly.toPoly (T.MP m hTm) (prodLinG Fc ks m (cs.eraseIdx q'))) hDR hRne
    hDoff hbP hres rfl β₀ hβ0 hv0 k ⟨q1, rfl, hmq1⟩ hρ hnorel hbm sI c u hcd
    (fun i hi ↦ ⟨(hu i hi).1, T.keS_mem m hTr A hsq hdegA θ hθ 1 one_ne_zero _ (hu i hi).2⟩) v
    (T.keS_mem m hTr A hsq hdegA θ hθ 1 one_ne_zero _ hv) (by rw [hby]; exact heq)

open Classical in
/-- **Not elementary, by the Manin certificate with `diff` steps**, when the certificate holds in
every realization of the tower (`√A(0) ∈ Fₘ`). -/
theorem kx_not_elementary_pellE (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (hok : kxOK Fc ks m A B kt l cs = true)
    (hcst : kxConst Fc ks m g A B kt l cs = true) (hrep : kxRepOK Fc ks m g A B kt l cs = true)
    (gg : ℕ) (hgg : degG (MO Fc ks m) A ≤ 2 * gg + 1)
    (q1 : Fin cs.length) (hmq1 : kxMNm Fc ks m g A B kt l cs q1 ≠ 0)
    (HP : ∀ (E : Type u) [Field E] [Differential E] [CharZero E]
      (TE : MTower Fc ks (constants E) E) (_ : TE.n = m + 1) (hTm : TE.Tr m),
      PellManin.CertD (GPoly.toPoly (TE.MP m hTm) A) gg
        (0 :: List.ofFn fun q : Fin cs.length ↦ (TE.MP m hTm).sem (kqC Fc ks m cs q))
        ((TE.MP m hTm).sem (kqC Fc ks m cs q1))) :
    ¬ HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ) := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hκs : ∀ κ' ∈ kxGens Fc ks m g A B kt l cs, κ' ≠ 0 :=
    (kxGens_spec (Fc := Fc) (ks := ks) m g A B kt l cs).2
  intro hf
  obtain ⟨E, _, _, _, TE, θE, rts, ι, sI, c, u, v, hTEn, hθE, hrl, hrts, hcd, hu, hv, heq⟩ :=
    T.kqm_lift m hn A θ hθ hgen _ hf _ hκs
  have MSE := TE.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTmE : TE.Tr m := MSE.hyp.tr.of_succ
  exact TE.kx_forward_pellE hmon hdeg m hTEn hc hk A hsqc hdegpos B kt l cs hok hcst hrep
    gg hgg hTmE q1 hmq1 (HP E TE hTEn hTmE) θE hθE sI c u hcd hu v hv heq rts hrl hrts

end MTower

end Curves.MT
