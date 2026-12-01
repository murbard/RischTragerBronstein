import RischTragerBronstein.Mixed.KXForwardPellE
import RischTragerBronstein.Mixed.PellLinAdapter
import RischTragerBronstein.Mixed.PellLCheck

/-!
# The Mordell–Weil exception of `kxDecide` by the Manin certificate for a combination of poles

`kx_forward_pellE` needs a certificate reading one pole: the row `(1, c, c², …)` derivable. With
several poles related among themselves (`θ² = t⁴ − t² + x²` at `t = 1, −1`:
`Δ₁ + Δ₋₁ + 2δ₀ ~ 0`) no such row is derivable, and the residue divisor of the integrand
(`Δ₁ − Δ₋₁` for `t θ/(x (t² − 1))`) may still have no multiple that is principal modulo `δ₀` and
the places at infinity. What is derivable then is a combination `∑_q ν_q (1, c_q, c_q², …)`,
which gives one linear relation on the multiplicities of any principal divisor supported at the
points (`pell_multi_lin`).

* `kxLW q₁ νs`: the code of `W = ∑_q ν_q m_q γ_q c_q ∏_{i≠q} (c_q − c_i)`, the sum over the
  poles `q` of the square class of `q₁`, `γ_q = c̃_q (η c_q − c_q′) R_q / B(c_q)` (the ordinate
  of the pole is `β_q = γ_q ∏_{T} √g`, with the same last factor for the whole class).
* **`kx_forward_pellL`**: for `θ² = A(t)` over `t = exp(…)`, `deg A ≤ 2g + 1`, a certificate
  `PellManin.CertL A g (0 :: poles) a` with `a_k = ∑_q ν_q c_qᵏ` and `W ≠ 0`: no Liouville form
  (`hnorel_multi_lin`, `kxe_norel`). No parity, no `kxZ`.
* **`kx_not_elementary_pellL`**: the same at the decider's level.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

/-- `∑_{i<n} f i` on codes. -/
def sumN {α : Type*} (O : COps α) (f : ℕ → α) : ℕ → α
  | 0 => O.zero
  | n + 1 => O.add (sumN O f n) (f n)

lemma sem_sumN {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
    (f : ℕ → α) (n : ℕ) : M.sem (sumN O f n) = ∑ i ∈ Finset.range n, M.sem (f i) := by
  induction n with
  | zero => simp [sumN, M.sem_zero]
  | succ n ih => rw [sumN, M.sem_add, ih, Finset.sum_range_succ]

section Codes

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
variable (m : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))

/-- The term of the pole `q` in `kxLW`: `ν_q m_q γ_q c_q ∏_{i≠q} (c_q − c_i)` when `q` is in the
square class of `q₁`, else `0`. -/
def kxLT (q1 : ℕ) (νs : List (LC m)) (q : ℕ) : LC m :=
  if (kxRep Fc ks m g A B kt l cs q).1 = (kxRep Fc ks m g A B kt l cs q1).1 then
    (MO Fc ks m).mul (νs.getD q (MO Fc ks m).zero)
      ((MO Fc ks m).mul
        ((MO Fc ks m).mul
          (mcst Fc ks m ((kxMNm Fc ks m g A B kt l cs q : ℚ) * (kxRep Fc ks m g A B kt l cs q).2))
          ((MO Fc ks m).mul
            ((MO Fc ks m).mul (kxD Fc ks m g cs q) (kxR Fc ks m A kt l cs q))
            ((MO Fc ks m).inv (evalGC Fc ks m B (kqC Fc ks m cs q)))))
        ((MO Fc ks m).mul (kqC Fc ks m cs q)
          (evalGC Fc ks m (prodLinG Fc ks m (cs.eraseIdx q)) (kqC Fc ks m cs q))))
  else (MO Fc ks m).zero

/-- **The weighted sum of the certificate for a combination**, for the class of the pole `q₁`:
`W = ∑_q ν_q m_q γ_q c_q ∏_{i≠q} (c_q − c_i)`. -/
def kxLW (q1 : ℕ) (νs : List (LC m)) : LC m :=
  sumN (MO Fc ks m) (kxLT Fc ks m g A B kt l cs q1 νs) cs.length

end Codes

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

variable [Fact (Irreducible (toPoly (fKc Fc)))]

section Sem

variable (m : ℕ) (hm : T.Tr m) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))

lemma sem_kxLT_pos (q1 : ℕ) (νs : List (LC m)) (q : ℕ)
    (hq : (kxRep Fc ks m g A B kt l cs q).1 = (kxRep Fc ks m g A B kt l cs q1).1) :
    (T.MP m hm).sem (kxLT Fc ks m g A B kt l cs q1 νs q) =
      (T.MP m hm).sem (νs.getD q (MO Fc ks m).zero) *
        ((((kxMNm Fc ks m g A B kt l cs q : ℚ) * (kxRep Fc ks m g A B kt l cs q).2 : ℚ) : T.F m) *
          ((T.MP m hm).sem (kxD Fc ks m g cs q) * (T.MP m hm).sem (kxR Fc ks m A kt l cs q) *
            ((GPoly.toPoly (T.MP m hm) B).eval ((T.MP m hm).sem (kqC Fc ks m cs q)))⁻¹) *
          ((T.MP m hm).sem (kqC Fc ks m cs q) *
            (GPoly.toPoly (T.MP m hm) (prodLinG Fc ks m (cs.eraseIdx q))).eval
              ((T.MP m hm).sem (kqC Fc ks m cs q)))) := by
  rw [kxLT, if_pos hq, (T.MP m hm).sem_mul, (T.MP m hm).sem_mul, (T.MP m hm).sem_mul,
    T.sem_mcst m hm, (T.MP m hm).sem_mul, (T.MP m hm).sem_mul, (T.MP m hm).sem_inv,
    T.sem_evalGC m hm, (T.MP m hm).sem_mul, T.sem_evalGC m hm]

lemma sem_kxLT_neg (q1 : ℕ) (νs : List (LC m)) (q : ℕ)
    (hq : ¬ (kxRep Fc ks m g A B kt l cs q).1 = (kxRep Fc ks m g A B kt l cs q1).1) :
    (T.MP m hm).sem (kxLT Fc ks m g A B kt l cs q1 νs q) = 0 := by
  rw [kxLT, if_neg hq, (T.MP m hm).sem_zero]

omit [Fact (Irreducible (toPoly (fKc Fc)))] in
/-- `∏_{i≠q} (c_q − c_i)` as the value of the code `prodLinG (cs.eraseIdx q)` at `c_q`. -/
lemma eval_prodLin_erase (q : Fin cs.length) :
    (GPoly.toPoly (T.MP m hm) (prodLinG Fc ks m (cs.eraseIdx q))).eval
        ((T.MP m hm).sem (kqC Fc ks m cs q)) =
      ∏ i ∈ Finset.univ.erase q,
        ((T.MP m hm).sem (kqC Fc ks m cs q) - (T.MP m hm).sem (kqC Fc ks m cs i)) := by
  have h1 := T.prodLin_eraseIdx m hm cs q q.2
  have h2 : GPoly.toPoly (T.MP m hm) (prodLinG Fc ks m cs) =
      ∏ i : Fin cs.length, (X - Polynomial.C ((T.MP m hm).sem (kqC Fc ks m cs i))) := by
    rw [T.toPoly_prodLinG m hm, ← Fin.prod_univ_fun_getElem]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [kqC, List.getD_eq_getElem _ _ i.2]
  rw [h2, ← Finset.mul_prod_erase Finset.univ
    (fun i : Fin cs.length ↦ X - Polynomial.C ((T.MP m hm).sem (kqC Fc ks m cs i)))
    (Finset.mem_univ q)] at h1
  have h3 := mul_left_cancel₀ (X_sub_C_ne_zero _) h1
  rw [← h3, eval_prod]
  simp

end Sem

set_option maxHeartbeats 2000000 in
-- the same set-up as `kx_forward_pellE`
open Classical in
/-- **Forward, by the Manin certificate for a combination of the poles**: no Liouville form. -/
theorem kx_forward_pellL (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (hok : kxOK Fc ks m A B kt l cs = true)
    (hcst : kxConst Fc ks m g A B kt l cs = true) (hrep : kxRepOK Fc ks m g A B kt l cs = true)
    (gg : ℕ) (hgg : degG (MO Fc ks m) A ≤ 2 * gg + 1) (hTm : T.Tr m)
    (q1 : Fin cs.length) (hmq1 : kxMNm Fc ks m g A B kt l cs q1 ≠ 0)
    (νs : List (LC m)) (a : ℕ → T.F m)
    (hcert : PellManin.CertL (GPoly.toPoly (T.MP m hTm) A) gg
      (0 :: List.ofFn fun q : Fin cs.length ↦ (T.MP m hTm).sem (kqC Fc ks m cs q)) a)
    (ha : ∀ k < gg + (cs.length + 1), a k = ∑ q : Fin cs.length,
      (T.MP m hTm).sem (νs.getD q (MO Fc ks m).zero) * (T.MP m hTm).sem (kqC Fc ks m cs q) ^ k)
    (hW : (T.MP m hTm).sem (kxLW Fc ks m g A B kt l cs q1 νs) ≠ 0)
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
  -- the weighted sum of the certificate, on the abstract ordinates
  have hWabs : ∑ q : Fin cs.length, (T.MP m hTm).sem (νs.getD q (MO Fc ks m).zero) *
      (((Differential.SuperData.mK (fun q : Fin cs.length ↦ kxMNm Fc ks m g A B kt l cs q)
          (kxCl m g A B kt l cs) k q : ℕ) : T.F m) *
        (((kxRep Fc ks m g A B kt l cs q).2 : T.F m) *
          SqrtIndep.prodRoots rtsF (kxRep Fc ks m g A B kt l cs q).1 *
          ((T.MP m hTm).sem (kxD Fc ks m g cs q) * (T.MP m hTm).sem (kxR Fc ks m A kt l cs q) /
            (GPoly.toPoly (T.MP m hTm) B).eval ((T.MP m hTm).sem (kqC Fc ks m cs q)))) *
        ((T.MP m hTm).sem (kqC Fc ks m cs q) * ∏ i ∈ Finset.univ.erase q,
          ((T.MP m hTm).sem (kqC Fc ks m cs q) - (T.MP m hTm).sem (kqC Fc ks m cs i)))) ≠ 0 := by
    have e : ∑ q : Fin cs.length, (T.MP m hTm).sem (νs.getD q (MO Fc ks m).zero) *
        (((Differential.SuperData.mK (fun q : Fin cs.length ↦ kxMNm Fc ks m g A B kt l cs q)
            (kxCl m g A B kt l cs) k q : ℕ) : T.F m) *
          (((kxRep Fc ks m g A B kt l cs q).2 : T.F m) *
            SqrtIndep.prodRoots rtsF (kxRep Fc ks m g A B kt l cs q).1 *
            ((T.MP m hTm).sem (kxD Fc ks m g cs q) * (T.MP m hTm).sem (kxR Fc ks m A kt l cs q) /
              (GPoly.toPoly (T.MP m hTm) B).eval ((T.MP m hTm).sem (kqC Fc ks m cs q)))) *
          ((T.MP m hTm).sem (kqC Fc ks m cs q) * ∏ i ∈ Finset.univ.erase q,
            ((T.MP m hTm).sem (kqC Fc ks m cs q) - (T.MP m hTm).sem (kqC Fc ks m cs i)))) =
        SqrtIndep.prodRoots rtsF (kxRep Fc ks m g A B kt l cs q1).1 *
          (T.MP m hTm).sem (kxLW Fc ks m g A B kt l cs q1 νs) := by
      rw [kxLW, sem_sumN, ← Fin.sum_univ_eq_sum_range
        (fun i ↦ (T.MP m hTm).sem (kxLT Fc ks m g A B kt l cs q1 νs i)) cs.length, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : (kxRep Fc ks m g A B kt l cs q).1 = (kxRep Fc ks m g A B kt l cs q1).1
      · have hcl : kxCl m g A B kt l cs q = k := (kxCl_eq_iff m g A B kt l cs q k).mpr
          (hq.trans (kxCls_get_kxCl m g A B kt l cs q1).symm)
        have hmk : Differential.SuperData.mK
            (fun q : Fin cs.length ↦ kxMNm Fc ks m g A B kt l cs q) (kxCl m g A B kt l cs) k q =
            kxMNm Fc ks m g A B kt l cs q := if_pos hcl
        rw [T.sem_kxLT_pos m hTm g A B kt l cs q1 νs q hq, hmk,
          ← T.eval_prodLin_erase m hTm cs q, hq]
        push_cast
        ring
      · have hcl : ¬ kxCl m g A B kt l cs q = k := fun h ↦ hq
          (((kxCl_eq_iff m g A B kt l cs q k).mp h).trans (kxCls_get_kxCl m g A B kt l cs q1))
        have hmk : Differential.SuperData.mK
            (fun q : Fin cs.length ↦ kxMNm Fc ks m g A B kt l cs q) (kxCl m g A B kt l cs) k q =
            0 := if_neg hcl
        rw [T.sem_kxLT_neg m hTm g A B kt l cs q1 νs q hq, hmk]
        simp
    rw [e]
    exact mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul (hβ q1).1)) hW
  have hnorel := S.hnorel_multi_lin (K := AlgebraicClosure (T.F m)) (fun c ↦ deriv_algebraMap c)
    rfl gg hgS (fun q : Fin cs.length ↦ (T.MP m hTm).sem (kqC Fc ks m cs q)) _ hcinj hc0K
    (fun q ↦ ⟨(hβ q).1, (hβ q).2⟩) (fun q ↦ kxMNm Fc ks m g A B kt l cs q) (kxCl m g A B kt l cs)
    β₀ hβ0 hv0 k a (fun q ↦ (T.MP m hTm).sem (νs.getD q (MO Fc ks m).zero))
    (by rw [hSp]; exact hcert) ha hWabs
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
/-- **Not elementary, by the Manin certificate for a combination of the poles**, when the
certificate holds in every realization of the tower. -/
theorem kx_not_elementary_pellL (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (hok : kxOK Fc ks m A B kt l cs = true)
    (hcst : kxConst Fc ks m g A B kt l cs = true) (hrep : kxRepOK Fc ks m g A B kt l cs = true)
    (gg : ℕ) (hgg : degG (MO Fc ks m) A ≤ 2 * gg + 1)
    (q1 : Fin cs.length) (hmq1 : kxMNm Fc ks m g A B kt l cs q1 ≠ 0)
    (νs : List (LC m))
    (HP : ∀ (E : Type u) [Field E] [Differential E] [CharZero E]
      (TE : MTower Fc ks (constants E) E) (_ : TE.n = m + 1) (hTm : TE.Tr m),
      (TE.MP m hTm).sem (kxLW Fc ks m g A B kt l cs q1 νs) ≠ 0 ∧
      ∃ a : ℕ → TE.F m, PellManin.CertL (GPoly.toPoly (TE.MP m hTm) A) gg
        (0 :: List.ofFn fun q : Fin cs.length ↦ (TE.MP m hTm).sem (kqC Fc ks m cs q)) a ∧
        ∀ k < gg + (cs.length + 1), a k = ∑ q : Fin cs.length,
          (TE.MP m hTm).sem (νs.getD q (MO Fc ks m).zero) *
            (TE.MP m hTm).sem (kqC Fc ks m cs q) ^ k) :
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
  obtain ⟨hW, a, hcert, ha⟩ := HP E TE hTEn hTmE
  exact TE.kx_forward_pellL hmon hdeg m hTEn hc hk A hsqc hdegpos B kt l cs hok hcst hrep
    gg hgg hTmE q1 hmq1 νs a hcert ha hW θE hθE sI c u hcd hu v hv heq rts hrl hrts

end MTower

end Curves.MT
