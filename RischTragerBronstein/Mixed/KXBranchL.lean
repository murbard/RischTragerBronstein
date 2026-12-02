import RischTragerBronstein.Mixed.KXBranch
import RischTragerBronstein.Mixed.KXPellLDecide

/-!
# Poles at a branch point above `t = 0` related among themselves: the certificate of a
combination

`θ² = A(t)`, `t` an exponential level, `A` squarefree of odd degree with `A(0) = 0` (one point
`P₀` above `t = 0`), simple poles at constants `c_q ≠ 0`. `kxDecideBrD` (`KXBranch.lean`) reads
one pole: a certificate whose row is `(1, c_q, c_q², …)`. When the poles are related among
themselves (`θ² = t³ + (x² − 5) t² + 6 t`: `div((θ − x t)/(θ + x t)) = Δ₂ + Δ₃`) no such row is
derivable, and the residue divisor (`Δ₃ − Δ₂` for `θ/(x (t − 2)(t − 3))`) may still have no
principal multiple. As in session 13 (a72, `PellLin`), a combination `∑_q ν_q (1, c_q, c_q², …)`
of rows of the poles is derivable, and gives one linear relation (R) on the multiplicities of any
principal divisor supported at the points above the poles. At a branch point the points of the
certificate are the poles **alone** (`kxe_norel_br`: no term above `t = 0`), so the weighted sum
has no factor `c_q`:

  `W = ∑_q ν_q m_q γ_q ∏_{i≠q} (c_q − c_i) ≠ 0`   (sum over the square class of `q₁`).

* **`SuperData.hnorel_br_lin`**: the hypothesis of `kxe_norel_br` from `CertL A g (poles) a`,
  `a_k = ∑_q ν_q c_qᵏ` and `W ≠ 0` (`no_div_multi_lin`). No parity.
* `kxLTB`, `kxLWB` (the code of `W`), `sem_kxLTB_pos`, `sem_kxLTB_neg`;
  **`kx_forward_pellBL`**, `kx_not_elementary_pellBL`.
* `kxPellBLOK` (at least two poles, `A(0) = 0`, `kxOKq`, constant squared residues,
  representatives, a pair `(mu, ν)` of `pellLFind` with the poles as the points, `W ≠ 0` for some
  pole of non-zero multiplicity, `pellLChk`), **`kxPellBLOK_not_elementary`**;
  `kxDecideBrDL` (`kxDecideBrD`, then `kxPellBLOK`), **`kxDecideBrDL_correct`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace SuperData

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable [Field K] [CharZero K] [Algebra C K] [Differential K] [IsAlgClosed K]
variable (S : SuperData C L)

open Classical in
/-- **The hypothesis of `kxe_norel_br` from the certificate of a combination of the poles**:
no `f ≠ 0` has the finite orders `N · Δ_{k₀}` (`N > 0`) when the weighted sum `W` of the
combination is not zero. -/
theorem hnorel_br_lin (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (hn2 : S.n = 2) (g : ℕ) (hg : S.p.natDegree ≤ 2 * g + 1)
    {r nk : ℕ} (c β : Fin r → C) (hc : Function.Injective c)
    (hβ : ∀ q, β q ≠ 0 ∧ β q ^ S.n = S.p.eval (c q)) (m : Fin r → ℕ) (cl : Fin r → Fin nk)
    (k0 : Fin nk) (a : ℕ → C) (ν : Fin r → C)
    (hcert : PellManin.CertL S.p g (List.ofFn c) a)
    (ha : ∀ k < g + r, a k = ∑ q, ν q * c q ^ k)
    (hW : ∑ q, ν q * ((mK m cl k0 q : C) * β q *
      ∏ i ∈ Finset.univ.erase q, (c q - c i)) ≠ 0) :
    ∀ f : C⟮S.x⟯⟮S.y⟯, f ≠ 0 → ∀ N : ℕ, 0 < N →
      ¬ ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
        (S.ordAt K f α β' : ℚ) = N * dK c β m cl k0 (α, β') := by
  intro f hf N hN hord
  refine S.no_div_multi_lin (K := K) hK hn2 g hg c (fun q ↦ algebraMap C K (β q)) hc
    (fun q ↦ ⟨(_root_.map_ne_zero _).mpr (hβ q).1, by
      rw [eval_map, eval₂_at_apply, ← (hβ q).2, map_pow, hn2]⟩)
    (fun q ↦ N * mK m cl k0 q) a ν hcert ha ?_ f hf (fun α β' hv ↦ ?_)
  · have e : ∑ j, algebraMap C K (ν j) * ((((N * mK m cl k0 j : ℕ)) : K) *
        algebraMap C K (β j) *
        ∏ i ∈ Finset.univ.erase j, (algebraMap C K (c j) - algebraMap C K (c i))) =
        (N : K) * algebraMap C K (∑ q, ν q * ((mK m cl k0 q : C) * β q *
          ∏ i ∈ Finset.univ.erase q, (c q - c i))) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [map_mul, map_prod, map_sub, map_natCast, Nat.cast_mul]
      ring
    rw [e]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') ((_root_.map_ne_zero _).mpr hW)
  · apply Int.cast_injective (α := ℚ)
    rw [hord α β' hv]
    push_cast
    rw [dK, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring

end SuperData

end Differential

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX PellManin

universe u

section Codes

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
variable (m : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))

/-- The term of the pole `q` in `kxLWB`: `ν_q m_q γ_q ∏_{i≠q} (c_q − c_i)` when `q` is in the
square class of `q₁`, else `0`. -/
def kxLTB (q1 : ℕ) (νs : List (LC m)) (q : ℕ) : LC m :=
  if (kxRep Fc ks m g A B kt l cs q).1 = (kxRep Fc ks m g A B kt l cs q1).1 then
    (MO Fc ks m).mul (νs.getD q (MO Fc ks m).zero)
      ((MO Fc ks m).mul
        ((MO Fc ks m).mul
          (mcst Fc ks m ((kxMNm Fc ks m g A B kt l cs q : ℚ) * (kxRep Fc ks m g A B kt l cs q).2))
          ((MO Fc ks m).mul
            ((MO Fc ks m).mul (kxD Fc ks m g cs q) (kxR Fc ks m A kt l cs q))
            ((MO Fc ks m).inv (evalGC Fc ks m B (kqC Fc ks m cs q)))))
        (evalGC Fc ks m (prodLinG Fc ks m (cs.eraseIdx q)) (kqC Fc ks m cs q)))
  else (MO Fc ks m).zero

/-- **The weighted sum of the certificate for a combination at a branch point**, for the class
of the pole `q₁`: `W = ∑_q ν_q m_q γ_q ∏_{i≠q} (c_q − c_i)`. -/
def kxLWB (q1 : ℕ) (νs : List (LC m)) : LC m :=
  sumN (MO Fc ks m) (kxLTB Fc ks m g A B kt l cs q1 νs) cs.length

end Codes

section Check

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)

/-- **The conditions of the certificate for a combination of the poles at a branch point**,
with its search (`pellLFind`, the points of the certificate the poles alone). -/
def kxPellBLOK (m : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) : Bool :=
  decide (2 ≤ cs.length) && (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) &&
  kxOKq Fc ks m A B kt l cs && kxConst Fc ks m g A B kt l cs &&
  kxRepOK Fc ks m g A B kt l cs &&
  match pellLFind Fc ks m A (degG (MO Fc ks m) A / 2) (kxPellTsB Fc ks m cs)
      (kxPellTsB Fc ks m cs) with
  | none => false
  | some p => p.2.any fun s ↦
      ((List.finRange cs.length).any fun q1 ↦
        kxMNm Fc ks m g A B kt l cs q1 != 0 &&
          !(MO Fc ks m).isZero (kxLWB Fc ks m g A B kt l cs q1 s.2)) &&
      pellLChk (MO Fc ks m) A (degG (MO Fc ks m) A / 2) (kxPellTsB Fc ks m cs)
        (kxPellTsB Fc ks m cs) s.2 p.1 s.1

/-- **The decider with poles at a branch point**: `kxDecideBrD` (a squared residue that is not
constant, or a certificate reading one pole), then the certificate of a combination
(`kxPellBLOK`, at least two poles). -/
def kxDecideBrDL (m : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) :
    Option Bool :=
  match kxDecideBrD Fc ks m g A B kt l cs with
  | some b => some b
  | none => if kxPellBLOK Fc ks m g A B kt l cs then some false else none

end Check

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

variable [Fact (Irreducible (toPoly (fKc Fc)))]

section Sem

variable (m : ℕ) (hm : T.Tr m) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))

lemma sem_kxLTB_pos (q1 : ℕ) (νs : List (LC m)) (q : ℕ)
    (hq : (kxRep Fc ks m g A B kt l cs q).1 = (kxRep Fc ks m g A B kt l cs q1).1) :
    (T.MP m hm).sem (kxLTB Fc ks m g A B kt l cs q1 νs q) =
      (T.MP m hm).sem (νs.getD q (MO Fc ks m).zero) *
        ((((kxMNm Fc ks m g A B kt l cs q : ℚ) * (kxRep Fc ks m g A B kt l cs q).2 : ℚ) : T.F m) *
          ((T.MP m hm).sem (kxD Fc ks m g cs q) * (T.MP m hm).sem (kxR Fc ks m A kt l cs q) *
            ((GPoly.toPoly (T.MP m hm) B).eval ((T.MP m hm).sem (kqC Fc ks m cs q)))⁻¹) *
          (GPoly.toPoly (T.MP m hm) (prodLinG Fc ks m (cs.eraseIdx q))).eval
              ((T.MP m hm).sem (kqC Fc ks m cs q))) := by
  rw [kxLTB, if_pos hq, (T.MP m hm).sem_mul, (T.MP m hm).sem_mul, (T.MP m hm).sem_mul,
    T.sem_mcst m hm, (T.MP m hm).sem_mul, (T.MP m hm).sem_mul, (T.MP m hm).sem_inv,
    T.sem_evalGC m hm, T.sem_evalGC m hm]

lemma sem_kxLTB_neg (q1 : ℕ) (νs : List (LC m)) (q : ℕ)
    (hq : ¬ (kxRep Fc ks m g A B kt l cs q).1 = (kxRep Fc ks m g A B kt l cs q1).1) :
    (T.MP m hm).sem (kxLTB Fc ks m g A B kt l cs q1 νs q) = 0 := by
  rw [kxLTB, if_neg hq, (T.MP m hm).sem_zero]

end Sem

set_option maxHeartbeats 2000000 in
-- the set-up of `kx_forward_pellB`
open Classical in
/-- **Forward at a branch point, by the certificate of a combination of the poles**: no
Liouville form when `A(0) = 0`. -/
theorem kx_forward_pellBL (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = true)
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (hok : kxOKq Fc ks m A B kt l cs = true)
    (hcst : kxConst Fc ks m g A B kt l cs = true) (hrep : kxRepOK Fc ks m g A B kt l cs = true)
    (gg : ℕ) (hgg : degG (MO Fc ks m) A ≤ 2 * gg + 1) (hTm : T.Tr m)
    (q1 : Fin cs.length) (hmq1 : kxMNm Fc ks m g A B kt l cs q1 ≠ 0)
    (νs : List (LC m)) (a : ℕ → T.F m)
    (hcert : PellManin.CertL (GPoly.toPoly (T.MP m hTm) A) gg
      (List.ofFn fun q : Fin cs.length ↦ (T.MP m hTm).sem (kqC Fc ks m cs q)) a)
    (ha : ∀ k < gg + cs.length, a k = ∑ q : Fin cs.length,
      (T.MP m hTm).sem (νs.getD q (MO Fc ks m).zero) * (T.MP m hTm).sem (kqC Fc ks m cs q) ^ k)
    (hW : (T.MP m hTm).sem (kxLWB Fc ks m g A B kt l cs q1 νs) ≠ 0)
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
  have hok0 := T.kxOKq_spec m hTm A B kt l cs hok
  have hc0 : ∀ q : Fin cs.length, (T.MP m hTm).sem (kqC Fc ks m cs q) ≠ 0 := fun q ↦
    (hok0 q q.2).1
  have hRne := T.kx_RneQ m hTm A B kt l cs hok
  have hcinj := T.kx_cinjQ m hTm A B kt l cs hok
  obtain ⟨hβ, hres, hρ⟩ := T.kxm_absQ m MS.hyp hk A B kt l cs hok hcst hrep rtsF hrlF hrsF
  set k : Fin (kxCls Fc ks m g A B kt l cs).length := kxCl m g A B kt l cs q1 with hkdef
  have hSp : S.p = GPoly.toPoly (T.MP m hTm) A := by
    change Polynomial.C ((1 : T.F m) ^ 2) * GPoly.toPoly (T.MP m hTm) A = _
    rw [one_pow, map_one, one_mul]
  have hp0 : S.p.eval 0 = 0 := by
    rw [hSp, T.toPoly_eval_zero m hTm]
    exact ((T.MP m hTm).isZero_iff _).mp ha0
  have hgS : S.p.natDegree ≤ 2 * gg + 1 := by rw [hSp, hdeg1]; exact hgg
  -- the weighted sum of the certificate, on the abstract ordinates
  have hWabs : ∑ q : Fin cs.length, (T.MP m hTm).sem (νs.getD q (MO Fc ks m).zero) *
      (((Differential.SuperData.mK (fun q : Fin cs.length ↦ kxMNm Fc ks m g A B kt l cs q)
          (kxCl m g A B kt l cs) k q : ℕ) : T.F m) *
        (((kxRep Fc ks m g A B kt l cs q).2 : T.F m) *
          SqrtIndep.prodRoots rtsF (kxRep Fc ks m g A B kt l cs q).1 *
          ((T.MP m hTm).sem (kxD Fc ks m g cs q) * (T.MP m hTm).sem (kxR Fc ks m A kt l cs q) /
            (GPoly.toPoly (T.MP m hTm) B).eval ((T.MP m hTm).sem (kqC Fc ks m cs q)))) *
        ∏ i ∈ Finset.univ.erase q,
          ((T.MP m hTm).sem (kqC Fc ks m cs q) - (T.MP m hTm).sem (kqC Fc ks m cs i))) ≠ 0 := by
    have e : ∑ q : Fin cs.length, (T.MP m hTm).sem (νs.getD q (MO Fc ks m).zero) *
        (((Differential.SuperData.mK (fun q : Fin cs.length ↦ kxMNm Fc ks m g A B kt l cs q)
            (kxCl m g A B kt l cs) k q : ℕ) : T.F m) *
          (((kxRep Fc ks m g A B kt l cs q).2 : T.F m) *
            SqrtIndep.prodRoots rtsF (kxRep Fc ks m g A B kt l cs q).1 *
            ((T.MP m hTm).sem (kxD Fc ks m g cs q) * (T.MP m hTm).sem (kxR Fc ks m A kt l cs q) /
              (GPoly.toPoly (T.MP m hTm) B).eval ((T.MP m hTm).sem (kqC Fc ks m cs q)))) *
          ∏ i ∈ Finset.univ.erase q,
            ((T.MP m hTm).sem (kqC Fc ks m cs q) - (T.MP m hTm).sem (kqC Fc ks m cs i))) =
        SqrtIndep.prodRoots rtsF (kxRep Fc ks m g A B kt l cs q1).1 *
          (T.MP m hTm).sem (kxLWB Fc ks m g A B kt l cs q1 νs) := by
      rw [kxLWB, sem_sumN, ← Fin.sum_univ_eq_sum_range
        (fun i ↦ (T.MP m hTm).sem (kxLTB Fc ks m g A B kt l cs q1 νs i)) cs.length,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : (kxRep Fc ks m g A B kt l cs q).1 = (kxRep Fc ks m g A B kt l cs q1).1
      · have hcl : kxCl m g A B kt l cs q = k := (kxCl_eq_iff m g A B kt l cs q k).mpr
          (hq.trans (kxCls_get_kxCl m g A B kt l cs q1).symm)
        have hmk : Differential.SuperData.mK
            (fun q : Fin cs.length ↦ kxMNm Fc ks m g A B kt l cs q) (kxCl m g A B kt l cs) k q =
            kxMNm Fc ks m g A B kt l cs q := if_pos hcl
        rw [T.sem_kxLTB_pos m hTm g A B kt l cs q1 νs q hq, hmk,
          ← T.eval_prodLin_erase m hTm cs q, hq]
        push_cast
        ring
      · have hcl : ¬ kxCl m g A B kt l cs q = k := fun h ↦ hq
          (((kxCl_eq_iff m g A B kt l cs q k).mp h).trans (kxCls_get_kxCl m g A B kt l cs q1))
        have hmk : Differential.SuperData.mK
            (fun q : Fin cs.length ↦ kxMNm Fc ks m g A B kt l cs q) (kxCl m g A B kt l cs) k q =
            0 := if_neg hcl
        rw [T.sem_kxLTB_neg m hTm g A B kt l cs q1 νs q hq, hmk]
        simp
    rw [e]
    exact mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul (hβ q1).1)) hW
  have hnorel := S.hnorel_br_lin (K := AlgebraicClosure (T.F m)) (fun c ↦ deriv_algebraMap c)
    rfl gg hgS (fun q : Fin cs.length ↦ (T.MP m hTm).sem (kqC Fc ks m cs q)) _ hcinj
    (fun q ↦ ⟨(hβ q).1, (hβ q).2⟩) (fun q ↦ kxMNm Fc ks m g A B kt l cs q) (kxCl m g A B kt l cs)
    k a (fun q ↦ (T.MP m hTm).sem (νs.getD q (MO Fc ks m).zero))
    (by rw [hSp]; exact hcert) ha hWabs
  exact S.kxe_norel_br (K := (AlgebraicClosure (T.F m))) (T.val m g)′
    (T.keS_hx m hTr A hsq hdegA θ hθ 1 one_ne_zero (by omega) hk) (fun c ↦ deriv_algebraMap c)
    (T.kxS_good m MS.hyp hk) (T.keS_constC m)
    (fun q : Fin cs.length ↦ (T.MP m hTm).sem (kqC Fc ks m cs q)) _ hcinj hc0
    (fun q ↦ ⟨(hβ q).1, (hβ q).2⟩) (fun q ↦ kxMNm Fc ks m g A B kt l cs q) (kxCl m g A B kt l cs) _
    (Polynomial.C ((1 : T.F m) ^ (2 * l) / 1) * GPoly.toPoly (T.MP m hTm) B) l _ hb
    _ (fun q' ↦ X ^ kt * GPoly.toPoly (T.MP m hTm) (prodLinG Fc ks m (cs.eraseIdx q'))) hDR hRne
    hDoff hbP hres rfl hp0 k ⟨q1, rfl, hmq1⟩ hρ hnorel hbm sI c u hcd
    (fun i hi ↦ ⟨(hu i hi).1, T.keS_mem m hTr A hsq hdegA θ hθ 1 one_ne_zero _ (hu i hi).2⟩) v
    (T.keS_mem m hTr A hsq hdegA θ hθ 1 one_ne_zero _ hv) (by rw [hby]; exact heq)

open Classical in
/-- **Not elementary at a branch point, by the certificate of a combination of the poles**, when
the certificate holds in every realization of the tower. -/
theorem kx_not_elementary_pellBL (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m}
    (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = true)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (hok : kxOKq Fc ks m A B kt l cs = true)
    (hcst : kxConst Fc ks m g A B kt l cs = true) (hrep : kxRepOK Fc ks m g A B kt l cs = true)
    (gg : ℕ) (hgg : degG (MO Fc ks m) A ≤ 2 * gg + 1)
    (q1 : Fin cs.length) (hmq1 : kxMNm Fc ks m g A B kt l cs q1 ≠ 0)
    (νs : List (LC m))
    (HP : ∀ (E : Type u) [Field E] [Differential E] [CharZero E]
      (TE : MTower Fc ks (constants E) E) (_ : TE.n = m + 1) (hTm : TE.Tr m),
      (TE.MP m hTm).sem (kxLWB Fc ks m g A B kt l cs q1 νs) ≠ 0 ∧
      ∃ a : ℕ → TE.F m, PellManin.CertL (GPoly.toPoly (TE.MP m hTm) A) gg
        (List.ofFn fun q : Fin cs.length ↦ (TE.MP m hTm).sem (kqC Fc ks m cs q)) a ∧
        ∀ k < gg + cs.length, a k = ∑ q : Fin cs.length,
          (TE.MP m hTm).sem (νs.getD q (MO Fc ks m).zero) *
            (TE.MP m hTm).sem (kqC Fc ks m cs q) ^ k) :
    ¬ HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ) := by
  have hκs : ∀ κ' ∈ kxGens Fc ks m g A B kt l cs, κ' ≠ 0 :=
    (kxGens_spec (Fc := Fc) (ks := ks) m g A B kt l cs).2
  intro hf
  obtain ⟨E, _, _, _, TE, θE, rts, ι, sI, c, u, v, hTEn, hθE, hrl, hrts, hcd, hu, hv, heq⟩ :=
    T.kqm_lift m hn A θ hθ hgen _ hf _ hκs
  have MSE := TE.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTmE : TE.Tr m := MSE.hyp.tr.of_succ
  obtain ⟨hW, a, hcert, ha⟩ := HP E TE hTEn hTmE
  exact TE.kx_forward_pellBL hmon hdeg m hTEn hc hk A hsqc hdegpos ha0 B kt l cs hok hcst hrep
    gg hgg hTmE q1 hmq1 νs a hcert ha hW θE hθE sI c u hcd hu v hv heq rts hrl hrts

/-- **A passed `kxPellBLOK` proves non-elementarity.** -/
theorem kxPellBLOK_not_elementary (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m}
    (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (h : kxPellBLOK Fc ks m g A B kt l cs = true) :
    ¬ HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ) := by
  unfold kxPellBLOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, ha0⟩, hokx⟩, hcst⟩, hrep⟩, h⟩ := h
  split at h
  · cases h
  rename_i p hp
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
  obtain ⟨s, -, ⟨q1, -, hm1, hW⟩, hchk⟩ := h
  refine T.kx_not_elementary_pellBL hmon hdeg m hn hc hk A hsqc hdegpos ha0 θ hθ hgen B kt l cs
    hokx hcst hrep (degG (MO Fc ks m) A / 2) (by omega) q1 hm1 s.2 (fun E _ _ _ TE _ hTm ↦ ?_)
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rw [((TE.MP m hTm).isZero_iff _).mpr h0] at hW
    exact Bool.noConfusion hW
  · obtain ⟨a, hcert, ha⟩ := pellLChk_sound (TE.MP m hTm) A _ _ _ _ p.1 s.1 hchk
    rw [kxPellTsB, List.map_ofFn] at hcert
    refine ⟨a, hcert, fun k hk ↦ ?_⟩
    rw [ha k (by simpa [kxPellTsB] using hk), kxPellTsB, sem_sumZ_ofFn]

/-- **Every answer of `kxDecideBrDL` is correct.** -/
theorem kxDecideBrDL_correct (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m}
    (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime 2 (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (b : Bool)
    (hdec : kxDecideBrDL Fc ks m g A B kt l cs = some b) :
    HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ) ↔
      b = true := by
  unfold kxDecideBrDL at hdec
  split at hdec
  · rename_i b' hb'
    obtain rfl := Option.some.inj hdec
    exact T.kxDecideBrD_correct hmon hdeg m hn hc hk A hsqc hdegpos hcop θ hθ hgen B kt l cs b' hb'
  · split_ifs at hdec with hok
    cases hdec
    exact iff_of_false (T.kxPellBLOK_not_elementary hmon hdeg m hn hc hk A hsqc hdegpos θ hθ
      hgen B kt l cs hok) (by decide)

end MTower

end Curves.MT
