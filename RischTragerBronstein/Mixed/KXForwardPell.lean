import RischTragerBronstein.Mixed.KXNotElemMW
import RischTragerBronstein.Mixed.PellAdapter

/-!
# The Mordell–Weil exception of `kxDecide` by the algebraic Manin certificate (any odd degree)

`kx_forward_pell`: when `√A(0) ∈ Fₘ` (`kxZ`), with one pole and a certificate `PellManin.Cert`
for `A` at its abscissa, there is no Liouville form: the set-up of `kx_forward_mw` for `√A(0)`,
then `kxe_norel` with the hypothesis `hnorel_pell`. No condition on `deg A` beyond odd, and no
torsion oracle (the certificate also excludes the torsion of the class).

`kx_not_elementary_pell`: the same at the decider's level, the certificate holding in every
realization of the tower (as produced by a check on codes).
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

set_option maxHeartbeats 2000000 in
open Classical in
/-- **Forward, by the algebraic Manin certificate**: no Liouville form when `√A(0) ∈ Fₘ`, for
one pole. -/
theorem kx_forward_pell (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime 2 (degG (MO Fc ks m) A))
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (hok : kxOK Fc ks m A B kt l cs = true)
    (hcst : kxConst Fc ks m g A B kt l cs = true) (hrep : kxRepOK Fc ks m g A B kt l cs = true)
    (z : LC m) (s : L) (hz : kxZ Fc ks lv m A = some z) (hs2 : s ^ 2 = (kxKap Fc ks m A z : L))
    (hs' : s′ = 0)
    (hlen : cs.length = 1) (gg : ℕ) (hgg : degG (MO Fc ks m) A = 2 * gg + 1) (hTm : T.Tr m)
    (hcert : ∀ q : Fin cs.length, PellManin.Cert (GPoly.toPoly (T.MP m hTm) A) gg
      ((T.MP m hTm).sem (kqC Fc ks m cs q)))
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
  have hcopA : Nat.Coprime 2 (GPoly.toPoly (T.MP m hTm) A).natDegree := by rw [hdeg1]; exact hcop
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
  have hcopS := T.keS_cop m hTr A hsq hdegA θ hθ 1 one_ne_zero hcopA
  obtain ⟨hβ, hres, hρ⟩ := T.kxm_abs m MS.hyp hk A B kt l cs hok hcst hrep rtsF hrlF hrsF
  set k : Fin (kxCls Fc ks m g A B kt l cs).length := kxCl m g A B kt l cs ⟨0, by omega⟩ with hkdef
  obtain ⟨q0, hq0, hq0T⟩ := kxCls_mem_rep (Fc := Fc) (ks := ks) m g A B kt l cs _ (List.getElem_mem _)
  have hk0 : ∃ q, kxCl m g A B kt l cs q = k ∧ kxMNm Fc ks m g A B kt l cs q ≠ 0 := by
    refine ⟨⟨q0, hq0⟩, (kxCl_eq_iff m g A B kt l cs _ k).mpr hq0T, fun h0 ↦ ?_⟩
    obtain ⟨-, hκ, hc0'⟩ := kxRep_spec (Fc := Fc) (ks := ks) m g A B kt l cs hrep q0 hq0
    have hm := kxMNm_eq (Fc := Fc) (ks := ks) m g A B kt l cs q0 hq0 hc0'
    rw [h0, Nat.cast_zero, eq_comm, mul_eq_zero] at hm
    rcases hm with h | h
    · exact (kxDenM_pos (Fc := Fc) (ks := ks) m g A B kt l cs).ne' (by exact_mod_cast h)
    · rw [h] at hκ; simp at hκ
      exact T.kxK_ne m MS.hyp hk A B kt l cs hok hcst q0 hq0 hκ
  have hp0v : (S.p.map (algebraMap (T.F m) (AlgebraicClosure (T.F m)))).eval 0 =
      algebraMap (T.F m) _ ((T.MP m hTm).sem (A.getD 0 (MO Fc ks m).zero)) := by
    rw [eval_map, ← map_zero (algebraMap (T.F m) (AlgebraicClosure (T.F m))), eval₂_at_apply]
    congr 1
    change (Polynomial.C ((1 : T.F m) ^ 2) * _).eval 0 = _
    rw [eval_mul, eval_C, one_pow, one_mul, T.toPoly_eval_zero m hTm]
  have hc0K : ∀ q : Fin cs.length, (T.MP m hTm).sem (kqC Fc ks m cs q) ≠ 0 := hc0
  have ha0v : (T.MP m hTm).sem (A.getD 0 (MO Fc ks m).zero) ≠ 0 := hok0.1
  -- `b₀ = √A(0)` in `Fₘ`
  obtain ⟨b₀, μ₀, hb₀, hb₀2, -⟩ :=
    T.kx_zero_twist hmon hdeg m hn hc hTr A hsq hdegA hcopA (by
      cases h : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero)
      · rfl
      · exact absurd (((T.MP m hTm).isZero_iff _).mp h) ha0v) z hz θ hθ s hs2 hs'
  set β₀ : (AlgebraicClosure (T.F m)) := algebraMap (T.F m) (AlgebraicClosure (T.F m)) b₀
  have hβ0 : β₀ ≠ 0 := (map_ne_zero_iff _ (algebraMap (T.F m) _).injective).mpr hb₀
  have hv0 : β₀ ^ S.n = (S.p.map (algebraMap (T.F m) (AlgebraicClosure (T.F m)))).eval 0 := by
    rw [hp0v]; show β₀ ^ 2 = _; rw [← map_pow, hb₀2]
  -- the certificate
  have hSp : S.p = GPoly.toPoly (T.MP m hTm) A := by
    show Polynomial.C ((1 : T.F m) ^ 2) * GPoly.toPoly (T.MP m hTm) A = _
    rw [one_pow, map_one, one_mul]
  have hgS : S.p.natDegree = 2 * gg + 1 := by rw [hSp, hdeg1, hgg]
  have hsub : ∀ q : Fin cs.length, q = ⟨0, by omega⟩ := fun q ↦ Fin.ext (by
    have := q.2
    show (q : ℕ) = 0
    omega)
  obtain ⟨q1, hq1, hmq1⟩ := hk0
  rw [hsub q1] at hq1 hmq1
  have hnorel := S.hnorel_pell (K := AlgebraicClosure (T.F m)) (fun c ↦ deriv_algebraMap c) rfl gg
    hgS hcopS (fun q : Fin cs.length ↦ (T.MP m hTm).sem (kqC Fc ks m cs q)) _ hc0K
    (fun q ↦ ⟨(hβ q).1, (hβ q).2⟩) (fun q ↦ kxMNm Fc ks m g A B kt l cs q) (kxCl m g A B kt l cs)
    β₀ hβ0 hv0 k ⟨0, by omega⟩ hq1 hmq1 (fun q _ ↦ hsub q) (by rw [hSp]; exact hcert _)
  exact S.kxe_norel (K := (AlgebraicClosure (T.F m))) (T.val m g)′
    (T.keS_hx m hTr A hsq hdegA θ hθ 1 one_ne_zero (by omega) hk) (fun c ↦ deriv_algebraMap c)
    (T.kxS_good m MS.hyp hk) (T.keS_constC m)
    (fun q : Fin cs.length ↦ (T.MP m hTm).sem (kqC Fc ks m cs q)) _ hcinj hc0K
    (fun q ↦ ⟨(hβ q).1, (hβ q).2⟩) (fun q ↦ kxMNm Fc ks m g A B kt l cs q) (kxCl m g A B kt l cs) _
    (Polynomial.C ((1 : T.F m) ^ (2 * l) / 1) * GPoly.toPoly (T.MP m hTm) B) l _ hb
    _ (fun q' ↦ X ^ kt * GPoly.toPoly (T.MP m hTm) (prodLinG Fc ks m (cs.eraseIdx q'))) hDR hRne
    hDoff hbP hres rfl β₀ hβ0 hv0 k ⟨_, hq1, hmq1⟩ hρ hnorel hbm sI c u hcd
    (fun i hi ↦ ⟨(hu i hi).1, T.keS_mem m hTr A hsq hdegA θ hθ 1 one_ne_zero _ (hu i hi).2⟩) v
    (T.keS_mem m hTr A hsq hdegA θ hθ 1 one_ne_zero _ hv) (by rw [hby]; exact heq)

open Classical in
/-- **Not elementary, by the algebraic Manin certificate**, when the certificate holds in every
realization of the tower (`√A(0) ∈ Fₘ`, one pole). -/
theorem kx_not_elementary_pell (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime 2 (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (hok : kxOK Fc ks m A B kt l cs = true)
    (hcst : kxConst Fc ks m g A B kt l cs = true) (hrep : kxRepOK Fc ks m g A B kt l cs = true)
    (z : LC m) (hz : kxZ Fc ks lv m A = some z)
    (hlen : cs.length = 1) (gg : ℕ) (hgg : degG (MO Fc ks m) A = 2 * gg + 1)
    (HP : ∀ (E : Type u) [Field E] [Differential E] [CharZero E]
      (TE : MTower Fc ks (constants E) E) (_ : TE.n = m + 1) (hTm : TE.Tr m)
      (q : Fin cs.length), PellManin.Cert (GPoly.toPoly (TE.MP m hTm) A) gg
        ((TE.MP m hTm).sem (kqC Fc ks m cs q))) :
    ¬ HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ) := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hok0 := T.kxOK_spec m hTm A B kt l cs hok
  have ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false := by
    cases h : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero)
    · rfl
    · exact absurd (((T.MP m hTm).isZero_iff _).mp h) hok0.1
  obtain ⟨q0, hq0⟩ := kxZ_some hz
  obtain ⟨hz0, -, hκ0⟩ := T.ke_z_facts hmon hdeg m hn hc A ha0 q0 z hq0
  have hg0 := (kxGens_spec (Fc := Fc) (ks := ks) m g A B kt l cs).2
  have hκs : ∀ κ' ∈ kxKap Fc ks m A z :: kxGens Fc ks m g A B kt l cs, κ' ≠ 0 := fun κ' h ↦ by
    rcases List.mem_cons.mp h with rfl | h
    · exact hκ0
    · exact hg0 κ' h
  intro hf
  obtain ⟨E, _, _, _, TE, θE, rts0, ι, sI, c, u, v, hTEn, hθE, hrl0, hrts0, hcd, hu, hv, heq⟩ :=
    T.kqm_lift m hn A θ hθ hgen _ hf _ hκs
  obtain ⟨s, rts, hs2, hs', hrl, hrts⟩ := roots_cons _ _ rts0 hrl0 hrts0
  have MSE := TE.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTmE : TE.Tr m := MSE.hyp.tr.of_succ
  exact TE.kx_forward_pell hmon hdeg m hTEn hc hk A hsqc hdegpos hcop B kt l cs hok hcst hrep z s hz hs2 hs' hlen gg hgg hTmE (HP E TE hTEn hTmE) θE hθE sI c u hcd hu v
    hv heq rts hrl hrts

end MTower

end Curves.MT
