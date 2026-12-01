import RischTragerBronstein.Mixed.KXForwardPellE
import RischTragerBronstein.Mixed.KXPellDDecide

/-!
# The Manin certificate with `diff` steps as a decider, radicand of any degree

`kxPellEOK`: the side conditions of `kx_not_elementary_pellE` as a Boolean — `kxOK`, `kxConst`,
`kxRepOK`, and, for some pole `q₁` of non-zero multiplicity, the certificate for the points
above `0` and all the pole abscissae reading the point above `c_{q₁}`, with `g = ⌊deg A / 2⌋`
(`kxPellD1`: found by `pellDFind`, checked by `pellDChk`). Compared with `kxPellDOK` there is no
condition on the parity of `deg A` and none on `√A(0)` (`kxZ`). No torsion oracle.
`kxPellEOK_not_elementary`: then the integral is not elementary.

For `deg A = 2g` (genus `g − 1`, two places at infinity or one that is not rational) the system
(L) has `deg S < g + r`, `deg Q ≤ g` (`pell_multi_gen`): the same shape as for `deg A = 2g + 1`,
so the checker `pellDChk`, its soundness `pellDChk_sound` and the search are those of the odd
case, unchanged.

`kxDecidePellE`: *not elementary* when a pole has a non-constant squared residue (`kxConst`
fails; `kx_forward_const_gen`, the branch of `kxDecide` for an odd degree), and when `kxPellEOK`
passes; `kxDecidePellE_correct`.
-/

open Polynomial Differential IntermediateField

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX PellManin

universe u

section Check

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)

/-- **The conditions of the Manin certificate with `diff` steps, any degree**, with its
search. -/
def kxPellEOK (m : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) : Bool :=
  kxOK Fc ks m A B kt l cs && kxConst Fc ks m g A B kt l cs &&
  kxRepOK Fc ks m g A B kt l cs &&
  (List.finRange cs.length).any fun q1 ↦
    kxMNm Fc ks m g A B kt l cs q1 != 0 && kxPellD1 Fc ks m A cs q1

/-- **The decider for a radicand of any degree below an exponential**: *not elementary* when
some pole has a residue whose square is not a constant (`kxConst` fails: `kx_forward_const_gen`),
and when the residues are constant and the Manin certificate `kxPellEOK` passes; no answer
otherwise. -/
def kxDecidePellE (m : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) :
    Option Bool :=
  if cs.length = 0 then none
  else if !kxOK Fc ks m A B kt l cs then none
  else if !kxConst Fc ks m g A B kt l cs then some false
  else if kxPellEOK Fc ks m g A B kt l cs then some false else none

end Check

namespace MTower

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L)
variable [Fact (Irreducible (toPoly (fKc Fc)))]

/-- **A passed `kxPellEOK` proves non-elementarity.** -/
theorem kxPellEOK_not_elementary (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m}
    (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (h : kxPellEOK Fc ks m g A B kt l cs = true) :
    ¬ HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ) := by
  simp only [kxPellEOK, Bool.and_eq_true, List.any_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨hokx, hcst⟩, hrep⟩, q1, -, hm1, hpell⟩ := h
  unfold kxPellD1 at hpell
  split at hpell
  · cases hpell
  rename_i p hp
  refine T.kx_not_elementary_pellE hmon hdeg m hn hc hk A hsqc hdegpos θ hθ hgen B kt l cs
    hokx hcst hrep (degG (MO Fc ks m) A / 2) (by omega) q1 hm1 (fun E _ _ _ TE _ hTm ↦ ?_)
  have := pellDChk_sound (TE.MP m hTm) A _ _ _ p.1 p.2 hpell
  rw [kxPellTs, List.map_cons, List.map_ofFn, (TE.MP m hTm).sem_zero] at this
  exact this

/-- **Every answer of `kxDecidePellE` is correct.** -/
theorem kxDecidePellE_correct (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m}
    (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (b : Bool)
    (hdec : kxDecidePellE Fc ks m g A B kt l cs = some b) :
    HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ) ↔
      b = true := by
  unfold kxDecidePellE at hdec
  by_cases hr0 : cs.length = 0
  · rw [if_pos hr0] at hdec; exact absurd hdec (by simp)
  rw [if_neg hr0] at hdec
  by_cases hok : kxOK Fc ks m A B kt l cs = true
  swap
  · rw [if_pos (by simpa using hok)] at hdec; exact absurd hdec (by simp)
  rw [if_neg (by simp [hok])] at hdec
  by_cases hcst : kxConst Fc ks m g A B kt l cs = true
  swap
  · rw [if_pos (by simpa using hcst)] at hdec
    obtain rfl := Option.some.inj hdec
    simp only [Bool.false_eq_true, iff_false]
    intro hf
    obtain ⟨E, _, _, _, TE, θE, -, ι, sI, c, u, v, hTEn, hθE, -, -, hcd, hu, hv, heq⟩ :=
      T.kq_lift m hn A θ hθ hgen _ hf 1 one_ne_zero
    exact hcst (TE.kx_forward_const_gen hmon hdeg m hTEn hc hk A hsqc hdegpos B kt l cs hok θE
      hθE sI c u hcd hu v hv heq)
  rw [if_neg (by simp [hcst])] at hdec
  split_ifs at hdec with hok2
  cases hdec
  exact iff_of_false (T.kxPellEOK_not_elementary hmon hdeg m hn hc hk A hsqc hdegpos θ hθ
    hgen B kt l cs hok2) (by decide)

end MTower

end Curves.MT
