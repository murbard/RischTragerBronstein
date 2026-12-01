import RischTragerBronstein.Mixed.KXForwardPell
import RischTragerBronstein.Mixed.PellCheck
import RischTragerBronstein.Mixed.KXAllLevels

/-!
# `kxDecideNC` with the algebraic Manin certificate (any odd degree, one pole)

`kxPellOK`: the side conditions of `kx_not_elementary_pell` as a Boolean — one pole, `kxOK`,
`kxConst`, `kxRepOK`, `√A(0) ∈ Fₘ` (`kxZ`), `deg A = 2g + 1`, and the certificate found by
`pellSearch` and checked by `pellChk`. No torsion oracle, no bounds.
`kxPellOK_not_elementary`: then the integral is not elementary.

`kxDecidePell`: `kxDecideNC`, and `kxPellOK` when it does not answer; `kxDecidePell_correct`.
-/

open Polynomial Differential IntermediateField

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX PellManin

universe u

section Check

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- **The conditions of the algebraic Manin certificate**, with its search. -/
def kxPellOK (m : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) : Bool :=
  cs.length == 1 && kxOK Fc ks m A B kt l cs && kxConst Fc ks m g A B kt l cs &&
  kxRepOK Fc ks m g A B kt l cs && (kxZ Fc ks lv m A).isSome &&
  degG (MO Fc ks m) A == 2 * (degG (MO Fc ks m) A / 2) + 1 &&
  (match pellSearch (MO Fc ks m) (normC Fc m) A (degG (MO Fc ks m) A / 2) (kqC Fc ks m cs 0) with
    | none => false
    | some p => pellChk (MO Fc ks m) A (degG (MO Fc ks m) A / 2) (kqC Fc ks m cs 0) p.1 p.2)

end Check

namespace MTower

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L)
variable [Fact (Irreducible (toPoly (fKc Fc)))]

/-- **A passed `kxPellOK` proves non-elementarity.** -/
theorem kxPellOK_not_elementary (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m}
    (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime 2 (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (h : kxPellOK Fc ks lv m g A B kt l cs = true) :
    ¬ HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ) := by
  simp only [kxPellOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hlen, hokx⟩, hcst⟩, hrep⟩, hz⟩, hgg⟩, hpell⟩ := h
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hz
  split at hpell
  · cases hpell
  rename_i p hp
  exact T.kx_not_elementary_pell hmon hdeg m hn hc hk A hsqc hdegpos hcop θ hθ hgen B kt l cs hokx
    hcst hrep z hz hlen _ hgg
    (fun E _ _ _ TE _ hTm q ↦ by
      have hq : (q : ℕ) = 0 := by
        have := q.2
        omega
      rw [hq]
      exact pellChk_sound (TE.MP m hTm) A _ _ p.1 p.2 hpell)

end MTower

variable (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc [c0, [1]])))]
  (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m)

/-- **`kxDecideNC`, then the algebraic Manin certificate.** -/
def kxDecidePell (m : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (nmax kmax : ℕ) : Option Bool :=
  match kxDecideNC c0 ks lv m g A B kt l cs ps bound rs nmax kmax with
  | some b => some b
  | none =>
    if kxPellOK [c0, [1]] ks lv m g A B kt l cs then some false else none

namespace MTower

variable {ks lv}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
  (T : MTower [c0, [1]] ks Cc L)

/-- **Every answer of `kxDecidePell` is correct.** -/
theorem kxDecidePell_correct (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC [c0, [1]] ks lv (m + 1) = true)
    {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO [c0, [1]] ks m) A = true)
    (hdegpos : 0 < degG (MO [c0, [1]] ks m) A)
    (hcop : Nat.Coprime 2 (degG (MO [c0, [1]] ks m) A))
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (ps : List ℕ) (bound : ℕ)
    (rs : ℕ → ℕ) (nmax kmax : ℕ) (b : Bool)
    (hdec : kxDecidePell c0 ks lv m g A B kt l cs ps bound rs nmax kmax = some b) :
    HasElementaryIntegral (T.ev (m + 1)
      ((B, kxDen [c0, [1]] ks m A kt l cs) : LC (m + 1)) * θ) ↔ b = true := by
  unfold kxDecidePell at hdec
  cases hkx : kxDecideNC c0 ks lv m g A B kt l cs ps bound rs nmax kmax with
  | some b' =>
    rw [hkx] at hdec
    cases hdec
    exact T.kxDecideNC_correct c0 hmon hdeg m hn hc hk A hsqc hdegpos hcop θ hθ hgen B kt l cs ps
      bound rs nmax kmax _ hkx
  | none =>
    rw [hkx] at hdec
    simp only at hdec
    split_ifs at hdec with hok
    cases hdec
    exact iff_of_false (T.kxPellOK_not_elementary hmon hdeg m hn hc hk A hsqc hdegpos hcop θ hθ
      hgen B kt l cs hok) (by decide)

end MTower

end Curves.MT
