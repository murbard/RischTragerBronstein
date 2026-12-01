import RischTragerBronstein.Mixed.KXForwardPellD
import RischTragerBronstein.Mixed.PellDCheck
import RischTragerBronstein.Mixed.KXAllLevels

/-!
# The Manin certificate with `diff` steps as a decider (any odd degree, any number of poles)

`kxPellDOK`: the side conditions of `kx_not_elementary_pellD` as a Boolean — `kxOK`, `kxConst`,
`kxRepOK`, `√A(0) ∈ Fₘ` (`kxZ`), `deg A = 2g + 1`, and, for some pole `q₁` of non-zero
multiplicity, the certificate for the points above `0` and all the pole abscissae reading the
point above `c_{q₁}`, found by `pellDSearch` (a bounded search: it gives up when its codes grow
beyond a fixed size) and checked by `pellDChk`. No torsion oracle.
`kxPellDOK_not_elementary`: then the integral is not elementary.

`kxDecidePellD`: *not elementary* when `kxPellDOK` passes; `kxDecidePellD_correct`.
-/

open Polynomial Differential IntermediateField

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX PellManin

universe u

/-- The size of a rational number: the bits of its numerator and denominator. -/
def szQ (q : ℚ) : ℕ := q.num.natAbs.log2 + q.den.log2 + 1

/-- The size of a code of level `m` (untrusted; it only bounds the search `pellDSearch`). -/
def szLC : (m : ℕ) → LC m → ℕ
  | 0, p => ((p : GPoly (GFrac ℚ)).map fun c ↦ (c.1.map szQ).sum + (c.2.map szQ).sum).sum
  | m + 1, q =>
    ((q : GFrac (LC m)).1.map (szLC m)).sum + ((q : GFrac (LC m)).2.map (szLC m)).sum

section Check

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- The abscissae of the certificate: `0` and the poles. -/
def kxPellTs (m : ℕ) (cs : List (LC m)) : List (LC m) :=
  (MO Fc ks m).zero :: List.ofFn fun q : Fin cs.length ↦ kqC Fc ks m cs q

/-- The certificate reading the pole `q₁`, with its search, bounded (`pellDSearch`): at most 12
rounds, 40 weights, and codes of size at most 250 (`szLC`; the searches that succeed on the
examples stay below 200, and on a radicand such as `t⁵ − x t³ + (x − 1) t + x²` the codes of the
elimination grow without the bound). -/
def kxPellD1 (m : ℕ) (A : GPoly (LC m)) (cs : List (LC m)) (q1 : ℕ) : Bool :=
  match pellDSearch (MO Fc ks m) (normC Fc m) (szLC m) 250 A (degG (MO Fc ks m) A / 2)
      (kxPellTs Fc ks m cs) (kqC Fc ks m cs q1) 12 40 with
  | none => false
  | some p => pellDChk (MO Fc ks m) A (degG (MO Fc ks m) A / 2) (kxPellTs Fc ks m cs)
      (kqC Fc ks m cs q1) p.1 p.2

/-- **The conditions of the Manin certificate with `diff` steps**, with its search. -/
def kxPellDOK (m : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) : Bool :=
  kxOK Fc ks m A B kt l cs && kxConst Fc ks m g A B kt l cs &&
  kxRepOK Fc ks m g A B kt l cs && (kxZ Fc ks lv m A).isSome &&
  degG (MO Fc ks m) A == 2 * (degG (MO Fc ks m) A / 2) + 1 &&
  (List.finRange cs.length).any fun q1 ↦
    kxMNm Fc ks m g A B kt l cs q1 != 0 && kxPellD1 Fc ks m A cs q1

end Check

namespace MTower

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L)
variable [Fact (Irreducible (toPoly (fKc Fc)))]

/-- **A passed `kxPellDOK` proves non-elementarity.** -/
theorem kxPellDOK_not_elementary (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m}
    (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime 2 (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (h : kxPellDOK Fc ks lv m g A B kt l cs = true) :
    ¬ HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ) := by
  simp only [kxPellDOK, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨hokx, hcst⟩, hrep⟩, hz⟩, hgg⟩, q1, -, hm1, hpell⟩ := h
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hz
  unfold kxPellD1 at hpell
  split at hpell
  · cases hpell
  rename_i p hp
  refine T.kx_not_elementary_pellD hmon hdeg m hn hc hk A hsqc hdegpos hcop θ hθ hgen B kt l cs
    hokx hcst hrep z hz _ hgg q1 hm1 (fun E _ _ _ TE _ hTm ↦ ?_)
  have := pellDChk_sound (TE.MP m hTm) A _ _ _ p.1 p.2 hpell
  rw [kxPellTs, List.map_cons, List.map_ofFn, (TE.MP m hTm).sem_zero] at this
  exact this

end MTower

section Decide

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- **The Manin certificate with `diff` steps as a decider**: *not elementary* when `kxPellDOK`
passes, no answer otherwise. It does not depend on any bound: it is run once, after the
deciders with bounds. -/
def kxDecidePellD (m : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) :
    Option Bool :=
  if kxPellDOK Fc ks lv m g A B kt l cs then some false else none

end Decide

namespace MTower

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L)
variable [Fact (Irreducible (toPoly (fKc Fc)))]

/-- **Every answer of `kxDecidePellD` is correct.** -/
theorem kxDecidePellD_correct (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m}
    (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime 2 (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (b : Bool)
    (hdec : kxDecidePellD Fc ks lv m g A B kt l cs = some b) :
    HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ) ↔
      b = true := by
  unfold kxDecidePellD at hdec
  split_ifs at hdec with hok
  cases hdec
  exact iff_of_false (T.kxPellDOK_not_elementary hmon hdeg m hn hc hk A hsqc hdegpos hcop θ hθ
    hgen B kt l cs hok) (by decide)

end MTower

end Curves.MT
