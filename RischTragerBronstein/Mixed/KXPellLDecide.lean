import RischTragerBronstein.Mixed.KXForwardPellL
import RischTragerBronstein.Mixed.KXPellEDecide

/-!
# The Manin certificate for a combination of poles as a decider

`kxPellLOK`: the side conditions of `kx_not_elementary_pellL` as a Boolean — at least two poles,
`kxOK`, `kxConst`, `kxRepOK`, and a pair `(mu, ν)` proposed by `pellLFind` such that, for some
pole `q₁` of non-zero multiplicity, the weighted sum `kxLW q₁ ν` is not zero and `pellLChk`
accepts the certificate of the row `∑_q ν_q (1, c_q, c_q², …)` for the points above `0` and all
the poles, with `g = ⌊deg A / 2⌋`. No condition on the parity of `deg A`, none on `√A(0)`, no
torsion oracle. `kxPellLOK_not_elementary`: then the integral is not elementary.

`pellLFind` (untrusted): over `ℚ(x)` (level `0`, codes without the generator of the curve) the
search `pellLSearchC` in the fast arithmetic of `PellFast.lean`; otherwise the same search on
the codes of the level, within a bound on their size, at a level above `0` with the steps
scaled by `sclLC` (a failed search with two poles over `ℚ(x, log x)`: 6.5 s, from 12 s).

`kxDecidePellL`: *not elementary* when `kxPellLOK` passes; `kxDecidePellL_correct`. With one
pole the certificate is that of `kxPellEOK` (a multiple of `(1, c, c², …)`), hence the gate.
-/

open Polynomial Differential IntermediateField

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX PellManin

universe u

section Check

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)

/-- **The scaling of a vector of codes of level `m + 1`** (untrusted): `lcm` of the denominators
over the `gcd` of the numerators, as polynomials in the generator of the level over the field of
level `m` (`Fast.sclFR` over `ℚ(x)`), so that the scaled vector has polynomial entries without
a common factor in the generator. -/
def sclLC (m : ℕ) (v : List (LC (m + 1))) : LC (m + 1) :=
  let cs := v.map fun q ↦ RFC.canon (K := KF Fc m) (trC Fc (m + 1) q)
  let L : CPoly (KF Fc m) := cs.foldl (fun L c ↦
    let g := CPoly.trim (CPoly.egcd L c.2).1
    if CPoly.isZero g then L else (CPoly.divMod (CPoly.mul L c.2) g).1) [1]
  let G : CPoly (KF Fc m) := cs.foldl (fun G c ↦
    if CPoly.isZero (CPoly.trim c.1) then G else if CPoly.isZero G then c.1
    else CPoly.trim (CPoly.egcd G c.1).1) []
  if CPoly.isZero G then (MO Fc ks (m + 1)).one else unTr Fc (m + 1) (RFC.mk L G)

/-- **The search for the certificates of combinations** (untrusted; `pellLChk` checks its
results): the steps and the pairs `(mu, ν)`. Over `ℚ(x)` in the fast arithmetic; at a higher
level the same search on the codes, every step scaled to polynomial entries in the generator
of the level (`sclLC`), every code of size at most 150 (`szLC`); with the generator of the
curve in a code at level `0`, without scaling. -/
def pellLFind : (m : ℕ) → GPoly (LC m) → ℕ → List (LC m) → List (LC m) →
    Option (List (StepD (LC m)) × List (List (LC m) × List (LC m)))
  | 0, A, g, ts, cs =>
    match A.mapM (toFR Fc), ts.mapM (toFR Fc), cs.mapM (toFR Fc) with
    | some AF, some tsF, some csF =>
      (pellLSearchC Fast.ops id Fast.szFR 100000 Fast.sclFR AF g tsF csF).map fun p ↦
        (p.1.map fun s ↦ (s.1.map ofFR, s.2.1.map ofFR, s.2.2.map ofFR),
          p.2.map fun s ↦ (s.1.map ofFR, s.2.map ofFR))
    | _, _, _ =>
      pellLSearchC (MO Fc ks 0) (normC Fc 0) (szLC 0) 150 (fun _ ↦ (MO Fc ks 0).one) A g ts cs
  | m + 1, A, g, ts, cs =>
    pellLSearchC (MO Fc ks (m + 1)) (normC Fc (m + 1)) (szLC (m + 1)) 150
      (sclLC Fc ks m) A g ts cs

/-- The abscissae of the poles. -/
def kxPellCs (m : ℕ) (cs : List (LC m)) : List (LC m) :=
  List.ofFn fun q : Fin cs.length ↦ kqC Fc ks m cs q

/-- **The conditions of the Manin certificate for a combination of the poles**, with its
search. -/
def kxPellLOK (m : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) : Bool :=
  decide (2 ≤ cs.length) && kxOK Fc ks m A B kt l cs && kxConst Fc ks m g A B kt l cs &&
  kxRepOK Fc ks m g A B kt l cs &&
  match pellLFind Fc ks m A (degG (MO Fc ks m) A / 2) (kxPellTs Fc ks m cs)
      (kxPellCs Fc ks m cs) with
  | none => false
  | some p => p.2.any fun s ↦
      ((List.finRange cs.length).any fun q1 ↦
        kxMNm Fc ks m g A B kt l cs q1 != 0 &&
          !(MO Fc ks m).isZero (kxLW Fc ks m g A B kt l cs q1 s.2)) &&
      pellLChk (MO Fc ks m) A (degG (MO Fc ks m) A / 2) (kxPellTs Fc ks m cs)
        (kxPellCs Fc ks m cs) s.2 p.1 s.1

/-- **The decider**: *not elementary* when `kxPellLOK` passes; no answer otherwise. -/
def kxDecidePellL (m : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) :
    Option Bool :=
  if kxPellLOK Fc ks m g A B kt l cs then some false else none

end Check

namespace MTower

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L)
variable [Fact (Irreducible (toPoly (fKc Fc)))]

/-- **A passed `kxPellLOK` proves non-elementarity.** -/
theorem kxPellLOK_not_elementary (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m}
    (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (h : kxPellLOK Fc ks m g A B kt l cs = true) :
    ¬ HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ) := by
  unfold kxPellLOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, hokx⟩, hcst⟩, hrep⟩, h⟩ := h
  split at h
  · cases h
  rename_i p hp
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
  obtain ⟨s, -, ⟨q1, -, hm1, hW⟩, hchk⟩ := h
  refine T.kx_not_elementary_pellL hmon hdeg m hn hc hk A hsqc hdegpos θ hθ hgen B kt l cs
    hokx hcst hrep (degG (MO Fc ks m) A / 2) (by omega) q1 hm1 s.2 (fun E _ _ _ TE _ hTm ↦ ?_)
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rw [((TE.MP m hTm).isZero_iff _).mpr h0] at hW
    exact Bool.noConfusion hW
  · obtain ⟨a, hcert, ha⟩ := pellLChk_sound (TE.MP m hTm) A _ _ _ _ p.1 s.1 hchk
    rw [kxPellTs, List.map_cons, List.map_ofFn, (TE.MP m hTm).sem_zero] at hcert
    refine ⟨a, hcert, fun k hk ↦ ?_⟩
    rw [ha k (by simpa [kxPellTs] using hk), kxPellCs, sem_sumZ_ofFn]

/-- **Every answer of `kxDecidePellL` is correct**, for a radicand of any degree. -/
theorem kxDecidePellL_correct (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m}
    (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (b : Bool)
    (hdec : kxDecidePellL Fc ks m g A B kt l cs = some b) :
    HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ) ↔
      b = true := by
  unfold kxDecidePellL at hdec
  split_ifs at hdec with hok
  cases hdec
  exact iff_of_false (T.kxPellLOK_not_elementary hmon hdeg m hn hc hk A hsqc hdegpos θ hθ
    hgen B kt l cs hok) (by decide)

end MTower

end Curves.MT
