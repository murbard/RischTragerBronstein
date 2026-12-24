import RischTragerBronstein.Mixed.FrontTotalCurve
import RischTragerBronstein.Mixed.MTFastW

/-!
# (a210) The integrator of a tower over a curve, without the base integral of zero

`elMW` (`Mixed/MTWit.lean`) ends, at the base of the tower, with the total decider of the curve
`decideTotal` on the remaining integrand, also when this integrand is `0` (an exponential over a
curve whose integral is `w·eᵃ` leaves nothing at the base): on a cubic this costs tens of seconds
(the splitting field of the branch points is built before the integrand is looked at).

* `elMWz` — the recursion of `elMW` (`stepMW`, `elMW_succ`: `Mixed/MTFastW.lean`) with the base
  replaced by `some (some q)` when the codes of `q` handed to `decideTotal` are those of the
  zero code (`baseZ`).
* **`elMWz_elMW`**: an answer of `elMWz` at the bound `N` is the answer of `elMW` at the bound
  `max N N₀`, `N₀` a bound at which `decideTotal` answers `true` on the zero code;
  **`decideTotal_zero`**: such a bound exists over a curve with a base (`HasBase`).
* `frontIntegrateZ` (`frontIntegrate` with `elMWz`), **`frontIntegrateZ_eq`**: an answer of
  `frontIntegrateZ` is an answer of `frontIntegrate` at some bound; hence
  **`frontIntegrateZ_valid`** (the witness is valid in every realization) and
  **`frontIntegrateZ_none`** (not elementary in every realization).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m)

/-- The codes of a base integrand handed to `decideTotal`. -/
def zArgs (q : LC 0) : BPoly ℚ × CPoly ℚ :=
  ((codeW (cvNorm Fc q)).map trim, codeQ (cvNorm Fc q))

/-- Has the base integrand the codes of the zero code? -/
def baseZ (q : LC 0) : Bool := decide (zArgs Fc q = zArgs Fc (MO Fc ks 0).zero)

/-- **`elMW` without the base integral of zero.** -/
def elMWz : (m : ℕ) → LC m → ℕ → Option (Option (ADW m))
  | 0, q, N => if baseZ Fc ks q then some (some (q : ADW 0)) else elMW Fc ks lv 0 q N
  | m + 1, q, N =>
    match stepMW Fc ks lv m q with
    | .inl r => r
    | .inr (c, lw) => (elMWz m c N).map fun o ↦ o.map fun w0 ↦ (lw, w0)

/-- `elMW` at the base keeps its answers at larger bounds. -/
lemma elMW_zero_mono (q : LC 0) {N N' : ℕ} (hN : N ≤ N') (r : Option (ADW 0))
    (h : elMW Fc ks lv 0 q N = some r) : elMW Fc ks lv 0 q N' = some r := by
  simp only [elMW] at h ⊢
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [decideTotal_mono hb hN]
  rfl

/-- **An answer of `elMWz` at the bound `N` is the answer of `elMW` at the bound `max N N₀`**,
`N₀` a bound at which `decideTotal` answers `true` on the zero code. -/
theorem elMWz_elMW (N0 : ℕ)
    (h0 : decideTotal Fc (zArgs Fc (MO Fc ks 0).zero).1 (zArgs Fc (MO Fc ks 0).zero).2 N0 =
      some true) :
    ∀ (m : ℕ) (q : LC m) (N : ℕ) (r : Option (ADW m)), elMWz Fc ks lv m q N = some r →
      elMW Fc ks lv m q (max N N0) = some r
  | 0, q, N, r, h => by
    simp only [elMWz] at h
    split_ifs at h with hz
    · obtain rfl := Option.some.inj h
      have hq : zArgs Fc q = zArgs Fc (MO Fc ks 0).zero := of_decide_eq_true hz
      have h1 : decideTotal Fc ((codeW (cvNorm Fc q)).map trim) (codeQ (cvNorm Fc q))
          (max N N0) = some true := by
        have := decideTotal_mono h0 (le_max_right N N0)
        rw [← hq] at this
        exact this
      simp only [elMW, h1]
      rfl
    · exact elMW_zero_mono Fc ks lv q (le_max_left N N0) r h
  | m + 1, q, N, r, h => by
    simp only [elMWz] at h
    rw [elMW_succ]
    rcases hs : stepMW Fc ks lv m q with r0 | ⟨c, lw⟩
    · rw [hs] at h
      exact h
    · rw [hs] at h
      dsimp only at h ⊢
      obtain ⟨r1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [elMWz_elMW N0 h0 m c N r1 h1]
      rfl

/-- **`decideTotal` answers `true` on the zero code**, at some bound, over a curve with a base. -/
theorem decideTotal_zero (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (hb : HasBase Fc) :
    ∃ N0, decideTotal Fc (zArgs Fc (MO Fc ks 0).zero).1 (zArgs Fc (MO Fc ks 0).zero).2 N0 =
      some true := by
  obtain ⟨Cc, L, _, _, _, _, _, _, _, _, T, hn, hgen⟩ := hb ks
  have hc : certC Fc ks (fun m ↦ (MO Fc ks m).zero) 0 = true := by simp [certC]
  obtain ⟨N₀, hN⟩ := elM_decides_any (lv := fun m ↦ (MO Fc ks m).zero) hmon hdeg hsh T 0 hn hc
    (fun z ↦ hn ▸ hgen z) (MO Fc ks 0).zero
  obtain ⟨b, hb', hiff, -⟩ := hN N₀ le_rfl
  have htr : T.Tr 0 := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
  have hz : T.ev 0 (MO Fc ks 0).zero = 0 := by
    rw [← T.sem_MP 0 htr, CField.sem_zero]; rfl
  have hbt : b = true := hiff.mp (by
    rw [hz]; simpa using hasElementaryIntegral_of_deriv (0 : L))
  subst hbt
  refine ⟨N₀, ?_⟩
  simp only [elM] at hb'
  exact hb'

namespace Front

open Curves Curves.LT Curves.MT CPoly Sup EE

/-- **The front end with the antiderivative, without the base integral of zero.** -/
def frontIntegrateZ (e : EE) (N : ℕ) : Option (Option (ADW e.nodesOf.length)) :=
  if curveShape Fc && certC Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length then
    (comp Fc e.nodesOf (ksOf Fc e) e.nodesOf.length e).bind fun q ↦
      elMWz Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length q N
  else none

/-- **An answer of `frontIntegrateZ` is an answer of `frontIntegrate`**, at some bound. -/
theorem frontIntegrateZ_eq (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hb : HasBase Fc) (e : EE) (N : ℕ) (r : Option (ADW e.nodesOf.length))
    (h : frontIntegrateZ Fc e N = some r) : ∃ N', frontIntegrate Fc e N' = some r := by
  unfold frontIntegrateZ at h
  split_ifs at h with hcs
  obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.mp h
  have hsh : curveShape Fc = true := (Bool.and_eq_true_iff.mp hcs).1
  obtain ⟨N0, h0⟩ := decideTotal_zero Fc (ksOf Fc e) hmon hdeg hsh hb
  refine ⟨max N N0, ?_⟩
  unfold frontIntegrate
  rw [if_pos hcs, hq]
  exact elMWz_elMW Fc (ksOf Fc e) (lvOf Fc e) N0 h0 _ q N r hr

universe u

variable {Fc}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **`some (some w)`: `w` is a valid antiderivative witness**, in every realization of the tower
of `e` generating its field. -/
theorem frontIntegrateZ_valid (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hb : HasBase Fc) (e : EE) (N : ℕ) (w : ADW e.nodesOf.length)
    (h : frontIntegrateZ Fc e N = some (some w))
    (T : MTower Fc (ksOf Fc e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    ∃ q, T.ev e.nodesOf.length q = evE Fc T e.nodesOf e ∧ T.ValidW e.nodesOf.length q w := by
  obtain ⟨N', hN'⟩ := frontIntegrateZ_eq Fc hmon hdeg hb e N _ h
  exact frontIntegrate_valid Fc hmon hdeg e N' w hN' T hn hgen

/-- **`some (some w)` means elementary**, in every realization. -/
theorem frontIntegrateZ_elementary (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (hb : HasBase Fc) (e : EE) (N : ℕ)
    (w : ADW e.nodesOf.length) (h : frontIntegrateZ Fc e N = some (some w))
    (T : MTower Fc (ksOf Fc e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    HasElementaryIntegral (evE Fc T e.nodesOf e) := by
  obtain ⟨N', hN'⟩ := frontIntegrateZ_eq Fc hmon hdeg hb e N _ h
  have hd : frontDecide Fc e N' = some true := by
    rw [← frontIntegrate_isSome, hN']; rfl
  exact (front_sound Fc hmon hdeg e _ true hd T hn hgen).mpr rfl

/-- **`some none` means not elementary**, in every realization. -/
theorem frontIntegrateZ_none (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hb : HasBase Fc) (e : EE) (N : ℕ) (h : frontIntegrateZ Fc e N = some none)
    (T : MTower Fc (ksOf Fc e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    ¬HasElementaryIntegral (evE Fc T e.nodesOf e) := by
  obtain ⟨N', hN'⟩ := frontIntegrateZ_eq Fc hmon hdeg hb e N _ h
  have hd : frontDecide Fc e N' = some false := by
    rw [← frontIntegrate_isSome, hN']; rfl
  intro hE
  have := (front_sound Fc hmon hdeg e _ false hd T hn hgen).mp hE
  cases this

end Front

end Curves.MT
