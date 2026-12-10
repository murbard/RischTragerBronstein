import RischTragerBronstein.Mixed.MTFastW
import RischTragerBronstein.Mixed.MTRedFast

/-!
# The fast path over the line, with every level's integrand reduced

`elMWFR` is `elMWF` with the integrand of every level `m + 1` replaced by its checked fast
reduction `redFast` (`ev_redFast`: same value) before the level's step `stepMW`. The codes that
`comp` and the steps produce are unreduced nested fractions; Hermite reduction and the Risch
differential equations on them let the coefficients explode (a123).

The answers are those of `elM` / `elMW` on codes of the same value, level by level:

* `elMWFR_elM`: an answer of `elMWFR` is the answer of `elM` (at some bound) on the same code —
  the reduction changes the code, not the value, and the answer of `elM` depends only on the
  value (`elM_sound` on the sub-tower of each height);
* `elMWFR_valid`: every returned antiderivative is valid (`LevelOK` depends on the integrand only
  through its value; `stepMW_levelOK`);
* `elMWFR_none`, `elMWFR_elementary`; `elMWFR_isSome_line`: on a line it always answers.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m)

/-- **`elMWF` with the integrand of each level reduced** (`redFast`). -/
def elMWFR : (m : ℕ) → LC m → ℕ → Option (Option (ADW m))
  | 0, q, N => elMWF Fc ks lv 0 q N
  | m + 1, q, N =>
    match stepMW Fc ks lv m (redFast Fc ks m q) with
    | .inl r => r
    | .inr (c, lw) => (elMWFR m c N).map fun o ↦ o.map fun w0 ↦ ((lw, w0) : LevelW m × ADW m)

variable {Fc ks lv}

/-- A step of `elMWF` that answers at once answers (`some`). -/
lemma stepMW_inl_isSome (m : ℕ) (q : LC (m + 1)) (r : Option (Option (ADW (m + 1))))
    (h : stepMW Fc ks lv m q = .inl r) : r.isSome = true := by
  unfold stepMW at h
  dsimp only at h
  split_ifs at h
  · cases h; rfl
  · split at h
    · split_ifs at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · cases h
    · split_ifs at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · cases h

/-- **On a line `elMWFR` always answers** (at every bound). -/
lemma elMWFR_isSome_line (hl : isLine Fc = true) :
    ∀ (m : ℕ) (q : LC m) (N : ℕ), (elMWFR Fc ks lv m q N).isSome = true := by
  intro m
  induction m with
  | zero =>
    intro q N
    rw [elMWFR]
    unfold elMWF
    simp only [hl, ↓reduceIte, Option.isSome_some]
  | succ m ih =>
    intro q N
    rw [elMWFR]
    rcases hs : stepMW Fc ks lv m (redFast Fc ks m q) with r0 | ⟨c, lw⟩
    · exact stepMW_inl_isSome m _ r0 hs
    · dsimp only
      rw [Option.isSome_map]
      exact ih c N

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- `LevelOK` depends on the integrand only through its value. -/
lemma levelOK_congr {m : ℕ} {w : LevelW m} {q q' : LC (m + 1)} {c0 : LC m}
    (hq : T.ev (m + 1) q = T.ev (m + 1) q') (h : T.LevelOK m w q c0) : T.LevelOK m w q' c0 := by
  intro hm
  obtain ⟨h1, h2⟩ := h hm
  exact ⟨hq ▸ h1, h2⟩

/-- `ValidW` depends on the integrand only through its value. -/
lemma validW_congr_succ {m : ℕ} {q q' : LC (m + 1)} {w : ADW (m + 1)}
    (hq : T.ev (m + 1) q = T.ev (m + 1) q') (h : T.ValidW (m + 1) q w) : T.ValidW (m + 1) q' w := by
  obtain ⟨c0, hL, hV⟩ := h
  exact ⟨c0, T.levelOK_congr hq hL, hV⟩

/-- **The step of `stepMW` that passes a code down is a valid level.** -/
lemma stepMW_levelOK (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hmT : m < T.n) (hc1 : certC Fc ks lv (m + 1) = true) (q : LC (m + 1)) (c : LC m)
    (lw : LevelW m) (hs : stepMW Fc ks lv m q = .inr (c, lw)) : T.LevelOK m lw q c := by
  unfold stepMW at hs
  dsimp only at hs
  split_ifs at hs with hz
  cases hkm : ks m with
  | prim η =>
    simp only [hkm] at hs
    split_ifs at hs with hr
    split at hs
    · cases hs
    · rename_i Q1 P hch
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact T.levelOK_prim hmon hdeg m hmT hc1 hkm q hz _ rfl (by simpa using hr) Q1 P hch
  | exp a =>
    simp only [hkm] at hs
    split_ifs at hs with hr
    split at hs
    · cases hs
    · rename_i ys hys
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact T.levelOK_exp hmon hdeg m hmT hc1 hkm q hz _ rfl _ rfl (by simpa using hr) _ rfl
        ys hys

/-- **Every antiderivative returned by `elMWFR` is valid.** -/
theorem elMWFR_valid (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (n : ℕ) (hn : T.n = n) (hc : certC Fc ks lv n = true)
    (hgen : ∀ z : L, z ∈ T.F n) :
    ∀ m, m ≤ n → ∀ (q : LC m) (N : ℕ) (w : ADW m), elMWFR Fc ks lv m q N = some (some w) →
      T.ValidW m q w
  | 0, _, q, N, w, h => by
    rw [elMWFR] at h
    obtain ⟨N', hN'⟩ := elMWF_elMW (fun hl q0 ↦ elM_line hmon hdeg hsh T n hc hl q0) 0 q N _ h
    exact T.elMW_valid hmon hdeg hsh n hn hc hgen 0 (Nat.zero_le _) q N' w hN'
  | m + 1, hmn, q, N, w, h => by
    have hc1 := certC_le hc (m + 1) hmn
    have hTr : T.Tr (m + 1) := (T.mspecs hmon hdeg lv (m + 1) (by omega) hc1).hyp.tr
    have hev := T.ev_redFast m hTr q
    rw [elMWFR] at h
    rcases hs : stepMW Fc ks lv m (redFast Fc ks m q) with r0 | ⟨c, lw⟩
    · rw [hs] at h
      dsimp only at h
      have he : elMW Fc ks lv (m + 1) (redFast Fc ks m q) N = some (some w) := by
        rw [elMW_succ, hs]; exact h
      exact T.validW_congr_succ hev (T.elMW_valid hmon hdeg hsh n hn hc hgen (m + 1) hmn _ N w he)
    · rw [hs] at h
      dsimp only at h
      obtain ⟨o, ho, hoe⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨w0, rfl, rfl⟩ := Option.map_eq_some_iff.mp hoe
      exact ⟨c, T.levelOK_congr hev (T.stepMW_levelOK hmon hdeg m (by omega) hc1 _ c lw hs),
        elMWFR_valid hmon hdeg hsh n hn hc hgen m (by omega) c N w0 ho⟩

/-- Two codes of the same value in every realization: `elM` gives them the same answer. -/
lemma elM_value (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (n : ℕ) (hn : T.n = n) (hc : certC Fc ks lv n = true)
    (m : ℕ) (hmn : m ≤ n) (q q' : LC m)
    (hq : ∀ (L' : Type u) [Field L'] [Differential L'] [Algebra Cc L'] [DifferentialAlgebra Cc L']
      [CharZero L'] (T' : MTower Fc ks Cc L'), T'.n = m → T'.Tr m → T'.ev m q = T'.ev m q')
    (N : ℕ) (b : Bool) (h : elM Fc ks lv m q N = some b) :
    ∃ N', elM Fc ks lv m q' N' = some b := by
  obtain ⟨T1, hT1n, -, hT1gen, -⟩ := T.exists_sub m (by omega)
  have hcm := certC_le hc m hmn
  have hTr : T1.Tr m := (T1.mspecs hmon hdeg lv m (by omega) hcm).hyp.tr
  have heq := hq _ T1 hT1n hTr
  obtain ⟨N₀, hN₀⟩ := elM_decides_any hmon hdeg hsh T1 m hT1n hcm hT1gen q'
  obtain ⟨b', hb', hiff', -⟩ := hN₀ N₀ le_rfl
  have hiff := (elM_sound hmon hdeg hsh T1 m hT1n hcm hT1gen q N b h).1
  rw [heq] at hiff
  refine ⟨N₀, hb'.trans ?_⟩
  congr 1
  cases b <;> cases b' <;> simp_all

/-- **An answer of `elMWFR` is the answer of `elM` at some bound.** -/
theorem elMWFR_elM (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (n : ℕ) (hn : T.n = n) (hc : certC Fc ks lv n = true) :
    ∀ m, m ≤ n → ∀ (q : LC m) (N : ℕ) (r : Option (ADW m)), elMWFR Fc ks lv m q N = some r →
      ∃ N', elM Fc ks lv m q N' = some r.isSome
  | 0, _, q, N, r, h => by
    rw [elMWFR] at h
    obtain ⟨N', hN'⟩ := elMWF_elMW (fun hl q0 ↦ elM_line hmon hdeg hsh T n hc hl q0) 0 q N _ h
    refine ⟨N', ?_⟩
    rw [← elMW_isSome, hN']
    rfl
  | m + 1, hmn, q, N, r, h => by
    have hc1 := certC_le hc (m + 1) hmn
    -- the answer for the reduced code
    have hred : ∃ N', elM Fc ks lv (m + 1) (redFast Fc ks m q) N' = some r.isSome := by
      rw [elMWFR] at h
      rcases hs : stepMW Fc ks lv m (redFast Fc ks m q) with r0 | ⟨c, lw⟩
      · rw [hs] at h
        dsimp only at h
        refine ⟨N, ?_⟩
        rw [← elMW_isSome, elMW_succ, hs]
        dsimp only
        rw [h]
        rfl
      · rw [hs] at h
        dsimp only at h
        obtain ⟨o, ho, hoe⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨N', hN'⟩ := elMWFR_elM hmon hdeg hsh n hn hc m (by omega) c N o ho
        have hw := elMW_isSome Fc ks lv m c N'
        rw [hN'] at hw
        obtain ⟨o', ho', ho'e⟩ := Option.map_eq_some_iff.mp hw
        refine ⟨N', ?_⟩
        rw [← elMW_isSome, elMW_succ, hs]
        dsimp only
        rw [ho']
        subst hoe
        cases o <;> cases o' <;> first | rfl | simp at ho'e
    obtain ⟨N', hN'⟩ := hred
    refine T.elM_value hmon hdeg hsh n hn hc (m + 1) hmn _ q ?_ N' _ hN'
    intro L' _ _ _ _ _ T' _ hTr
    exact T'.ev_redFast m hTr q

/-- **The answer "not elementary" of `elMWFR` is correct.** -/
theorem elMWFR_none (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (n : ℕ) (hn : T.n = n)
    (hc : certC Fc ks lv n = true) (hgen : ∀ z : L, z ∈ T.F n) (q : LC n) (N : ℕ)
    (h : elMWFR Fc ks lv n q N = some none) : ¬HasElementaryIntegral (T.ev n q) := by
  obtain ⟨N', hN'⟩ := T.elMWFR_elM hmon hdeg hsh n hn hc n le_rfl q N none h
  have h2 := (elM_sound hmon hdeg hsh T n hn hc hgen q N' false hN').1
  intro hE
  exact Bool.false_ne_true (h2.mp hE)

/-- **The answer "elementary" of `elMWFR` is correct.** -/
theorem elMWFR_elementary (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (n : ℕ) (hn : T.n = n)
    (hc : certC Fc ks lv n = true) (hgen : ∀ z : L, z ∈ T.F n) (q : LC n) (N : ℕ)
    (w : ADW n) (h : elMWFR Fc ks lv n q N = some (some w)) : HasElementaryIntegral (T.ev n q) := by
  obtain ⟨N', hN'⟩ := T.elMWFR_elM hmon hdeg hsh n hn hc n le_rfl q N (some w) h
  exact (elM_sound hmon hdeg hsh T n hn hc hgen q N' true hN').1.mpr rfl

end MTower

end Curves.MT
