import RischTragerBronstein.Mixed.DrvRead210

/-!
# (a218) The derivative reading `f = R(θ) θ′` without the condition `θ′ ≠ 0`

`Mixed/DrvRead210.lean` (a210) proves that `Nu(θ)/De(θ) = R(θ) θ′` with `R ∈ ℚ(Y)` has an
elementary integral when `θ′ ≠ 0`; the hypothesis was printed on the certificate line. Here it
is decided by a check: a root `θ` of the curve `P = ∑ aᵢ Yⁱ` with `θ′ = 0` is a root of the
coefficientwise derivative `P^δ = ∑ aᵢ′ Yⁱ` (`0 = (P(θ))′ = P^δ(θ) + P_Y(θ) θ′`,
`MTower.deriv_evθ`), so `θ′ ≠ 0` as soon as `P^δ` is invertible modulo `P`,

  `P^δ · W ≡ 1  (mod P)`     (`drvNZ`, `W` proposed by `invModU`, the identity by `zeroModR`),

or, first and cheaper, as soon as `P^δ` or the remainder of `P` modulo `P^δ` is a non-zero
constant.

The check passes exactly when `P^δ` is prime to `P`, i.e. when no factor of the curve (over the
field of the tower) has coefficients of derivative `0`: an irreducible factor `Q` of `P` divides
`P^δ` only if `Q^δ = 0`. So the check is the proved form of "the curve has no constant root"
and it refuses nothing else. (The first version inverted `θ′ = dθ(θ)`, `dθ = dThetaC P`: the same
condition, but the Euclidean algorithm on the dense `dθ` took 2.3 s on `y³ − eˣ y = x` and more
than 15 s on `y³ − log(x) y = x`; `P^δ` is as sparse as the curve.)

* `drvNZ`, **`MTower.drvNZ_sound`**: the check, and `θ′ ≠ 0` at every root of the curve.
* **`MTower.drv_elemU`**: `drvChk` and `drvNZ` ⟹ `Nu(θ)/De(θ)` has an elementary integral.
* `frontDrvU`, **`frontDrvU_sound`**, **`frontDrvULine_sound`**: the same for the coefficients
  compiled from expressions, in every realization of the compiled tower, **for every root `θ` of
  the curve**; `frontDrvU_frontDrv`: its answers are answers of `frontDrv`.
* `frontDrvB`: one computation returning `(r, s, drvNZ)`, for the command line
  (`frontDrvBLine_sound` when the check passed, `frontDrvBLine_cond` otherwise).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

section Codes

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- **The check that no root of the curve has derivative `0`**: the polynomial
`P^δ = ∑ aᵢ′ Yⁱ` (the derivation applied to the coefficients of the curve) is invertible modulo
the curve (`W` by the extended Euclidean algorithm, unverified; the identity `P^δ · W ≡ 1` is
checked). A root `θ` with `θ′ = 0` would be a root of `P^δ`, since
`0 = (P(θ))′ = P^δ(θ) + P_Y(θ) θ′`. (`P^δ` has degree `< n` and coefficients as simple as
those of the curve: the Euclidean algorithm on `θ′ = dθ(θ)` itself took 2.3 s on
`y³ − eˣ y = x` and more than 15 s on `y³ − log(x) y = x`.) First the cheap cases: `P^δ` is a
non-zero constant, or the remainder of `P` modulo `P^δ` is a non-zero constant (always a constant
when `P^δ` is linear in `Y`): then `P` and `P^δ` have no common root, without an inverse. -/
def drvNZ (m : ℕ) (P : GPoly (LC (m + 1))) : Bool :=
  let O1 := MOr Fc ks (m + 1)
  let Pd := GPoly.mapD O1 P
  match GPoly.trim O1 Pd with
  | [c] => !O1.isZero c
  | _ =>
    match GPoly.trim O1 (remP O1 Pd P) with
    | [c] => !O1.isZero c
    | _ => zeroModR Fc ks m P (GPoly.sub O1 (GPoly.mul O1 Pd (invModU O1 P Pd)) [O1.one])

end Codes

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- **`drvNZ` is sound**: a root of the curve has a non-zero derivative. -/
theorem drvNZ_sound (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (P : GPoly (LC (m + 1)))
    (hP : T.evθ m h1 θ P = 0) (h : drvNZ Fc ks m P = true) : θ′ ≠ 0 := by
  unfold drvNZ at h
  dsimp only at h
  have hdP := T.deriv_evθ m h1 θ P
  rw [hP, Derivation.map_zero] at hdP
  intro h0
  rw [h0, mul_zero, add_zero] at hdP
  split at h
  · rename_i c hc
    have hne : (T.MPr (m + 1) h1).sem c ≠ 0 := fun hz ↦ by
      rw [((T.MPr (m + 1) h1).isZero_iff c).mpr hz] at h; cases h
    have hC : GPoly.toPoly (T.MPr (m + 1) h1) (GPoly.mapD (MOr Fc ks (m + 1)) P) =
        C ((T.MPr (m + 1) h1).sem c) := by
      rw [← GPoly.toPoly_trim (T.MPr (m + 1) h1), hc]; simp
    unfold evθ at hdP
    rw [hC, aeval_C] at hdP
    exact hne ((algebraMap (T.F (m + 1)) L).injective (by rw [← hdP, map_zero]))
  split at h
  · rename_i c hc
    have hne : (T.MPr (m + 1) h1).sem c ≠ 0 := fun hz ↦ by
      rw [((T.MPr (m + 1) h1).isZero_iff c).mpr hz] at h; cases h
    have h2 := T.evθ_remP m h1 θ (GPoly.mapD (MOr Fc ks (m + 1)) P) hdP.symm P
    rw [hP] at h2
    have hC : GPoly.toPoly (T.MPr (m + 1) h1)
        (remP (MOr Fc ks (m + 1)) (GPoly.mapD (MOr Fc ks (m + 1)) P) P) =
        C ((T.MPr (m + 1) h1).sem c) := by
      rw [← GPoly.toPoly_trim (T.MPr (m + 1) h1), hc]; simp
    unfold evθ at h2
    rw [hC, aeval_C] at h2
    exact hne ((algebraMap (T.F (m + 1)) L).injective (by rw [h2, map_zero]))
  · have e0 := T.zeroModR_sound m h1 θ _ _ hP h
    rw [evθ_subR, evθ_mulR, evθ_oneR, sub_eq_zero] at e0
    rw [← hdP, zero_mul] at e0
    exact zero_ne_one e0

/-- **The derivative reading, unconditional**: if `drvChk` and `drvNZ` hold, `Nu(θ)/De(θ)` has an
elementary integral at every root `θ` of the curve. -/
theorem drv_elemU (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (P Nu De : GPoly (LC (m + 1)))
    (hP : T.evθ m h1 θ P = 0) (r s : CPoly ℚ)
    (hchk : drvChk Fc ks m P Nu De r s = true) (hnz : drvNZ Fc ks m P = true) :
    HasElementaryIntegral (T.evθ m h1 θ Nu / T.evθ m h1 θ De) :=
  T.drv_elem m h1 θ P Nu De hP r s hchk (T.drvNZ_sound m h1 θ P hP hnz)

end MTower

namespace Front

open Curves Curves.LT Curves.MT CPoly Sup

variable (Fc : BPoly ℚ)

/-- **The derivative reading of `∫ (∑ eⱼ θʲ)/(∑ dⱼ θʲ)`, with the check that no root of the
curve is a constant**: `R = r/s` when both checks pass. -/
def frontDrvU (ps es ds : List EE) : Option (CPoly ℚ × CPoly ℚ) :=
  let E := nkE ps (es ++ ds)
  match E.nodesOf.length with
  | 0 => none
  | m + 1 =>
    let K := ksOf Fc E
    if !(certC Fc K (lvOf Fc E) (m + 1)) then none else
    match allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf K (m + 1) e).bind (polyOf Fc m K)),
      allSomeL (es.map fun e ↦ comp Fc E.nodesOf K (m + 1) e),
      allSomeL (ds.map fun e ↦ comp Fc E.nodesOf K (m + 1) e) with
    | some Pp, some Nu, some De =>
      let P := nkPC Fc K m Pp
      match drvFind Fc K m P Nu De with
      | some (r, s) =>
        if drvChk Fc K m P Nu De r s && drvNZ Fc K m P then some (r, s) else none
      | none => none
    | _, _, _ => none

/-- An answer of `frontDrvU` is an answer of `frontDrv`. -/
theorem frontDrvU_frontDrv (ps es ds : List EE) (rs : CPoly ℚ × CPoly ℚ)
    (hb : frontDrvU Fc ps es ds = some rs) : frontDrv Fc ps es ds = some rs := by
  unfold frontDrvU at hb
  unfold frontDrv
  dsimp only at hb ⊢
  split
  · rename_i h0
    rw [h0] at hb
    cases hb
  rename_i m hlen
  rw [hlen] at hb
  dsimp only at hb ⊢
  split_ifs at hb ⊢ with hc
  split at hb
  · rename_i Pp Nu De hPp hNu hDe
    rw [hPp, hNu, hDe]
    dsimp only
    split at hb
    · rename_i r s hfind
      rw [hfind]
      dsimp only
      split_ifs at hb with hchk
      rw [Bool.and_eq_true] at hchk
      rw [if_pos hchk.1]
      exact hb
    · cases hb
  · cases hb

/-- **The derivative reading with the outcome of the check `drvNZ`** (one computation for the
command line): `(r, s, b)` when `drvChk` passes, `b` the value of `drvNZ`. With `b = true` it is
an answer of `frontDrvU` (`frontDrvB_U`: no condition on the root); in any case an answer of
`frontDrv` (`frontDrvB_frontDrv`: for the roots with `θ′ ≠ 0`). -/
def frontDrvB (ps es ds : List EE) : Option (CPoly ℚ × CPoly ℚ × Bool) :=
  let E := nkE ps (es ++ ds)
  match E.nodesOf.length with
  | 0 => none
  | m + 1 =>
    let K := ksOf Fc E
    if !(certC Fc K (lvOf Fc E) (m + 1)) then none else
    match allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf K (m + 1) e).bind (polyOf Fc m K)),
      allSomeL (es.map fun e ↦ comp Fc E.nodesOf K (m + 1) e),
      allSomeL (ds.map fun e ↦ comp Fc E.nodesOf K (m + 1) e) with
    | some Pp, some Nu, some De =>
      let P := nkPC Fc K m Pp
      match drvFind Fc K m P Nu De with
      | some (r, s) =>
        if drvChk Fc K m P Nu De r s then some (r, s, drvNZ Fc K m P) else none
      | none => none
    | _, _, _ => none

/-- An answer of `frontDrvB` is an answer of `frontDrv`. -/
theorem frontDrvB_frontDrv (ps es ds : List EE) (r s : CPoly ℚ) (b : Bool)
    (hb : frontDrvB Fc ps es ds = some (r, s, b)) : frontDrv Fc ps es ds = some (r, s) := by
  unfold frontDrvB at hb
  unfold frontDrv
  dsimp only at hb ⊢
  split
  · rename_i h0
    rw [h0] at hb
    cases hb
  rename_i m hlen
  rw [hlen] at hb
  dsimp only at hb ⊢
  split_ifs at hb ⊢ with hc
  split at hb
  · rename_i Pp Nu De hPp hNu hDe
    rw [hPp, hNu, hDe]
    dsimp only
    split at hb
    · rename_i r' s' hfind
      rw [hfind]
      dsimp only
      split_ifs at hb with hchk
      rw [if_pos hchk]
      simp only [Option.some.injEq, Prod.mk.injEq] at hb ⊢
      exact ⟨hb.1, hb.2.1⟩
    · cases hb
  · cases hb

/-- An answer of `frontDrvB` with the check `drvNZ` passed is an answer of `frontDrvU`. -/
theorem frontDrvB_U (ps es ds : List EE) (r s : CPoly ℚ)
    (hb : frontDrvB Fc ps es ds = some (r, s, true)) : frontDrvU Fc ps es ds = some (r, s) := by
  unfold frontDrvB at hb
  unfold frontDrvU
  dsimp only at hb ⊢
  split
  · rename_i h0
    rw [h0] at hb
    cases hb
  rename_i m hlen
  rw [hlen] at hb
  dsimp only at hb ⊢
  split_ifs at hb ⊢ with hc
  split at hb
  · rename_i Pp Nu De hPp hNu hDe
    try rw [hPp, hNu, hDe]
    try dsimp only
    split at hb
    · rename_i r' s' hfind
      try rw [hfind]
      try dsimp only
      split_ifs at hb with hchk
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      rw [if_pos (by rw [Bool.and_eq_true]; exact ⟨hchk, hb.2.2⟩)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨hb.1, hb.2.1⟩
    · cases hb
  · cases hb

variable {Fc} {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **`frontDrvU` is sound, with no condition on the root**: in every realization `T` of the
compiled tower, for every root `θ` of `Yⁿ + ∑ aᵢ Yⁱ`, the integrand has an elementary integral. -/
theorem frontDrvU_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es ds : List EE) (rs : CPoly ℚ × CPoly ℚ)
    (hb : frontDrvU Fc ps es ds = some rs)
    (T : MTower Fc (ksOf Fc (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) := by
  classical
  have hb0 := frontDrvU_frontDrv Fc ps es ds rs hb
  refine frontDrv_sound hmon hdeg ps es ds rs hb0 T hn θ hθ ?_
  -- `θ′ ≠ 0` from the check `drvNZ`
  unfold frontDrvU at hb
  dsimp only at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps (es ++ ds)).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps (es ++ ds)).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn
  dsimp only at hb
  by_cases hc : certC Fc (ksOf Fc (nkE ps (es ++ ds))) (lvOf Fc (nkE ps (es ++ ds))) (m + 1) = true
  swap
  · rw [if_pos (by simpa using hc)] at hb; cases hb
  rw [if_neg (by simp [hc])] at hb
  have MS := T.mspecs hmon hdeg (lvOf Fc (nkE ps (es ++ ds))) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  split at hb
  · rename_i Pp Nu De hPp hNu hDe
    split at hb
    · rename_i r s hfind
      split_ifs at hb with hchk
      rw [Bool.and_eq_true] at hchk
      obtain ⟨hPl, hPe, -, -⟩ :=
        nkR_vals m (nkE ps (es ++ ds)) ps es ds T hTr Pp Nu De hPp hNu hDe θ
      have hθ' : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i =
          0 := by
        rw [hPl, ← hθ]
        congr 1
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
      have hP : T.evθ m hTr θ (nkPC Fc (ksOf Fc (nkE ps (es ++ ds))) m Pp) = 0 := by
        rw [T.evθ_nkPC]; exact hθ'
      exact T.drvNZ_sound m hTr θ _ hP hchk.2
    · cases hb
  · cases hb

/-- `frontDrvU` over the line of the command line (`nkLine`): no condition on the root. -/
theorem frontDrvULine_sound (ps es ds : List EE) (rs : CPoly ℚ × CPoly ℚ)
    (hb : frontDrvU nkLine ps es ds = some rs)
    (T : MTower nkLine (ksOf nkLine (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) :=
  frontDrvU_sound (lineC_monic _) (lineC_deg _) ps es ds rs hb T hn θ hθ

/-- **`frontDrvB` over the line, check passed**: elementary for every root of the curve. -/
theorem frontDrvBLine_sound (ps es ds : List EE) (r s : CPoly ℚ)
    (hb : frontDrvB nkLine ps es ds = some (r, s, true))
    (T : MTower nkLine (ksOf nkLine (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) :=
  frontDrvULine_sound ps es ds (r, s) (frontDrvB_U nkLine ps es ds r s hb) T hn θ hθ

/-- **`frontDrvB` over the line, in any case**: elementary for every root with `θ′ ≠ 0`. -/
theorem frontDrvBLine_cond (ps es ds : List EE) (r s : CPoly ℚ) (b : Bool)
    (hb : frontDrvB nkLine ps es ds = some (r, s, b))
    (T : MTower nkLine (ksOf nkLine (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hθ0 : θ′ ≠ 0) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) :=
  frontDrvLine_sound ps es ds (r, s) (frontDrvB_frontDrv nkLine ps es ds r s b hb) T hn θ hθ hθ0

end Front

end Curves.MT
