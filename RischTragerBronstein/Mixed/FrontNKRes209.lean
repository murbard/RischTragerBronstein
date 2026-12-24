import RischTragerBronstein.Mixed.NKResProp209
import RischTragerBronstein.Mixed.FrontNKP193

/-!
# (a209) The non-Kummer front end over a logarithm: the residue criterion at a finite place

`frontNKLogF ps es ds` answers `true` only if `∫ (∑ⱼ eⱼ θʲ)/(∑ⱼ dⱼ θʲ)` is **not** elementary, for
`θⁿ + ∑ᵢ aᵢ θⁱ = 0` over a tower whose top generator `t` is a logarithm (the curve with a single
place at infinity, `nkShape`): the integrand is reduced modulo the curve to `∑ⱼ (fpⱼ(t)/D(t)) θʲ`
(unverified code, the result checked exactly: `nkTrChk`), unverified code proposes a finite place
of the curve above a root of `D` (`P209.finResFind`), and the proved check `finResChk` certifies
that the place is unramified, the pole simple and the residue of the integrand there **not a
constant** (`MTower.nk_not_elem_finRes`, the Rothstein–Trager residue criterion on the curve).

Theorems: `nkFinRes_sound`, **`frontNKLogF_sound`**, `frontNKLineF_sound` over the line of the CLI.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT Curves.MT.FR CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ)

/-- **The residue test once the coefficients are compiled**: `true` only if the integrand
`Nu(θ)/De(θ)` has a finite place with a non-constant residue (checked by `finResChk`). -/
def nkFinRes (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (Nu De : GPoly (LC (m + 1))) : Bool :=
  let K := ksOf Fc E
  let P := nkPC Fc K m Pp
  let V0 := invModU (MOr Fc K (m + 1)) P De
  let fD := nkRedR Fc K m P Nu V0 Pp.length
  nkTrChk Fc K m Pp Nu De V0 (nkFlR m fD.1 fD.2) &&
    match P209.finResFind Fc K m η Pp fD.1 fD.2 with
    | some cp => finResChk Fc K m η Pp fD.1 fD.2 cp
    | none => false

/-- `frontNKLogF` once the height `m + 1` of the tower of `E` is known. -/
def nkFCore (m : ℕ) (E : EE) (ps es ds : List EE) : Bool :=
  if !(certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1)) then false else
  match ksOf Fc E m with
  | .exp _ => false
  | .prim η =>
    match allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf (ksOf Fc E) (m + 1) e).bind
        (polyOf Fc m (ksOf Fc E))),
      allSomeL (es.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e),
      allSomeL (ds.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) with
    | some Pp, some Nu, some De => nkFinRes Fc m E η Pp Nu De
    | _, _, _ => false

/-- **The residue criterion as a front end** for `∫ (∑ⱼ eⱼ θʲ)/(∑ⱼ dⱼ θʲ)`,
`θⁿ + ∑ aᵢ θⁱ = 0`, over a logarithm: `true` only if the integral is not elementary. -/
def frontNKLogF (ps es ds : List EE) : Bool :=
  match (nkE ps (es ++ ds)).nodesOf.length with
  | 0 => false
  | m + 1 => nkFCore Fc m (nkE ps (es ++ ds)) ps es ds

universe u

variable {Fc}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **The residue test is correct**: its answer `true` proves that the integral is not
elementary. -/
theorem nkFinRes_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (Nu De : GPoly (LC (m + 1))) (hb : nkFinRes Fc m E η Pp Nu De = true)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1)
    (hc : certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true) (hk : ksOf Fc E m = .prim η)
    (hTr : T.Tr (m + 1)) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    T.evθ m hTr θ De ≠ 0 ∧
      ¬ HasElementaryIntegral (T.evθ m hTr θ Nu / T.evθ m hTr θ De) := by
  unfold nkFinRes at hb
  dsimp only at hb
  rw [Bool.and_eq_true] at hb
  obtain ⟨hchk, hfind⟩ := hb
  split at hfind
  swap
  · cases hfind
  rename_i cp _
  obtain ⟨hne, e⟩ := T.nkTr_eq m hTr Pp Nu De _ _ hchk θ hθ
  refine ⟨hne, ?_⟩
  have hshp : nkShape Fc (ksOf Fc E) m Pp = true := by
    simp only [nkTrChk, Bool.and_eq_true] at hchk
    exact hchk.1.1.1
  have hl : (nkRedR Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp) Nu
      (invModU (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) De) Pp.length).1.length =
      Pp.length := by
    simp only [nkTrChk, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact (List.length_map _).symm.trans hchk.2
  rw [e]
  simp only [T.sem_nkFlR m hTr]
  exact T.nk_not_elem_finRes hmon hdeg m hn hc hk Pp hshp θ hθ hgen _ hl _ cp hfind

/-- **Every answer `true` of `nkFCore` is correct.** -/
theorem nkFCore_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es ds : List EE)
    (hb : nkFCore Fc m E ps es ds = true)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    ¬ HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length, evE Fc T E.nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length, evE Fc T E.nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) := by
  classical
  unfold nkFCore at hb
  by_cases hc : certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true
  swap
  · rw [if_pos (by simpa using hc)] at hb; cases hb
  rw [if_neg (by simp [hc])] at hb
  split at hb
  · cases hb
  rename_i η hkη
  split at hb
  swap
  · cases hb
  rename_i Pp Nu De hPp hNu hDe
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  obtain ⟨hPl, hPe, hNe, hDe'⟩ := nkR_vals m E ps es ds T hTr Pp Nu De hPp hNu hDe θ
  have hθ' : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0 := by
    rw [hPl, ← hθ]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
  rw [← hNe, ← hDe']
  exact (nkFinRes_sound hmon hdeg m E η Pp Nu De hb T hn hc hkη hTr θ hθ' hgen).2

/-- **Every answer `true` of `frontNKLogF` is correct**: for every realization `T` of the
compiled tower and every root `θ` of `Yⁿ + ∑ aᵢ Yⁱ` generating `L` over it, the integrand
`(∑ⱼ eⱼ θʲ)/(∑ⱼ dⱼ θʲ)` has no elementary integral. -/
theorem frontNKLogF_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es ds : List EE)
    (hb : frontNKLogF Fc ps es ds = true)
    (T : MTower Fc (ksOf Fc (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (es ++ ds)).nodesOf.length) {θ}) :
    ¬ HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) := by
  unfold frontNKLogF at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps (es ++ ds)).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps (es ++ ds)).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  exact nkFCore_sound hmon hdeg m _ ps es ds hb T hn θ hθ hgen

/-- **Every answer `true` of `frontNKLogF` over the line of the CLI is correct.** -/
theorem frontNKLineF_sound (ps es ds : List EE)
    (hb : frontNKLogF nkLine ps es ds = true)
    (T : MTower nkLine (ksOf nkLine (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (es ++ ds)).nodesOf.length) {θ}) :
    ¬ HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) :=
  frontNKLogF_sound (lineC_monic _) (lineC_deg _) ps es ds hb T hn θ hθ hgen

end Curves.MT.Front
