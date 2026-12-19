import RischTragerBronstein.Mixed.NKFast189
import RischTragerBronstein.Mixed.FrontNK183
import RischTragerBronstein.Mixed.NKWitTVR
import RischTragerBronstein.Mixed.MTFastR

/-!
# The non-Kummer front end over a logarithm: denominators in `θ`, a complete trace part (a189)

`frontNKLogR ps es ds N` decides `∫ (∑ⱼ eⱼ θʲ)/(∑ⱼ dⱼ θʲ)` for `θⁿ + ∑ᵢ aᵢ θⁱ = 0` over a tower
whose top generator `t` is a logarithm, the curve with a single place at infinity (`nkShape`):

* the integrand is reduced modulo the curve to `∑_{j<n} (bⱼ(t)/D(t)) θʲ` by unverified code (the
  inverse of the denominator by the extended Euclidean algorithm over `Fₘ(t)`, a common
  denominator `D`), and the reduction is **checked** (`nkRChk`): `den · V ≡ 1`,
  `den · ∑ (bⱼ/D) Yʲ ≡ num` modulo the curve, `D` squarefree, and the residue-free certificate
  `Bᵏ ≡ U D` of `nk_iffTVR` (`resCert`; `k`, `U` proposed by `nkResK`);
* the exact part is decided on the basis of the shape (`nkCandV`) by `exactTLSWF`
  (`= exactTLSW`), the trace part by `elMWFR`, which on a line always answers
  (`elMWFR_isSome_line`) — `frontNKLog` used `elM`, whose base case `decideTotal` with the bound
  `3` has no answer for `(-2/3)/x`: the cause of the missing answer for
  `y^2/x where y^3 + y = log(x)` (a183, "not done" 5).

Theorems: `MTower.nkR_eq` (the checked reduction), `MTower.nkR_iff` (the decision, from
`nk_iffTVR`), `MTower.nkR_valid` (the antiderivative), `MTower.elMWFR_validE`;
**`frontNKLogR_sound`**, **`frontNKLogR_valid`**, and `frontNKLineR_sound`, `frontNKLineR_valid`
over the line of the CLI.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

section Codes

/-- (untrusted) The inverse of `De` modulo `P`, by the extended Euclidean algorithm. -/
def invModU {α : Type} (O : COps α) (P De : GPoly α) : GPoly α :=
  let e := GPoly.egcd O De P
  let g := GPoly.trim O e.1
  remP O P (GPoly.smul O (O.inv (g.getD 0 O.zero)) e.2.1)

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- `p ≡ 0` modulo `P`, by the zero test of the reduced operations. -/
def zeroModR (m : ℕ) (P p : GPoly (LC (m + 1))) : Bool :=
  (remP (MOr Fc ks (m + 1)) P p).all (MOr Fc ks (m + 1)).isZero

/-- (untrusted) `Nu · V` reduced modulo `P` and written `∑_{j<n} (fpⱼ/D) Yʲ`. -/
def nkRedR (m : ℕ) (P Nu V : GPoly (LC (m + 1))) (n : ℕ) : List (GPoly (LC m)) × GPoly (LC m) :=
  let O := MO Fc ks m
  let O1 := MOr Fc ks (m + 1)
  let B := (remP O1 P (GPoly.mul O1 Nu V)).map (redC Fc ks m)
  let D := lcmGL O (B.map fun c ↦ c.2)
  ((List.range n).map fun j ↦
    let c := B.getD j O1.zero
    GPoly.mul O c.1 (GPoly.divMod O D c.2).1, D)

/-- (untrusted) The cofactor `U` with `Bᵏ ≡ U D` modulo the curve. -/
def nkResU (m : ℕ) (Pp fp : List (GPoly (LC m))) (D : GPoly (LC m)) (k : ℕ) :
    List (GPoly (LC m)) :=
  let O := MO Fc ks m
  let O1 := MOr Fc ks (m + 1)
  (remP O1 (nkPC Fc ks m Pp) (sysPowC O1 (fp.map (polyCode Fc ks m)) k)).map fun c ↦
    let c' := redC Fc ks m (O1.mul c (O1.inv (polyCode Fc ks m D)))
    GPoly.smul O (O.inv (c'.2.getD 0 O.zero)) c'.1

/-- (untrusted) The first exponent `k ≤ bound` with a residue-free certificate, and its `U`. -/
def nkResK (m : ℕ) (Pp fp : List (GPoly (LC m))) (D : GPoly (LC m)) (bound : ℕ) :
    ℕ × List (GPoly (LC m)) :=
  ((List.range bound).findSome? fun k0 ↦
    let U := nkResU Fc ks m Pp fp D (k0 + 1)
    if resCert Fc ks m Pp fp D (k0 + 1) U then some (k0 + 1, U) else none).getD (0, [])

/-- **The checks of the reduced integrand**: the shape of the curve, `De · V ≡ 1` and
`De · ∑ (fpⱼ/D) Yʲ ≡ Nu` modulo the curve, `D` squarefree, the residue-free certificate, the power
sums, the length of `fp`. -/
def nkRChk (m : ℕ) (Pp : List (GPoly (LC m))) (Nu De V : GPoly (LC (m + 1)))
    (fp : List (GPoly (LC m))) (D : GPoly (LC m)) (k : ℕ) (U : List (GPoly (LC m)))
    (s : List (LC (m + 1))) : Bool :=
  let O1 := MOr Fc ks (m + 1)
  let P := nkPC Fc ks m Pp
  nkShape Fc ks m Pp &&
    zeroModR Fc ks m P (GPoly.sub O1 (GPoly.mul O1 De V) [O1.one]) &&
    zeroModR Fc ks m P (GPoly.sub O1 (GPoly.mul O1 De (nkFlR m fp D)) Nu) &&
    GPoly.squarefreeCheck (MO Fc ks m) D && resCert Fc ks m Pp fp D k U &&
    traceCF Fc ks m P s && decide (fp.length = Pp.length)

end Codes

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

lemma evθ_mulR (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (A B : GPoly (LC (m + 1))) :
    T.evθ m h1 θ (GPoly.mul (MOr Fc ks (m + 1)) A B) = T.evθ m h1 θ A * T.evθ m h1 θ B := by
  unfold evθ
  rw [GPoly.toPoly_mul, map_mul]

lemma evθ_subR (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (A B : GPoly (LC (m + 1))) :
    T.evθ m h1 θ (GPoly.sub (MOr Fc ks (m + 1)) A B) = T.evθ m h1 θ A - T.evθ m h1 θ B := by
  unfold evθ
  rw [GPoly.toPoly_sub, map_sub]

lemma evθ_oneR (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) :
    T.evθ m h1 θ [(MOr Fc ks (m + 1)).one] = 1 := by
  rw [T.evθ_list m h1 θ]
  simp [(T.MPr (m + 1) h1).sem_one]

/-- A polynomial with zero remainder modulo `P` vanishes at a root of `P`. -/
lemma zeroModR_sound (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (P p : GPoly (LC (m + 1)))
    (hP : T.evθ m h1 θ P = 0) (h : zeroModR Fc ks m P p = true) : T.evθ m h1 θ p = 0 := by
  set O1 := MOr Fc ks (m + 1)
  set M1 := T.MPr (m + 1) h1
  unfold zeroModR at h
  rw [List.all_eq_true] at h
  have h0 : GPoly.toPoly M1 (remP O1 P p) = 0 := by
    refine Polynomial.ext fun i ↦ ?_
    rw [coeff_toPoly_sem, Polynomial.coeff_zero]
    by_cases hi : i < (remP O1 P p).length
    · rw [List.getD_eq_getElem _ _ hi]
      exact (M1.isZero_iff _).mp (h _ (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (by omega)]; exact M1.sem_zero
  rw [← T.evθ_remP m h1 θ P hP p, evθ, h0, map_zero]

/-- **The checked reduction**: the denominator does not vanish at `θ` and the integrand is
`∑_{j<n} (fpⱼ/D) θʲ`. -/
theorem nkR_eq (m : ℕ) (h1 : T.Tr (m + 1)) (Pp : List (GPoly (LC m)))
    (Nu De V : GPoly (LC (m + 1))) (fp : List (GPoly (LC m))) (D : GPoly (LC m)) (k : ℕ)
    (U : List (GPoly (LC m))) (s : List (LC (m + 1)))
    (hchk : nkRChk Fc ks m Pp Nu De V fp D k U s = true) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0) :
    T.evθ m h1 θ De ≠ 0 ∧ T.evθ m h1 θ Nu / T.evθ m h1 θ De =
      ∑ j ∈ Finset.range Pp.length, T.evP m (fp.getD j []) / T.evP m D * θ ^ j := by
  simp only [nkRChk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨-, hV⟩, hB⟩, -⟩, -⟩, -⟩, hl⟩ := hchk
  have hP : T.evθ m h1 θ (nkPC Fc ks m Pp) = 0 := by rw [T.evθ_nkPC]; exact hθ
  have e1 := T.zeroModR_sound m h1 θ _ _ hP hV
  have e2 := T.zeroModR_sound m h1 θ _ _ hP hB
  rw [evθ_subR, evθ_mulR, evθ_oneR] at e1
  rw [evθ_subR, evθ_mulR] at e2
  have hne : T.evθ m h1 θ De ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_sub] at e1
    exact one_ne_zero (neg_eq_zero.mp e1)
  refine ⟨hne, ?_⟩
  have e3 : T.evθ m h1 θ (nkFlR m fp D) =
      ∑ j ∈ Finset.range Pp.length, T.evP m (fp.getD j []) / T.evP m D * θ ^ j := by
    rw [T.evθ_list m h1 θ, show (nkFlR m fp D).length = Pp.length by
      rw [← hl]; exact List.length_map _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [T.sem_nkFlR m h1 fp D j]
  rw [← e3, div_eq_iff hne]
  linear_combination -e2

/-- **The decision for the reduced integrand** (`nk_iffTVR` with the checks of `nkRChk`, the
exact part by `exactTLSWF`). -/
theorem nkR_iff (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {η : LC m} (hk : ks m = .prim η)
    (h1 : T.Tr (m + 1)) (Pp : List (GPoly (LC m)))
    (Nu De V : GPoly (LC (m + 1))) (fp : List (GPoly (LC m))) (D : GPoly (LC m)) (k : ℕ)
    (U : List (GPoly (LC m))) (s : List (LC (m + 1)))
    (hchk : nkRChk Fc ks m Pp Nu De V fp D k U s = true) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (dg : List (FRep (LC m))) (r : ℕ → ℤ) (Tc Ti : List (List (LC (m + 1))))
    (o1 : Option (List ℚ × List (LC (m + 1))))
    (hex : exactTLSWF Fc ks m η
      (fun n A0 q hh G0 ↦ primSysV Fc ks m η (prdeC Fc ks lv m) dg n A0 q hh G0) r
      (nkPC Fc ks m Pp) Tc Ti
      (nkRest Fc ks m (nkFlR m fp D) (nkTau Fc ks m Pp.length (nkFlR m fp D) s)) [] = some o1) :
    HasElementaryIntegral (T.evθ m h1 θ Nu / T.evθ m h1 θ De) ↔
      o1.isSome = true ∧
        HasElementaryIntegral (T.ev (m + 1) (nkTau Fc ks m Pp.length (nkFlR m fp D) s)) := by
  rw [(T.nkR_eq m h1 Pp Nu De V fp D k U s hchk θ hθ).2]
  simp only [nkRChk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hsh, -⟩, -⟩, hsq⟩, hcert⟩, hs⟩, hl⟩ := hchk
  rw [traceCF_eq] at hs
  have hres : exactTV Fc ks m η (prdeC Fc ks lv m) dg r (nkPC Fc ks m Pp) Tc Ti
      (nkRest Fc ks m (nkFlR m fp D) (nkTau Fc ks m Pp.length (nkFlR m fp D) s)) =
        some o1.isSome := by
    rw [exactTV_eq, ← exactTLSW_isSome, ← exactTLSWF_eq, hex]; rfl
  exact T.nk_iffTVR hmon hdeg m hn hc hk Pp hsh θ hθ hgen s hs fp D hsq k U hcert hl dg r Tc Ti _
    hres

/-- **The antiderivative for the reduced integrand**: `num/den = τ + (∑ Yᵢ θⁱ)′`. -/
theorem nkR_valid (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {η : LC m} (hk : ks m = .prim η)
    (h1 : T.Tr (m + 1)) (Pp : List (GPoly (LC m)))
    (Nu De V : GPoly (LC (m + 1))) (fp : List (GPoly (LC m))) (D : GPoly (LC m)) (k : ℕ)
    (U : List (GPoly (LC m))) (s : List (LC (m + 1)))
    (hchk : nkRChk Fc ks m Pp Nu De V fp D k U s = true) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (dg : List (FRep (LC m))) (r : ℕ → ℤ) (Tc Ti : List (List (LC (m + 1))))
    (wt : List ℚ × List (LC (m + 1)))
    (hex : exactTLSWF Fc ks m η
      (fun n A0 q hh G0 ↦ primSysV Fc ks m η (prdeC Fc ks lv m) dg n A0 q hh G0) r
      (nkPC Fc ks m Pp) Tc Ti
      (nkRest Fc ks m (nkFlR m fp D) (nkTau Fc ks m Pp.length (nkFlR m fp D) s)) [] =
        some (some wt)) :
    T.evθ m h1 θ Nu / T.evθ m h1 θ De =
      T.ev (m + 1) (nkTau Fc ks m Pp.length (nkFlR m fp D) s) +
        (∑ i ∈ Finset.range Pp.length,
          T.ev (m + 1) (wt.2.getD i (MOr Fc ks (m + 1)).zero) * θ ^ i)′ := by
  rw [(T.nkR_eq m h1 Pp Nu De V fp D k U s hchk θ hθ).2]
  simp only [nkRChk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hsh, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hchk
  have hcm : certC Fc ks lv m = true := by
    rw [certX_succ, Bool.and_eq_true] at hc; exact hc.1
  have MSm := T.mspecs hmon hdeg lv m (by omega) hcm
  have hP : T.evθ m h1 θ (nkPC Fc ks m Pp) = 0 := by rw [T.evθ_nkPC]; exact hθ
  have hind : ∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range ((nkPC Fc ks m Pp).length - 1),
      (a j : L) * θ ^ j = 0 → ∀ j < (nkPC Fc ks m Pp).length - 1, a j = 0 := by
    rw [length_nkPC]; exact T.nkCurve_ind m h1 Pp hsh θ hθ
  rw [exactTLSWF_eq] at hex
  have hY := T.exactTLSW_valid m h1 (by omega) hk (h1 m (by omega)) _
    (T.primSpecV (by omega) h1.of_succ hk _ MSm.rde _) _ (nkPC Fc ks m Pp) _ θ hP hind _ _ [] wt hex
  unfold ExW at hY
  rw [length_nkPC] at hY
  simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, sub_zero] at hY
  rw [T.sum_nkRestR m h1 Pp.length (T.nkShape_spec m h1.of_succ Pp hsh).1] at hY
  rw [show (∑ i ∈ Finset.range Pp.length,
      T.ev (m + 1) (wt.2.getD i (MOr Fc ks (m + 1)).zero) * θ ^ i) =
      ∑ i ∈ Finset.range Pp.length, (((T.MPr (m + 1) h1).sem
        (wt.2.getD i (MOr Fc ks (m + 1)).zero) : T.F (m + 1)) : L) * θ ^ i from
    Finset.sum_congr rfl fun i _ ↦ by rw [T.coe_sem_MPr], hY]
  ring

/-- **Every antiderivative returned by `elMWFR` is valid**, in an elementary extension `L` of
`F₀` (the counterpart of `elMW_validE`). -/
theorem elMWFR_validE (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (n : ℕ) (hn : T.n = n) (hc : certC Fc ks lv n = true)
    (hE : IsElementaryExtension (T.F 0) L) :
    ∀ m, m ≤ n → ∀ (q : LC m) (N : ℕ) (w : ADW m), elMWFR Fc ks lv m q N = some (some w) →
      T.ValidW m q w
  | 0, _, q, N, w, h => by
    rw [elMWFR] at h
    obtain ⟨N', hN'⟩ := elMWF_elMW (fun hl q0 ↦ elM_line hmon hdeg hsh T n hc hl q0) 0 q N _ h
    exact T.elMW_validE hmon hdeg hsh n hn hc hE 0 (Nat.zero_le _) q N' w hN'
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
      exact T.validW_congr_succ hev (T.elMW_validE hmon hdeg hsh n hn hc hE (m + 1) hmn _ N w he)
    · rw [hs] at h
      dsimp only at h
      obtain ⟨o, ho, hoe⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨w0, rfl, rfl⟩ := Option.map_eq_some_iff.mp hoe
      exact ⟨c, T.levelOK_congr hev (T.stepMW_levelOK hmon hdeg m (by omega) hc1 _ c lw hs),
        elMWFR_validE hmon hdeg hsh n hn hc hE m (by omega) c N w0 ho⟩

end MTower

end Curves.MT

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ)

/-- `frontNKLogR` once the height `m + 1` of the tower of `E` is known. -/
def nkRCore (m : ℕ) (E : EE) (ps es ds : List EE) (N : ℕ) : Option (Option NKFW) :=
  if !(curveShape Fc && certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1)) then none else
  match ksOf Fc E m with
  | .exp _ => none
  | .prim η =>
    match allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf (ksOf Fc E) (m + 1) e).bind
        (polyOf Fc m (ksOf Fc E))),
      allSomeL (es.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e),
      allSomeL (ds.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) with
    | some Pp, some Nu, some De =>
      let K := ksOf Fc E
      let P := nkPC Fc K m Pp
      let V := invModU (MOr Fc K (m + 1)) P De
      let fD := nkRedR Fc K m P Nu V Pp.length
      let kU := nkResK Fc K m Pp fD.1 fD.2 Pp.length
      let s := traceCodes Fc K m P
      if !(nkRChk Fc K m Pp Nu De V fD.1 fD.2 kU.1 kU.2 s) then none else
      let τ := nkTau Fc K m Pp.length (nkFlR m fD.1 fD.2) s
      let c := nkCandV Fc K m Pp
      match exactTLSWF Fc K m η
          (fun n A0 q hh G0 ↦ primSysV Fc K m η (prdeC Fc K (lvOf Fc E) m) c.2.2.2 n A0 q hh G0)
          c.2.2.1 P c.1 c.2.1 (nkRest Fc K m (nkFlR m fD.1 fD.2) τ) [],
        elMWFR Fc K (lvOf Fc E) (m + 1) τ N with
      | some o1, some o0 => some (match o1, o0 with
        | some wt, some wτ => some (.mk m wτ wt)
        | _, _ => none)
      | _, _ => none
    | _, _, _ => none

/-- **The front end for `∫ (∑ⱼ eⱼ θʲ)/(∑ⱼ dⱼ θʲ)`, `θⁿ + ∑ aᵢ θⁱ = 0`, over a logarithm**:
`some none` = not elementary, `some (some w)` = elementary with the antiderivative. -/
def frontNKLogR (ps es ds : List EE) (N : ℕ) : Option (Option NKFW) :=
  match (nkE ps (es ++ ds)).nodesOf.length with
  | 0 => none
  | m + 1 => nkRCore Fc m (nkE ps (es ++ ds)) ps es ds N

/-- What an answer of `nkRCore` consists of. -/
lemma nkRCore_inv (m : ℕ) (E : EE) (ps es ds : List EE) (N : ℕ) (o : Option NKFW)
    (hb : nkRCore Fc m E ps es ds N = some o) :
    curveShape Fc = true ∧ certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true ∧
    ∃ η, ksOf Fc E m = .prim η ∧ ∃ Pp Nu De,
      allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf (ksOf Fc E) (m + 1) e).bind
        (polyOf Fc m (ksOf Fc E))) = some Pp ∧
      allSomeL (es.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) = some Nu ∧
      allSomeL (ds.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) = some De ∧
      ∃ V fp D k U,
        nkRChk Fc (ksOf Fc E) m Pp Nu De V fp D k U
          (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)) = true ∧
        ∃ o1 o0,
          exactTLSWF Fc (ksOf Fc E) m η
            (fun n A0 q hh G0 ↦ primSysV Fc (ksOf Fc E) m η (prdeC Fc (ksOf Fc E) (lvOf Fc E) m)
              (nkCandV Fc (ksOf Fc E) m Pp).2.2.2 n A0 q hh G0)
            (nkCandV Fc (ksOf Fc E) m Pp).2.2.1 (nkPC Fc (ksOf Fc E) m Pp)
            (nkCandV Fc (ksOf Fc E) m Pp).1 (nkCandV Fc (ksOf Fc E) m Pp).2.1
            (nkRest Fc (ksOf Fc E) m (nkFlR m fp D) (nkTau Fc (ksOf Fc E) m Pp.length
              (nkFlR m fp D) (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)))) [] =
              some o1 ∧
          elMWFR Fc (ksOf Fc E) (lvOf Fc E) (m + 1) (nkTau Fc (ksOf Fc E) m Pp.length
            (nkFlR m fp D) (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))) N =
              some o0 ∧
          o = (match o1, o0 with
            | some wt, some wτ => some (.mk m wτ wt)
            | _, _ => none) := by
  unfold nkRCore at hb
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs
  refine ⟨hsh, hc, ?_⟩
  split at hb
  · cases hb
  rename_i η hkη
  refine ⟨η, hkη, ?_⟩
  split at hb
  swap
  · cases hb
  rename_i Pp Nu De hPp hNu hDe
  refine ⟨Pp, Nu, De, hPp, hNu, hDe, ?_⟩
  dsimp only at hb
  split_ifs at hb with hchk
  refine ⟨_, _, _, _, _, by simpa using hchk, ?_⟩
  split at hb
  swap
  · cases hb
  rename_i o1 o0 hex hτ
  exact ⟨o1, o0, hex, hτ, (Option.some.inj hb).symm⟩

universe u

variable {Fc}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- The values of the compiled coefficients of the curve, the numerator and the denominator. -/
lemma nkR_vals [Fact (Irreducible (toPoly (fKc Fc)))] (m : ℕ) (E : EE) (ps es ds : List EE)
    (T : MTower Fc (ksOf Fc E) Cc L) (hTr : T.Tr (m + 1))
    (Pp : List (GPoly (LC m))) (Nu De : GPoly (LC (m + 1)))
    (hPp : allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf (ksOf Fc E) (m + 1) e).bind
        (polyOf Fc m (ksOf Fc E))) = some Pp)
    (hNu : allSomeL (es.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) = some Nu)
    (hDe : allSomeL (ds.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) = some De) (θ : L) :
    Pp.length = ps.length ∧
    (∀ i < ps.length, T.evP m (Pp.getD i []) = evE Fc T E.nodesOf (ps.getD i (EE.cst 0))) ∧
    T.evθ m hTr θ Nu = ∑ j ∈ Finset.range es.length,
      evE Fc T E.nodesOf (es.getD j (EE.cst 0)) * θ ^ j ∧
    T.evθ m hTr θ De = ∑ j ∈ Finset.range ds.length,
      evE Fc T E.nodesOf (ds.getD j (EE.cst 0)) * θ ^ j := by
  have hTm : T.Tr m := hTr.of_succ
  have hval : ∀ (e : EE) (p : GPoly (LC m)), (comp Fc E.nodesOf (ksOf Fc E)
      (m + 1) e).bind (polyOf Fc m (ksOf Fc E)) = some p →
      T.evP m p = evE Fc T E.nodesOf e := by
    intro e p hep
    obtain ⟨q, hq, hpq⟩ := Option.bind_eq_some_iff.mp hep
    rw [polyOf_spec T m hTm q p hpq, comp_spec Fc T _ (m + 1) hTr e q hq]
  obtain ⟨hPl, hPv⟩ := allSomeL_spec [] _ Pp hPp
  simp only [List.length_map] at hPl
  have hlist : ∀ (l : List EE) (Q : GPoly (LC (m + 1))),
      allSomeL (l.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) = some Q →
      T.evθ m hTr θ Q = ∑ j ∈ Finset.range l.length,
        evE Fc T E.nodesOf (l.getD j (EE.cst 0)) * θ ^ j := by
    intro l Q hQ
    obtain ⟨hQl, hQv⟩ := allSomeL_spec (MOr Fc (ksOf Fc E) (m + 1)).zero _ Q hQ
    simp only [List.length_map] at hQl
    rw [T.evθ_list m hTr θ, hQl]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    have := hQv j (by simpa using hj')
    rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map] at this
    rw [T.coe_sem_MPr, comp_spec Fc T _ (m + 1) hTr _ _ this, List.getD_eq_getElem _ _ hj']
  refine ⟨hPl, fun i hi ↦ ?_, hlist es Nu hNu, hlist ds De hDe⟩
  have := hPv i (by simpa using hi)
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at this
  rw [hval _ _ this, List.getD_eq_getElem _ _ hi]

/-- **Every answer of `nkRCore` is correct.** -/
theorem nkRCore_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es ds : List EE) (N : ℕ)
    (o : Option NKFW) (hb : nkRCore Fc m E ps es ds N = some o)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length, evE Fc T E.nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length, evE Fc T E.nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) ↔
      o.isSome = true := by
  classical
  obtain ⟨hsh, hc, η, hkη, Pp, Nu, De, hPp, hNu, hDe, V, fp, D, k, U, hchk, o1, o0, hex, hτ, rfl⟩ :=
    nkRCore_inv Fc m E ps es ds N o hb
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  obtain ⟨hPl, hPe, hNe, hDe'⟩ := nkR_vals m E ps es ds T hTr Pp Nu De hPp hNu hDe θ
  have hθ' : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0 := by
    rw [hPl, ← hθ]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
  rw [← hNe, ← hDe', T.nkR_iff hmon hdeg m hn hc hkη hTr Pp Nu De V fp D k U _ hchk θ hθ' hgen
    _ _ _ _ o1 hex]
  -- the trace part in the subtower
  obtain ⟨N', hN'⟩ := T.elMWFR_elM hmon hdeg hsh (m + 1) hn hc (m + 1) le_rfl _ N o0 hτ
  obtain ⟨T', hT'n, hT'ev, hT'gen, -⟩ := T.exists_sub (m + 1) (by omega)
  have hmem : ∀ i, T.evP m (Pp.getD i []) ∈ T.F (m + 1) := fun i ↦ T.evP_mem m (T.ev_mem m) _
  have hθi : IsIntegral (T.F (m + 1)) θ := by
    refine ⟨polyF (fun i ↦ (⟨T.evP m (Pp.getD i []), hmem i⟩ : T.F (m + 1))) Pp.length,
      polyF_monic _ _, ?_⟩
    rw [← eval_map, polyF_eval_map]
    exact hθ'
  have halg : Algebra.IsAlgebraic (T.F (m + 1)) L := ⟨fun z ↦ by
    have := IntermediateField.isAlgebraic_adjoin_simple hθi
    exact (IntermediateField.isAlgebraic_iff (x := (⟨z, hgen z⟩ :
      IntermediateField.adjoin (T.F (m + 1)) {θ}))).mp (Algebra.IsAlgebraic.isAlgebraic _)⟩
  set τ := nkTau Fc (ksOf Fc E) m Pp.length (nkFlR m fp D)
    (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)) with hτd
  have h0 : HasElementaryIntegral (T.ev (m + 1) τ) ↔ HasElementaryIntegral (T'.ev (m + 1) τ) := by
    rw [← hasElementaryIntegral_isAlgebraic_iff halg]
    rw [show algebraMap (T.F (m + 1)) L (T'.ev (m + 1) τ) = T.ev (m + 1) τ from
      hT'ev (m + 1) le_rfl τ]
  rw [h0, (elM_sound hmon hdeg hsh T' (m + 1) hT'n hc hT'gen _ N' _ hN').1]
  cases o1 <;> cases o0 <;> simp

/-- **Every antiderivative returned by `nkRCore` is valid**: a valid `elMWFR` witness for the
trace part `τ`, and `num(θ)/den(θ) = τ + (∑ₖ Yₖ θᵏ)′`. -/
theorem nkRCore_valid [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es ds : List EE) (N : ℕ)
    (k' : ℕ) (wτ : ADW (k' + 1)) (wt : List ℚ × List (LC (k' + 1)))
    (hb : nkRCore Fc m E ps es ds N = some (some (.mk k' wτ wt)))
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    ∃ τ : LC (k' + 1), T.ValidW (k' + 1) τ wτ ∧
      (∑ j ∈ Finset.range es.length, evE Fc T E.nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length, evE Fc T E.nodesOf (ds.getD j (EE.cst 0)) * θ ^ j) =
        T.ev (k' + 1) τ + (∑ i ∈ Finset.range ps.length,
          T.ev (k' + 1) (wt.2.getD i (MOr Fc (ksOf Fc E) (k' + 1)).zero) * θ ^ i)′ := by
  classical
  obtain ⟨hsh, hc, η, hkη, Pp, Nu, De, hPp, hNu, hDe, V, fp, D, k, U, hchk, o1, o0, hex, hτ, ho⟩ :=
    nkRCore_inv Fc m E ps es ds N _ hb
  rcases o1 with _ | wt'
  · cases ho
  rcases o0 with _ | wτ'
  · cases ho
  simp only [Option.some.injEq, NKFW.mk.injEq] at ho
  obtain ⟨rfl, hw0, hw1⟩ := ho
  subst hw0
  subst hw1
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (k' + 1) (by omega) hc
  have hTr : T.Tr (k' + 1) := MS.hyp.tr
  obtain ⟨hPl, hPe, hNe, hDe'⟩ := nkR_vals k' E ps es ds T hTr Pp Nu De hPp hNu hDe θ
  have hθ' : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP k' (Pp.getD i []) * θ ^ i = 0 := by
    rw [hPl, ← hθ]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
  have hmem : ∀ i, T.evP k' (Pp.getD i []) ∈ T.F (k' + 1) := fun i ↦ T.evP_mem k' (T.ev_mem k') _
  have hθi : IsIntegral (T.F (k' + 1)) θ := by
    refine ⟨polyF (fun i ↦ (⟨T.evP k' (Pp.getD i []), hmem i⟩ : T.F (k' + 1))) Pp.length,
      polyF_monic _ _, ?_⟩
    rw [← eval_map, polyF_eval_map]
    exact hθ'
  have hE0 := T.isElementary_alg hmon hdeg (k' + 1) hn hc θ hθi hgen 0 (Nat.zero_le _)
  refine ⟨_, T.elMWFR_validE hmon hdeg hsh (k' + 1) hn hc hE0 (k' + 1) le_rfl _ N _ hτ, ?_⟩
  rw [← hNe, ← hDe', ← hPl]
  exact T.nkR_valid hmon hdeg k' hn hc hkη hTr Pp Nu De V fp D k U _ hchk θ hθ' _ _ _ _ _ hex

/-- **Every answer of `frontNKLogR` is correct**: for every realization `T` of the compiled tower
and every root `θ` of `Yⁿ + ∑ aᵢ Yⁱ` generating `L` over it, the integrand
`(∑ⱼ eⱼ θʲ)/(∑ⱼ dⱼ θʲ)` has an elementary integral iff the answer is `some (some _)`. -/
theorem frontNKLogR_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es ds : List EE) (N : ℕ) (o : Option NKFW)
    (hb : frontNKLogR Fc ps es ds N = some o)
    (T : MTower Fc (ksOf Fc (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (es ++ ds)).nodesOf.length) {θ}) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) ↔
      o.isSome = true := by
  unfold frontNKLogR at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps (es ++ ds)).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps (es ++ ds)).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  exact nkRCore_sound hmon hdeg m _ ps es ds N o hb T hn θ hθ hgen

/-- **Every antiderivative returned by `frontNKLogR` is valid.** -/
theorem frontNKLogR_valid [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es ds : List EE) (N : ℕ)
    (k' : ℕ) (wτ : ADW (k' + 1)) (wt : List ℚ × List (LC (k' + 1)))
    (hb : frontNKLogR Fc ps es ds N = some (some (.mk k' wτ wt)))
    (T : MTower Fc (ksOf Fc (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (es ++ ds)).nodesOf.length) {θ}) :
    ∃ τ : LC (k' + 1), T.ValidW (k' + 1) τ wτ ∧
      (∑ j ∈ Finset.range es.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j) =
        T.ev (k' + 1) τ + (∑ i ∈ Finset.range ps.length,
          T.ev (k' + 1) (wt.2.getD i (MOr Fc (ksOf Fc (nkE ps (es ++ ds))) (k' + 1)).zero) *
            θ ^ i)′ := by
  unfold frontNKLogR at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps (es ++ ds)).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps (es ++ ds)).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  obtain rfl : m = k' := by
    obtain ⟨-, -, η, -, Pp, Nu, De, -, -, -, V, fp, D, k, U, -, o1, o0, -, -, ho⟩ :=
      nkRCore_inv Fc m _ ps es ds N _ hb
    rcases o1 with _ | wt'
    · cases ho
    rcases o0 with _ | wτ'
    · cases ho
    simp only [Option.some.injEq, NKFW.mk.injEq] at ho
    exact ho.1.symm
  exact nkRCore_valid hmon hdeg m _ ps es ds N m wτ wt hb T hn θ hθ hgen

/-- **On a line the trace part never blocks**: `nkRCore` answers as soon as the tower is
certified, the coefficients compile, the checks of the reduction pass and the exact part answers
(`elMWFR_isSome_line`; `frontNKLog` had no answer when `elM` had none for the trace part). -/
theorem nkRCore_isSome_line {Fc : BPoly ℚ} (hl : isLine Fc = true) (m : ℕ) (E : EE)
    (ps es ds : List EE) (N : ℕ)
    (hcs : (curveShape Fc && certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1)) = true) (η : LC m)
    (hk : ksOf Fc E m = .prim η) (Pp : List (GPoly (LC m))) (Nu De : GPoly (LC (m + 1)))
    (hPp : allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf (ksOf Fc E) (m + 1) e).bind
        (polyOf Fc m (ksOf Fc E))) = some Pp)
    (hNu : allSomeL (es.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) = some Nu)
    (hDe : allSomeL (ds.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) = some De)
    (hchk : nkRChk Fc (ksOf Fc E) m Pp Nu De
      (invModU (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) De)
      (nkRedR Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp) Nu
        (invModU (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) De) Pp.length).1
      (nkRedR Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp) Nu
        (invModU (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) De) Pp.length).2
      (nkResK Fc (ksOf Fc E) m Pp
        (nkRedR Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp) Nu
          (invModU (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) De) Pp.length).1
        (nkRedR Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp) Nu
          (invModU (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) De) Pp.length).2
        Pp.length).1
      (nkResK Fc (ksOf Fc E) m Pp
        (nkRedR Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp) Nu
          (invModU (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) De) Pp.length).1
        (nkRedR Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp) Nu
          (invModU (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) De) Pp.length).2
        Pp.length).2
      (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)) = true)
    (hex : ∀ f, ∃ o1, exactTLSWF Fc (ksOf Fc E) m η
      (fun n A0 q hh G0 ↦ primSysV Fc (ksOf Fc E) m η (prdeC Fc (ksOf Fc E) (lvOf Fc E) m)
        (nkCandV Fc (ksOf Fc E) m Pp).2.2.2 n A0 q hh G0)
      (nkCandV Fc (ksOf Fc E) m Pp).2.2.1 (nkPC Fc (ksOf Fc E) m Pp)
      (nkCandV Fc (ksOf Fc E) m Pp).1 (nkCandV Fc (ksOf Fc E) m Pp).2.1 f [] = some o1) :
    (nkRCore Fc m E ps es ds N).isSome = true := by
  unfold nkRCore
  rw [if_neg (by rw [hcs]; decide)]
  simp only [hk, hPp, hNu, hDe]
  rw [if_neg (by rw [hchk]; decide)]
  obtain ⟨o1, h1⟩ := hex (nkRest Fc (ksOf Fc E) m (nkFlR m
    (nkRedR Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp) Nu
      (invModU (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) De) Pp.length).1
    (nkRedR Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp) Nu
      (invModU (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) De) Pp.length).2)
    (nkTau Fc (ksOf Fc E) m Pp.length (nkFlR m
      (nkRedR Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp) Nu
        (invModU (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) De) Pp.length).1
      (nkRedR Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp) Nu
        (invModU (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) De) Pp.length).2)
      (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))))
  obtain ⟨o0, h0⟩ := Option.isSome_iff_exists.mp (elMWFR_isSome_line hl (ks := ksOf Fc E)
    (lv := lvOf Fc E) (m + 1) (nkTau Fc (ksOf Fc E) m Pp.length (nkFlR m
      (nkRedR Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp) Nu
        (invModU (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) De) Pp.length).1
      (nkRedR Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp) Nu
        (invModU (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) De) Pp.length).2)
      (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))) N)
  simp only [h1, h0, Option.isSome_some]

/-- **Every answer of `frontNKLogR` over the line of the CLI is correct.** -/
theorem frontNKLineR_sound (ps es ds : List EE) (N : ℕ) (o : Option NKFW)
    (hb : frontNKLogR nkLine ps es ds N = some o)
    (T : MTower nkLine (ksOf nkLine (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (es ++ ds)).nodesOf.length) {θ}) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) ↔
      o.isSome = true :=
  frontNKLogR_sound (lineC_monic _) (lineC_deg _) ps es ds N o hb T hn θ hθ hgen

/-- **Every antiderivative returned by `frontNKLogR` over the line of the CLI is valid.** -/
theorem frontNKLineR_valid (ps es ds : List EE) (N : ℕ)
    (k' : ℕ) (wτ : ADW (k' + 1)) (wt : List ℚ × List (LC (k' + 1)))
    (hb : frontNKLogR nkLine ps es ds N = some (some (.mk k' wτ wt)))
    (T : MTower nkLine (ksOf nkLine (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (es ++ ds)).nodesOf.length) {θ}) :
    ∃ τ : LC (k' + 1), T.ValidW (k' + 1) τ wτ ∧
      (∑ j ∈ Finset.range es.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j) =
        T.ev (k' + 1) τ + (∑ i ∈ Finset.range ps.length,
          T.ev (k' + 1) (wt.2.getD i (MOr nkLine (ksOf nkLine (nkE ps (es ++ ds))) (k' + 1)).zero) *
            θ ^ i)′ :=
  frontNKLogR_valid (lineC_monic _) (lineC_deg _) ps es ds N k' wτ wt hb T hn θ hθ hgen

section Show

variable (Fc : BPoly ℚ)

/-- **The answer of `frontNKLogR` as strings**: the tower, the pieces of the trace part, the
exact part `∑ Yₖ θᵏ`. -/
def frontNKLogRShow (ps es ds : List EE) (N : ℕ) : List String :=
  match frontNKLogR Fc ps es ds N with
  | none => ["no answer"]
  | some none => ["not elementary"]
  | some (some (.mk m wτ wt)) =>
      let E := nkE ps (es ++ ds)
      "elementary; tower:" :: nodesRender E ++
      "antiderivative of the trace part = sum of the pieces:" ::
        ADW.render Fc (ksOf Fc E) N (m + 1) wτ ++
      ["exact part: " ++ joinSum ((List.range ps.length).filterMap fun k ↦
        if (MOr Fc (ksOf Fc E) (m + 1)).isZero
          (wt.2.getD k (MOr Fc (ksOf Fc E) (m + 1)).zero) then none
        else some ("(" ++ showLC Fc (ksOf Fc E) (m + 1)
          (wt.2.getD k (MOr Fc (ksOf Fc E) (m + 1)).zero) ++ ") theta^" ++ toString k))]

/-- **Why `frontNKLogR` has no answer**: the first check that fails (a text; nothing is proved
about it). -/
def frontNKRWhy (ps es ds : List EE) : String :=
  let E := nkE ps (es ++ ds)
  match E.nodesOf.length with
  | 0 => "no logarithm in the curve or in the integrand (an algebraic function of x alone)"
  | m + 1 =>
    let K := ksOf Fc E
    let lv := lvOf Fc E
    if !(curveShape Fc && certC Fc K lv (m + 1)) then
      "the tower of the logarithms and exponentials of the input is not certified (certC: a " ++
        "generator that is not transcendental over the ones before it, or outside the class)"
    else
    match K m with
    | .exp _ =>
      "the top generator of the tower is an exponential: the non-Kummer deciders over an " ++
        "exponential (nk_decidesTEV, nk_decidesTRE) have no front end"
    | .prim _ =>
      match allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf K (m + 1) e).bind (polyOf Fc m K)),
        allSomeL (es.map fun e ↦ comp Fc E.nodesOf K (m + 1) e),
        allSomeL (ds.map fun e ↦ comp Fc E.nodesOf K (m + 1) e) with
      | some Pp, some Nu, some De =>
        let O1 := MOr Fc K (m + 1)
        let P := nkPC Fc K m Pp
        let V := invModU O1 P De
        let fD := nkRedR Fc K m P Nu V Pp.length
        let kU := nkResK Fc K m Pp fD.1 fD.2 Pp.length
        let sD := showLC Fc K (m + 1) (polyCode Fc K m fD.2)
        if !(nkShape Fc K m Pp) then
          "the curve y^n + sum a_i y^i has not the shape of a single place at infinity over " ++
            "the top logarithm t (nkShape: deg_t a_0 = d > 0, gcd(n, d) = 1, " ++
            "n deg_t a_i < d (n - i)); the deciders for several places (nk_decidesTR, " ++
            "nkInfVG) have no front end"
        else if !(zeroModR Fc K m P (GPoly.sub O1 (GPoly.mul O1 De V) [O1.one])) then
          "the denominator of the integrand is not invertible modulo the curve"
        else if !(zeroModR Fc K m P (GPoly.sub O1 (GPoly.mul O1 De (nkFlR m fD.1 fD.2)) Nu)) then
          "the reduction of the integrand modulo the curve was not confirmed"
        else if !(GPoly.squarefreeCheck (MO Fc K m) fD.2) then
          "reduced modulo the curve the integrand is sum_j (b_j(t)/D(t)) y^j with D = " ++ sD ++
            ", not squarefree in the top logarithm t: poles of higher order above its " ++
            "multiple roots, outside the proved class (nk_iffTVR: D squarefree and the " ++
            "residue-free certificate)"
        else if !(resCert Fc K m Pp fD.1 fD.2 kU.1 kU.2) then
          "reduced modulo the curve the integrand is B/D = sum_j (b_j(t)/D(t)) y^j with D = " ++
            sD ++ ", and no residue-free certificate B^k = U D modulo the curve was found " ++
            "(resCert, k <= " ++ toString Pp.length ++ "): B does not vanish at every " ++
            "place above the roots of D, so the integrand has a pole at an unramified place " ++
            "above a root of D (a logarithm with a new argument is possible there), outside " ++
            "the proved class (nk_iffTVR)"
        else if !(traceCF Fc K m P (traceCodes Fc K m P)) then
          "the power sums of the curve were not confirmed (traceC)"
        else
          "the exact part (exactTLSWF on the basis of the shape, nkCandV) has no answer"
      | none, _, _ =>
        "a coefficient of the curve is not a polynomial in the top logarithm of the tower"
      | _, _, _ => "a coefficient of the integrand was not compiled in the tower"

end Show

end Curves.MT.Front
