import RischTragerBronstein.Mixed.FrontNKR189
import RischTragerBronstein.Mixed.ExpCurve197
import RischTragerBronstein.Rational.IntegrableIn
import RischTragerBronstein.Elementary.Rescale

/-!
# (a210) The derivative reading `f = R(θ) θ′` over a tower: always elementary

For `θⁿ + ∑ aᵢ θⁱ = 0` over a tower (coefficients polynomials in the top generator `t`, an
exponential or a logarithm) and an integrand `f = Nu(θ)/De(θ)`, if `f = R(θ) θ′` with `R ∈ ℚ(Y)`
then `∫ f = ∫ R(u) du` at `u = θ` is elementary: after the change of derivation `(1/θ′) d/dx`
(`hasElementaryIntegral_rescale_iff`) the element `R(θ)` is a rational function of `θ`, of
derivative `1` (`hasElementaryIntegral_rational_in`). This is the shape of survey194 w015
(`−(x² + 2x) eˣ/((y + 1)²(3y² + 2y)) where y³ + y² = x² eˣ`, `R = −1/(u + 1)²`, `∫ = 1/(y + 1)`)
and w019 (`(y eˣ + 1)/(3y² − eˣ) where y³ − y eˣ = x`, `R = 1`, `∫ = y`): curves outside the
classes of the deciders (several places above `t = 0` or `t = ∞`). It only ever answers
"elementary".

* `drvFind` (unverified): `R = −Nu P_Y/(De P^δ)` (`θ′ = −P^δ(θ)/P_Y(θ)`, `P^δ` the coefficientwise
  derivative), reduced by the gcd over the field of codes, made monic, its coefficients read as
  rationals (`ratValC`).
* `drvChk` (the check): `θ′ = dθ(θ)` (`dThetaC`), `Nu · s(θ) ≡ r(θ) · dθ · De` modulo `P`
  (`zeroModR`), `s ≠ 0` (a root of `s` would be algebraic over `ℚ`, of derivative `0`:
  `deriv_eq_zero_of_ratRoot`).
* **`MTower.drv_elem`**: when `drvChk` holds and `θ′ ≠ 0`, `Nu(θ)/De(θ)` has an elementary integral.
* `frontDrv ps es ds` and **`frontDrv_sound`**: the same for the coefficients compiled from
  expressions (`comp`), in every realization of the compiled tower, for every root `θ` of the
  curve with `θ′ ≠ 0` (every root, unless the curve has a constant root: `F(c) = 0` for a
  constant `c` would be an algebraic relation between the generators).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

section Codes

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- A polynomial with rational coefficients as a polynomial in `θ` with constant codes. -/
def qPolyC (m : ℕ) (r : CPoly ℚ) : GPoly (LC (m + 1)) := r.map (mcst Fc ks (m + 1))

/-- **The check of the derivative reading.** -/
def drvChk (m : ℕ) (P Nu De : GPoly (LC (m + 1))) (r s : CPoly ℚ) : Bool :=
  let O1 := MOr Fc ks (m + 1)
  match dThetaC O1 P with
  | none => false
  | some dθ =>
    zeroModR Fc ks m P (GPoly.sub O1 (GPoly.mul O1 Nu (qPolyC Fc ks m s))
      (GPoly.mul O1 (GPoly.mul O1 (qPolyC Fc ks m r) dθ) De)) &&
    !CPoly.isZero s

/-- (unverified) **The proposal** `(r, s)`: `R = r/s = −Nu P_Y/(De P^δ)` reduced, `s` monic. -/
def drvFind (m : ℕ) (P Nu De : GPoly (LC (m + 1))) : Option (CPoly ℚ × CPoly ℚ) := do
  let O1 := MOr Fc ks (m + 1)
  let A := GPoly.smul O1 (O1.neg O1.one) (GPoly.mul O1 Nu (GPoly.derivX O1 P))
  let B := GPoly.mul O1 De (GPoly.mapD O1 P)
  if GPoly.isZero O1 B then none
  let g := (GPoly.egcd O1 A B).1
  let A' := GPoly.trim O1 (GPoly.divMod O1 A g).1
  let B' := GPoly.trim O1 (GPoly.divMod O1 B g).1
  let li := O1.inv (B'.getLastD O1.one)
  let r ← (A'.map (O1.mul li)).mapM (ratValC Fc ks (m + 1))
  let s ← (B'.map (O1.mul li)).mapM (ratValC Fc ks (m + 1))
  pure (r, s)

end Codes

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- A root of a non-zero polynomial with rational coefficients has derivative `0`. -/
lemma deriv_eq_zero_of_ratRoot (θ : L) (s : ℚ[X]) (hs : s ≠ 0) (h : aeval θ s = 0) : θ′ = 0 := by
  have halg : IsAlgebraic ℚ θ := ⟨s, hs, h⟩
  have hint : IsIntegral ℚ θ := halg.isIntegral
  have hsep : (minpoly ℚ θ).Separable := (minpoly.irreducible hint).separable
  have hne := hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)
  have hd := Uni.EC197.deriv_aeval_chain θ (minpoly ℚ θ)
  rw [minpoly.aeval, Derivation.map_zero] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left hne

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- The value of `qPolyC r` at `θ`. -/
lemma evθ_qPolyC (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (r : CPoly ℚ) :
    T.evθ m h1 θ (qPolyC Fc ks m r) = aeval θ (CPoly.toPoly r) := by
  induction r with
  | nil => simp [qPolyC, evθ, GPoly.toPoly_nil]
  | cons a l ih =>
    have e : T.evθ m h1 θ (qPolyC Fc ks m (a :: l)) =
        ((T.MPr (m + 1) h1).sem (mcst Fc ks (m + 1) a) : L) + θ * T.evθ m h1 θ (qPolyC Fc ks m l) := by
      simp [qPolyC, evθ, GPoly.toPoly_cons]
    rw [e, ih, T.sem_mcst_L m h1 a, CPoly.toPoly_cons, map_add, map_mul, aeval_C, aeval_X]
    simp

/-- **The derivative reading**: if `drvChk` holds and `θ′ ≠ 0`, `Nu(θ)/De(θ)` has an elementary
integral. -/
theorem drv_elem (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (P Nu De : GPoly (LC (m + 1)))
    (hP : T.evθ m h1 θ P = 0) (r s : CPoly ℚ)
    (hchk : drvChk Fc ks m P Nu De r s = true) (hθ0 : θ′ ≠ 0) :
    HasElementaryIntegral (T.evθ m h1 θ Nu / T.evθ m h1 θ De) := by
  classical
  unfold drvChk at hchk
  dsimp only at hchk
  split at hchk
  · cases hchk
  rename_i dθ hdθ
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hz, hb⟩ := hchk
  have hθ' : θ′ = T.evθ m h1 θ dθ := T.deriv_θ m h1 θ P hP dθ hdθ
  have e0 := T.zeroModR_sound m h1 θ _ _ hP hz
  rw [evθ_subR, evθ_mulR, evθ_mulR, evθ_mulR, T.evθ_qPolyC, T.evθ_qPolyC, ← hθ',
    sub_eq_zero] at e0
  -- `s(θ) ≠ 0`: a root of `s ≠ 0` would be a constant
  have hsne : CPoly.toPoly s ≠ 0 := by
    intro h0
    rw [← CPoly.isZero_iff] at h0
    rw [h0] at hb
    exact absurd hb (by decide)
  have hs0 : aeval θ (CPoly.toPoly s) ≠ 0 := fun h0 ↦
    hθ0 (deriv_eq_zero_of_ratRoot θ _ hsne h0)
  -- the integrand vanishes when the denominator does
  by_cases hDe : T.evθ m h1 θ De = 0
  · rw [hDe, div_zero]
    have := hasElementaryIntegral_rational_in (R := Cc) (fun c ↦ T.hC c) T.S.x T.hx 0 1
      one_ne_zero 0
    simpa using this
  -- `f = R(θ) θ′`
  have hf : T.evθ m h1 θ Nu / T.evθ m h1 θ De =
      aeval θ (CPoly.toPoly r) / aeval θ (CPoly.toPoly s) * θ′ := by
    field_simp
    linear_combination e0
  rw [hf]
  -- the change of derivation `(1/θ′) d/dx`
  obtain ⟨φ, hφ⟩ : ∃ φ : L, φ = (θ′)⁻¹ := ⟨_, rfl⟩
  have hφ0 : φ ≠ 0 := by rw [hφ]; exact inv_ne_zero hθ0
  set dL : Differential L := inferInstance
  have hd : ∀ w : L, (rescale dL φ).deriv w = φ * w′ := fun w ↦ rfl
  have hDA : @DifferentialAlgebra Cc L _ _ _ _ (rescale dL φ) :=
    @DifferentialAlgebra.mk Cc L _ _ _ _ (rescale dL φ) (fun k ↦ by
      change φ * dL.deriv (algebraMap Cc L k) = algebraMap Cc L (k′)
      rw [show dL.deriv (algebraMap Cc L k) = algebraMap Cc L (k′) from deriv_algebraMap k,
        T.hC k, map_zero, mul_zero])
  have hθ1 : (rescale dL φ).deriv θ = 1 := by rw [hd, hφ, inv_mul_cancel₀ hθ0]
  rw [← hasElementaryIntegral_rescale_iff dL φ _ hφ0]
  have hsC : (CPoly.toPoly s).map (algebraMap ℚ Cc) ≠ 0 := by
    intro h
    rw [Polynomial.map_eq_zero_iff (algebraMap ℚ Cc).injective] at h
    exact hs0 (by rw [h, map_zero])
  have key := @hasElementaryIntegral_rational_in Cc L _ _ _ _ (rescale dL φ) _ hDA
    (fun c ↦ T.hC c) θ hθ1 ((CPoly.toPoly r).map (algebraMap ℚ Cc))
    ((CPoly.toPoly s).map (algebraMap ℚ Cc)) hsC 0
  rw [aeval_map_algebraMap, aeval_map_algebraMap] at key
  have e1 : φ * (aeval θ (CPoly.toPoly r) / aeval θ (CPoly.toPoly s) * θ′) =
      aeval θ (CPoly.toPoly r) / aeval θ (CPoly.toPoly s) := by
    rw [hφ]; field_simp
  rw [e1]
  simpa only [Derivation.map_zero, zero_add] using key

end MTower

namespace Front

open Curves Curves.LT Curves.MT CPoly Sup

variable (Fc : BPoly ℚ)

/-- **The derivative reading of `∫ (∑ eⱼ θʲ)/(∑ dⱼ θʲ)`**, `θⁿ + ∑ aᵢ θⁱ = 0`, over a tower:
`R = r/s` when the check passes. -/
def frontDrv (ps es ds : List EE) : Option (CPoly ℚ × CPoly ℚ) :=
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
      | some (r, s) => if drvChk Fc K m P Nu De r s then some (r, s) else none
      | none => none
    | _, _, _ => none

variable {Fc} {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **`frontDrv` is sound**: in every realization `T` of the compiled tower, for every root `θ`
of `Yⁿ + ∑ aᵢ Yⁱ` with `θ′ ≠ 0`, the integrand has an elementary integral. -/
theorem frontDrv_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es ds : List EE) (rs : CPoly ℚ × CPoly ℚ)
    (hb : frontDrv Fc ps es ds = some rs)
    (T : MTower Fc (ksOf Fc (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hθ0 : θ′ ≠ 0) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) := by
  classical
  unfold frontDrv at hb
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
      obtain ⟨hPl, hPe, hNe, hDe'⟩ := nkR_vals m (nkE ps (es ++ ds)) ps es ds T hTr Pp Nu De hPp hNu hDe θ
      have hθ' : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i =
          0 := by
        rw [hPl, ← hθ]
        congr 1
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
      have hP : T.evθ m hTr θ (nkPC Fc (ksOf Fc (nkE ps (es ++ ds))) m Pp) = 0 := by
        rw [T.evθ_nkPC]; exact hθ'
      rw [← hNe, ← hDe']
      exact T.drv_elem m hTr θ _ Nu De hP r s hchk hθ0
    · cases hb
  · cases hb

/-- `frontDrv` over the line of the command line (`nkLine`). -/
theorem frontDrvLine_sound (ps es ds : List EE) (rs : CPoly ℚ × CPoly ℚ)
    (hb : frontDrv nkLine ps es ds = some rs)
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
  frontDrv_sound (lineC_monic _) (lineC_deg _) ps es ds rs hb T hn θ hθ hθ0

end Front

end Curves.MT
