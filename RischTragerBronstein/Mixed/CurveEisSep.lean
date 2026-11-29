import RischTragerBronstein.Mixed.CurveGeneral
import RischTragerBronstein.Mixed.NKEisGeo
import RischTragerBronstein.Computable.SquarefreePart

/-!
# Geometric irreducibility by Eisenstein's criterion at the roots of a separable factor

`curveChk` certifies geometric irreducibility by Eisenstein's criterion at a rational point
`x = c`, or by a single place at infinity. Here the point may be any root of a separable
polynomial `q ∈ ℚ[x]`: if `q` divides every coefficient `aᵢ` (`i < n`) of the monic
`F = yⁿ + ∑ aᵢ(x) yⁱ` and is coprime to `a₀/q`, then `F` is irreducible over `K̄[x]` for every
algebraically closed `K̄ ⊇ ℚ` (`irreducible_map_of_eis`: Eisenstein at `x − α`, `α` a root of `q`,
simple in `a₀`), hence over `K[x]` for every field `K ⊇ ℚ` (`GeomIrr`). For example
`y² − (x² + 2)`, `y³ + (x² + 1) y + x² + 1`, and `yⁿ − p(x)` for every squarefree `p` (`q = p`).

* `eisSepChk`: the check on codes (the quotients `aᵢ/q` and the Bézout identities
  `s q + t (a₀/q) = 1`, `s₂ q + t₂ q′ = 1` are supplied; `q′ ≠ 0`); `eisSepFind`: the data
  (unverified: the separable part of the gcd of the `aᵢ`, without the roots that are multiple in
  `a₀`).
* **`eisSepChk_spec`**: monic of degree `length − 1`, and `GeomIrr`.
* `algDecideE`, **`algDecideE_spec`**: the decision on such a curve, in the shape of
  `algDecide_spec`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

universe u

/-- The certificate: `q`, the quotients `cs`, and the Bézout coefficients `s, t, s₂, t₂`. -/
abbrev EisSepCert := CPoly ℚ × List (CPoly ℚ) × CPoly ℚ × CPoly ℚ × CPoly ℚ × CPoly ℚ

/-- **The check of Eisenstein's criterion at the roots of a separable factor `q`**, with the
monicity of the curve. -/
def eisSepChk (Fq : BPoly ℚ) (c : EisSepCert) : Bool :=
  let (q, cs, s, t, s₂, t₂) := c
  decide (2 ≤ Fq.length) && decide (Fq.getLast? = some [1]) &&
    (List.range (Fq.length - 1)).all (fun i ↦
      isZero (CPoly.sub (Fq.getD i []) (CPoly.mul q (cs.getD i [])))) &&
    isZero (CPoly.sub (CPoly.add (CPoly.mul s q) (CPoly.mul t (cs.getD 0 []))) [1]) &&
    isZero (CPoly.sub (CPoly.add (CPoly.mul s₂ q) (CPoly.mul t₂ (CPoly.deriv q))) [1]) &&
    !isZero (CPoly.deriv q)

/-- Irreducibility over an algebraic closure descends to every field `K ⊇ ℚ`. -/
theorem geomIrr_of_eisSep (Fq : BPoly ℚ) (hmon : (toB Fq).Monic) (hn : 0 < (toB Fq).natDegree)
    (q : ℚ[X]) (c : ℕ → ℚ[X]) (hc : ∀ i < (toB Fq).natDegree, (toB Fq).coeff i = q * c i)
    (hcop : IsCoprime q (c 0)) (hsep : IsCoprime q (derivative q)) (hdq : derivative q ≠ 0) :
    GeomIrr.{u} Fq := fun K _ _ ↦ by
  set Kb := AlgebraicClosure K
  have h1 := irreducible_map_of_eis (K := Kb) (toB Fq) hmon hn q c hc hcop hsep hdq
  rw [(Subsingleton.elim _ _ : algebraMap ℚ Kb = (algebraMap K Kb).comp (algebraMap ℚ K)),
    ← mapRingHom_comp, ← Polynomial.map_map] at h1
  exact Monic.irreducible_of_irreducible_map (mapRingHom (algebraMap K Kb)) _ (hmon.map _) h1

/-- **`eisSepChk` is correct**: the curve is monic of degree `length − 1` in `y`, and
geometrically irreducible. -/
theorem eisSepChk_spec (Fq : BPoly ℚ) (c : EisSepCert) (h : eisSepChk Fq c = true) :
    (toB Fq).Monic ∧ (toB Fq).natDegree = cvN Fq ∧ GeomIrr.{u} Fq := by
  obtain ⟨q, cs, s, t, s₂, t₂⟩ := c
  simp only [eisSepChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hlen, hlast⟩, hdiv⟩, hb1⟩, hb2⟩, hdq⟩ := h
  have hne : Fq ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdec : Fq = Fq.dropLast ++ [[1]] := by
    have h1 := List.dropLast_append_getLast hne
    have h2 : Fq.getLast hne = [1] := by
      have := List.getLast?_eq_some_getLast hne
      rw [hlast] at this
      exact (Option.some.inj this).symm
    rw [h2] at h1
    exact h1.symm
  have hk : Fq.dropLast.length = Fq.length - 1 := List.length_dropLast
  have hB : toB Fq = X ^ (Fq.length - 1) + toB Fq.dropLast := by
    conv_lhs => rw [hdec]
    rw [toB_append_one, hk, add_comm]
  have hdl : (toB Fq.dropLast).degree < ((Fq.length - 1 : ℕ) : WithBot ℕ) := by
    rw [← hk]; exact degree_toB_lt _
  have hmon : (toB Fq).Monic := by rw [hB]; exact monic_X_pow_add hdl
  have hnat : (toB Fq).natDegree = Fq.length - 1 := by
    rw [hB, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hdl), natDegree_X_pow]
  refine ⟨hmon, hnat, ?_⟩
  refine geomIrr_of_eisSep Fq hmon (by rw [hnat]; omega) (toPoly q) (fun i ↦ toPoly (cs.getD i []))
    (fun i hi ↦ ?_) ⟨toPoly s, toPoly t, ?_⟩ ⟨toPoly s₂, toPoly t₂, ?_⟩ ?_
  · rw [hnat] at hi
    have h0 := (CPoly.isZero_iff _).mp (hdiv i hi)
    rw [toPoly_sub, toPoly_mul, sub_eq_zero] at h0
    rw [coeff_toB, h0]
  · have h0 := (CPoly.isZero_iff _).mp hb1
    simp only [toPoly_sub, toPoly_add, toPoly_mul, sub_eq_zero] at h0
    rw [h0]; simp [toPoly_cons]
  · have h0 := (CPoly.isZero_iff _).mp hb2
    simp only [toPoly_sub, toPoly_add, toPoly_mul, toPoly_deriv, sub_eq_zero] at h0
    rw [h0]; simp [toPoly_cons]
  · intro h0
    have : isZero (CPoly.deriv q) = true := by
      rw [CPoly.isZero_iff, toPoly_deriv]; exact h0
    rw [this] at hdq
    exact absurd hdq (by decide)

/-- The data of the check (unverified): `q` the separable part of the gcd of the `aᵢ`, without
the roots that are multiple in `a₀`; the quotients; the Bézout coefficients. -/
def eisSepFind (Fq : BPoly ℚ) : Option EisSepCert :=
  let n := Fq.length - 1
  let as := Fq.take n
  let g := as.foldl (fun acc a ↦ CPoly.gcd acc a) []
  if (CPoly.trim g).length < 2 then none
  else
    let q0 := CPoly.trim (sqfreePart (CPoly.trim g))
    let a0 := Fq.getD 0 []
    let q := CPoly.trim (CPoly.div q0 (CPoly.gcd q0 (CPoly.div a0 q0)))
    if q.length < 2 then none
    else
      let cs := as.map fun a ↦ CPoly.div a q
      let norm (r : CPoly ℚ × CPoly ℚ × CPoly ℚ) : CPoly ℚ × CPoly ℚ :=
        match CPoly.trim r.1 with
        | [k] => (r.2.1.map (· / k), r.2.2.map (· / k))
        | _ => ([], [])
      let (s, t) := norm (egcd q (cs.getD 0 []))
      let (s₂, t₂) := norm (egcd q (CPoly.deriv q))
      let c : EisSepCert := (q, cs, s, t, s₂, t₂)
      if eisSepChk Fq c then some c else none

/-- **The decision of an expression in `x`, `y` on the curve `F(x, y) = 0`**, when the curve
passes `eisSepChk`. -/
def algDecideE (Fq : BPoly ℚ) (c : EisSepCert) (e : EE) : Option Bool :=
  if h : eisSepChk Fq c = true then
    algTotal Fq (eisSepChk_spec.{0} Fq c h).1 (eisSepChk_spec.{0} Fq c h).2.1
      (hasBase_of_geomIrr Fq (eisSepChk_spec.{0} Fq c h).1 (eisSepChk_spec.{0} Fq c h).2.2) e
  else none

/-- **`algDecideE` is correct**: in every differential field generated over its constants by `x`
and a root `y` of `F(x, ·)`. -/
theorem algDecideE_spec (Fq : BPoly ℚ) (c : EisSepCert) (e : EE) (ans : Bool)
    (h : algDecideE Fq c e = some ans)
    {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (hx : x′ = 1)
    (hy : (((toB Fq).map (mapRingHom (algebraMap ℚ Kc))).map (aeval x).toRingHom).eval y = 0)
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) :
    ans = true ↔ HasElementaryIntegral (evRaw x y e) := by
  unfold algDecideE at h
  split_ifs at h with hchk
  exact algTotal_spec Fq _ _ _ (eisSepChk_spec.{u} Fq c hchk).2.2 e ans h hC hconst x y hx hy
    hgen

end Curves.MT.Front
