import RischTragerBronstein.Mixed.UnifiedKumExact
import RischTragerBronstein.Mixed.KumConic
import RischTragerBronstein.Algebraic.HypLogSearch
import RischTragerBronstein.Elementary.AlgDeriv

/-!
# Logarithmic parts on `y² = p(x)` at rational places, and the rescaling `y ↦ i y`

**The candidate** (`HL.hypLogCand`, untrusted). For an expression `t` on `y² = p(x)` with
canonical form `R₀ + R₁ y`, write `R₁ y dx = (N/M) dx / y`. Its residues sit at the places over
the roots of `M` that are not branch points, and at the two points at infinity when `deg p` is
even (`∞±`, `y ∼ ±ℓ x^{g+1}`, `ℓ² = lc p`). When every such residue is rational (the place over
an irreducible factor `f` of `M`, simple, with `y ≡ g(x) mod f`, or `∞±` with `ℓ` rational), the
divisor `δ = ∑ (rᵢ/ρ) Pᵢ` is a ℤ-divisor (`ρ` the rational gcd of the residues). For
`m = 1, 2, …` the search solves the linear system over `ℚ` for `f = (U + V y)/W` with
`div f ≥ m δ` (`U + V y` vanishing at the places of `δ` to the right orders, modulo
`fᵢ^{2|m nᵢ|}` with a square root of `p` lifted by Newton's iteration, and with the right orders
at `∞±` read on the Laurent series of `y`); a solution exists exactly when `m δ` is principal.
Then `ρ/(2m) · (log(U + V y) − log(U − V y))` has the residues of the integrand (`σ: y ↦ −y` sends
`δ` to `−δ`), and the rest is an exact derivative `f₁ y` (`KX.solveDE`) plus the rational part
(`KX.ratCandL`). Nothing is trusted: the candidate is run as the certificate `KumCert.antiR`
(`hypLogRN`, sound by `rawSoundN_cert`). It answers *elementary* only; all the arithmetic is over
`ℚ`, where the number-field front ends compute over the field of a root of `p` (degree 6 for
genus 2: seconds to minutes).

**The rescaling** (`negRN`, `rawSoundN_negRN`). For `y² = p(x)`, `w = i y` satisfies
`w² = −p(x)`; the field `E(i)` is a finite extension of `E` (elementary integrability unchanged,
`hasElementaryIntegral_elementary_iff`), `∫ R₀` is elementary (`hasElementaryIntegral_rational_in`)
and `∫ R₁ y` is elementary iff `∫ R₁ w = i ∫ R₁ y` is. So any sound decision `R` on the curve
`w² = −p` for `R₁ w` is a decision for `R₀ + R₁ y` on `y² = p`. When `p` is negative on `ℝ`
(`−x⁴ − 2x³ − 3x² − 4x − 3`), the residues of `R₁ y` are in `ℚ(i)` and those of `R₁ w` in `ℚ`:
the integrals of arctangent type (`∫ (−5x² − 6x − 3)/((2x + 1)√p)`) become logarithmic ones over
`ℚ`.

`Uni.uDecideHL`, `Uni.uDecideNeg` with `Uni.uDecideHL_spec`, `Uni.uDecideNeg_spec`: the two on
the unified expressions (one square root of a polynomial), through `Prep.run_spec`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

namespace HL

/-! ### The candidate (untrusted) -/

/-- The monic associate. -/
def monicQ (f : CPoly ℚ) : CPoly ℚ := let f := trim f; CPoly.smul (lead f)⁻¹ f

/-- Truncated product of power series (coefficient lists). -/
def serMul (a b : List ℚ) (N : ℕ) : List ℚ :=
  (List.range N).map fun k ↦ ((List.range (k + 1)).map fun i ↦ a.getD i 0 * b.getD (k - i) 0).sum

/-- Truncated inverse of a power series with nonzero constant term. -/
def serInv (a : List ℚ) (N : ℕ) : List ℚ :=
  let a0 := a.getD 0 0
  (List.range N).foldl (fun r k ↦
    if k = 0 then [1 / a0]
    else r ++ [-((List.range k).map fun j ↦ a.getD (k - j) 0 * r.getD j 0).sum / a0]) []

/-- Truncated square root of a power series with constant term `1`. -/
def serSqrt1 (a : List ℚ) (N : ℕ) : List ℚ :=
  (List.range N).foldl (fun r k ↦
    if k = 0 then [1]
    else r ++ [(a.getD k 0 -
      ((List.range (k - 1)).map fun i ↦ r.getD (i + 1) 0 * r.getD (k - 1 - i) 0).sum) / 2]) []

/-- A finite place with a residue: an irreducible monic factor `f` of the denominator, `y ≡ gy`
modulo `f` at the place, the residue `z`. -/
structure Place where
  f : CPoly ℚ
  gy : CPoly ℚ
  z : ℚ

/-- The finite places of `(N/M) dx / y` with nonzero residue: the factors of `M` that are not
branch points must be simple with a rational residue (`none` otherwise). -/
def placesOf (sp N M : CPoly ℚ) : Option (List Place) :=
  let fs := (((Kron.factorQ (Kron.degC M + 1) M).filter fun f ↦ 1 < (trim f).length).map
    monicQ).dedup
  fs.foldr (fun f acc ↦ acc.bind fun ps ↦
    if 1 < (trim (egcd f sp).1).length then some ps
    else if isZero (divMod M (CPoly.mul f f)).2 then none
    else
      let Md := (divMod (CPoly.deriv M) f).2
      let w2 := trim (divMod (CPoly.mul (CPoly.mul N N)
        (EllAlgo.modInv (CPoly.mul (CPoly.mul Md Md) sp) f)) f).2
      match w2 with
      | [c0] =>
        match KS.qsqrt? c0 with
        | some z =>
          if z = 0 then none
          else some (⟨f, (divMod (CPoly.mul N (EllAlgo.modInv (CPoly.smul z Md) f)) f).2, z⟩ :: ps)
        | none => none
      | _ => none) (some [])

/-- The coefficients of `p(1/u) u^{deg p} / lc p` (constant term `1`). -/
def revNorm (sp : CPoly ℚ) : List ℚ := (trim sp).reverse.map (· / lead (trim sp))

/-- The residue at `∞₊` (`y ∼ ℓ x^{g+1}`) and `ℓ`, for an even degree; `(0, 0)` without one;
`none` when `ℓ` is irrational. -/
def resInf (sp N M : CPoly ℚ) : Option (ℚ × ℚ) :=
  let d := KX.degT sp
  if d % 2 = 1 then some (0, 0) else
  let genus := (d - 1) / 2
  if KX.degT N < KX.degT M + genus then some (0, 0) else
  match KS.qsqrt? (lead (trim sp)) with
  | none => none
  | some ℓ =>
    let K := KX.degT N - KX.degT M - genus + 1
    let S := serSqrt1 (revNorm sp) K
    let ser := serMul (trim N).reverse (serInv (serMul (trim M).reverse S K) K) K
    some (-(ser.getD (K - 1) 0) / ℓ, ℓ)

/-- `a(x + c)`. -/
def shiftQ (a : CPoly ℚ) (c : ℚ) : CPoly ℚ :=
  a.foldr (fun co acc ↦ CPoly.add [co] (CPoly.mul acc [c, 1])) []

/-- The rational gcd of a list of rationals. -/
def ratGcd (rs : List ℚ) : ℚ :=
  let L := rs.foldr (fun r acc ↦ Nat.lcm r.den acc) 1
  let G := rs.foldr (fun r acc ↦ Nat.gcd (r * (L : ℚ)).num.natAbs acc) 0
  (G : ℚ) / L

/-- `U`, `V` with `div((U + V y)/W) ≥ m δ`, if the linear system has such a solution. -/
def trySys (sp : CPoly ℚ) (pls : List (Place × ℤ)) (ninf : ℤ) (ℓ : ℚ) (m : ℕ) :
    Option (CPoly ℚ × CPoly ℚ) :=
  let d := KX.degT sp
  let gp1 := (d + 1) / 2
  let al := (pls.map fun pn ↦ (pn.1, (m : ℤ) * pn.2)).filter fun pa ↦ pa.2 ≠ 0
  let b := ((m : ℤ) * ninf).natAbs
  let w : ℕ := (al.map fun pa ↦ pa.2.natAbs * KX.degT pa.1.f).sum
  let Kd : ℕ := if d % 2 = 0 then w + b else w
  if Kd < gp1 ∨ 90 < 2 * Kd + 2 then none else
  let nU := Kd + 1
  let nV := Kd + 1 - gp1
  -- per place: a rational place `c` with the Taylor series of `y` at `c` (`inl`), or the
  -- modulus `fᵏ` with a square root of `p` modulo it (`inr`, Newton's iteration)
  let mods : List ((ℚ × List ℚ × ℕ) ⊕ (CPoly ℚ × CPoly ℚ)) := al.map fun pa ↦
    let k := 2 * pa.2.natAbs
    let s : ℚ := if 0 < pa.2 then 1 else -1
    if KX.degT pa.1.f = 1 then
      let c := -(pa.1.f.getD 0 0) / (pa.1.f.getD 1 1)
      let Pc := Kron.evalC sp c
      let ser := serSqrt1 ((shiftQ sp c).map (· / Pc)) k
      .inl (c, ser.map (· * (s * Kron.evalC pa.1.gy c)), k)
    else
      let Um := CPoly.powLog pa.1.f k
      .inr (Um, CPoly.sqrtNewton sp Um (Nat.log 2 k + 3) (divMod (CPoly.smul s pa.1.gy) Um).2)
  let Sx := if b = 0 then [] else serSqrt1 (revNorm sp) (2 * b + 1)
  let sgn : ℚ := if 0 < (m : ℤ) * ninf then ℓ else -ℓ
  let col (isV : Bool) (j : ℕ) : CPoly ℚ :=
    let mono := KX.monoX j
    (mods.flatMap fun md ↦
      match md with
      | .inl (c, Y, k) =>
        let sm := shiftQ mono c
        if isV then serMul sm Y k else (List.range k).map fun i ↦ sm.getD i 0
      | .inr (Um, Y) =>
        let r := (divMod (if isV then CPoly.mul mono Y else mono) Um).2
        (List.range (KX.degT Um)).map fun i ↦ r.getD i 0) ++
    ((List.range (2 * b)).map fun i ↦
      -- the coefficient of `x^J`, `J = w − b + 1 + i`, on the branch where the order is larger
      let J : ℤ := (w : ℤ) - b + 1 + i
      if isV then
        let ix : ℤ := (j : ℤ) + gp1 - J
        if 0 ≤ ix then sgn * Sx.getD ix.toNat 0 else 0
      else if (j : ℤ) = J then 1 else 0)
  let cols := (List.range nU).map (col false) ++ (List.range nV).map (col true)
  match (CPoly.nullBasis cols).find? (fun v ↦ !isZero (trim (v.take nU)) && !isZero (trim (v.drop nU)))
  with
  | some v => some (trim (v.take nU), trim (v.drop nU))
  | none => none

/-- **The antiderivative candidate** for `t` on `y² = sp` with a logarithmic part at rational
places (untrusted). -/
def hypLogCand (sp : CPoly ℚ) (t : EE) : Option KAntiR := do
  let v ← KS.PE.canon 2 sp (KS.eeToPE 2 sp t)
  let R0 := KS.rvGet v 0
  let R1 := KS.rvGet v 1
  if R1.isZ then none
  let N0 := trim (CPoly.mul R1.num sp)
  let g := KS.qgcd N0 R1.den
  let N := trim (KS.qdiv N0 g)
  let M := trim (KS.qdiv R1.den g)
  let pls ← placesOf sp N M
  let ri ← resInf sp N M
  let rs := pls.map (·.z) ++ (if ri.1 = 0 then [] else [ri.1])
  if rs.isEmpty then none
  let ρ := ratGcd rs
  if ρ = 0 then none
  let pn := pls.map fun pl ↦ (pl, (pl.z / ρ).num)
  let ninf := (ri.1 / ρ).num
  let res ← (List.range 12).findSome? fun i ↦
    (trySys sp pn ninf ri.2 (i + 1)).map fun uv ↦ (i + 1, uv)
  let m : ℚ := (res.1 : ℚ)
  let U := res.2.1
  let V := res.2.2
  let Nn := trim (CPoly.sub (CPoly.mul U U) (CPoly.mul sp (CPoly.mul V V)))
  let Snum := trim (CPoly.add (CPoly.smul 2 (CPoly.mul sp
      (CPoly.sub (CPoly.mul U (CPoly.deriv V)) (CPoly.mul (CPoly.deriv U) V))))
    (CPoly.mul (CPoly.mul U V) (CPoly.deriv sp)))
  let dl : KS.RF := KS.RF.mk' (CPoly.smul (ρ / m) Snum) (CPoly.mul (CPoly.smul 2 sp) Nn)
  let f1 ← KX.solveDE 2 1 sp (KS.RF.sub R1 dl)
  let c0 : KAntiR := if R0.isZ then ⟨EE.cst 0, [], []⟩ else KX.ratCandL R0.num R0.den
  -- `log((U + V y)/(U − V y))` as two logarithms (the check inverts each argument in the
  -- function field: `(U ± V y)⁻¹ = (U ∓ V y)/(U² − p V²)` is cheaper than the inverse of the
  -- quotient)
  let argP : EE := EE.add (polyE U) (EE.mul (polyE V) EE.y)
  let argM : EE := EE.sub (polyE U) (EE.mul (polyE V) EE.y)
  pure ⟨EE.add c0.v (KS.rvToEE [KS.RF.zero, f1]),
    c0.logs ++ [(ρ / (2 * m), argP), (-(ρ / (2 * m)), argM)], c0.rs⟩

end HL

/-- **The decision by the logarithmic candidate**: `HL.hypLogCand` run as the certificate
`KumCert.antiR` (answers *elementary* only). -/
def hypLogRN (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if n = 2 then (HL.hypLogCand (trim p) t).bind fun A ↦ certRN (.antiR A) n p t else none

universe u

/-- **`hypLogRN` is sound.** -/
theorem rawSoundN_hypLogRN : RawSoundN.{u} hypLogRN := by
  intro n p t d h
  unfold hypLogRN at h
  split_ifs at h
  obtain ⟨A, -, hA⟩ := Option.bind_eq_some_iff.mp h
  exact rawSoundN_cert (.antiR A) n p t d hA

/-! ### The rescaling `w = i y` -/

/-- The `y`-part `A₁/D · w` of the canonical data, as a tree on the curve `w² = −p`. -/
def negTree (A : List (CPoly ℚ)) (D : CPoly ℚ) : EE :=
  EE.mul (EE.mul (polyE (A.getD 1 [])) (EE.inv (polyE D))) EE.y

/-- **The decision through `w = i y`**: the `y`-part of `t` on `y² = p`, read on `w² = −p` and
decided by `R`. -/
def negRN (R : ℕ → CPoly ℚ → EE → Option Bool) (n : ℕ) (p : CPoly ℚ) (t : EE) :
    Option Bool :=
  if n = 2 ∧ squarefreeCheck p = true ∧ 1 < (trim p).length ∧ t.nf = true then
    match kumData 2 p t with
    | some AD => if isZero AD.2 then none else R 2 (CPoly.neg p) (negTree AD.1 AD.2)
    | none => none
  else none

/-- A ring morphism between `ℚ`-algebras commutes with the evaluation of rational polynomials. -/
lemma map_aeval_rat {F₁ F₂ : Type*} [Field F₁] [Field F₂] [CharZero F₁] [CharZero F₂]
    (φ : F₁ →+* F₂) (z : F₁) (q : ℚ[X]) : φ (aeval z q) = aeval (φ z) q := by
  rw [aeval_def, aeval_def, Polynomial.hom_eval₂,
    Subsingleton.elim (φ.comp (algebraMap ℚ F₁)) (algebraMap ℚ F₂)]

set_option maxHeartbeats 3200000 in
-- the finite extension F(i)
/-- **`negRN R` is sound when `R` is.** -/
theorem rawSoundN_negRN (R : ℕ → CPoly ℚ → EE → Option Bool) (hRS : RawSoundN.{u} R) :
    RawSoundN.{u} (negRN R) := by
  classical
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold negRN at h
  split_ifs at h with hok
  obtain ⟨rfl, hsqc, hlen, hnf⟩ := hok
  split at h
  swap
  · cases h
  next AD hd =>
  split_ifs at h with hD0
  obtain ⟨A, D⟩ := AD
  simp only at hd hD0 h
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  -- the canonical form `a₀/d + a₁/d · y`
  obtain ⟨T, -, hTx, hTy, -⟩ := exists_mtower_of_raw hC hconst x y hx 2 (by norm_num) p hsq hdeg
    hy hgen (ksOf (kumC 2 p) t)
  obtain ⟨-, hval⟩ := kumData_val 2 p t A D hd T
  rw [evE_eq_evRaw T _ t hnf, hTx, hTy] at hval
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one,
    zero_add, aeval_map_algebraMap] at hval
  have hDne : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hD0; exact hD0 rfl
  -- `i` in the algebraic closure
  obtain ⟨i, hi⟩ : ∃ i : AlgebraicClosure F, i ^ 2 = -1 :=
    IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0] at hi
    norm_num at hi
  have hi' : i′ = 0 := by
    have h1 : (i ^ 2)′ = 0 := by rw [hi]; simp
    rw [Derivation.leibniz_pow] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have h3 : ((2 : ℕ) : AlgebraicClosure F) * i ^ (2 - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by norm_num)) (pow_ne_zero _ hi0)
    have h2 : ((2 : ℕ) : AlgebraicClosure F) * i ^ (2 - 1) * i′ = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left h3
  have hMc : DerivClosed (adjoin F ({i} : Set (AlgebraicClosure F))) := by
    have h := (derivClosed_bot (F := F) (K := AlgebraicClosure F)).adjoin_set {i} (by
      intro w hw
      rw [Set.mem_singleton_iff.mp hw, hi']
      exact zero_mem _)
    rwa [bot_sup_eq] at h
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField F (AlgebraicClosure F),
      M = adjoin F ({i} : Set (AlgebraicClosure F)) := ⟨_, rfl⟩
  have hiM : i ∈ M := by rw [hMdef]; exact mem_adjoin_simple_self F i
  rw [← hMdef] at hMc
  letI : Differential M := differentialOfDerivClosed hMc
  haveI : DifferentialAlgebra M (AlgebraicClosure F) := differentialAlgebra_of_derivClosed hMc
  haveI : DifferentialAlgebra F M :=
    ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := AlgebraicClosure F) k)⟩
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  haveI : FiniteDimensional F M := by
    rw [hMdef]
    exact adjoin.finiteDimensional (IsIntegral.of_pow (by norm_num : 0 < 2)
      (by rw [hi]; exact isIntegral_one.neg))
  obtain ⟨iM, hiMdef⟩ : ∃ iM : M, iM = ⟨i, hiM⟩ := ⟨_, rfl⟩
  have hiM2 : iM ^ 2 = -1 := by
    apply (algebraMap M (AlgebraicClosure F)).injective
    rw [hiMdef, map_pow, map_neg, map_one]
    exact hi
  have hiM' : iM′ = 0 := by
    apply (algebraMap M (AlgebraicClosure F)).injective
    rw [map_zero, ← deriv_algebraMap, hiMdef]
    exact hi'
  obtain ⟨φ, hφ⟩ : ∃ φ : F →+* M, φ = algebraMap F M := ⟨_, rfl⟩
  have hφd : ∀ z : F, (φ z)′ = φ (z′) := fun z ↦ by rw [hφ, deriv_algebraMap]
  -- `w = i y`
  obtain ⟨w, hwdef⟩ : ∃ w : M, w = iM * φ y := ⟨_, rfl⟩
  have hyw : φ y = -iM * w := by rw [hwdef]; linear_combination (φ y) * hiM2
  have hC' : ∀ c : constants M, c′ = 0 := fun _ ↦ rfl
  have hconst' : ∀ z : M, z′ = 0 → z ∈ Set.range (algebraMap (constants M) M) :=
    fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
  have hx' : (φ x)′ = 1 := by rw [hφd, hx, map_one]
  have hw2 : w ^ 2 = aeval (φ x) ((toPoly (CPoly.neg p)).map (algebraMap ℚ (constants M))) := by
    rw [aeval_map_algebraMap, toPoly_neg, map_neg, ← map_aeval_rat φ, hwdef, mul_pow, hiM2,
      ← map_pow, hy, aeval_map_algebraMap]
    ring
  -- generation
  have hgen' : ∀ z : M, z ∈ (constants M)⟮φ x⟯⟮w⟯ := by
    obtain ⟨Ts, hTs⟩ : ∃ Ts : Subfield M, Ts = (adjoin (constants M)
        (({φ x} : Set M) ∪ {w})).toSubfield := ⟨_, rfl⟩
    have hcT : ∀ c : M, c′ = 0 → c ∈ Ts := fun c hc ↦ by
      rw [hTs]
      exact (adjoin (constants M) _).algebraMap_mem (⟨c, hc⟩ : constants M)
    have hxT : φ x ∈ Ts := by
      rw [hTs]
      exact subset_adjoin (constants M) _ (Or.inl rfl)
    have hwT : w ∈ Ts := by
      rw [hTs]
      exact subset_adjoin (constants M) _ (Or.inr rfl)
    have hiT : iM ∈ Ts := hcT _ hiM'
    have hyT : φ y ∈ Ts := by
      rw [hyw]
      exact mul_mem (neg_mem hiT) hwT
    have hET : ∀ z : F, φ z ∈ Ts := by
      intro z
      have hz0 : z ∈ adjoin K (({x} : Set F) ∪ {y}) := by
        have := hgen z
        rw [← adjoin_adjoin_left]
        exact this
      have hz : z ∈ Subfield.closure (Set.range (algebraMap K F) ∪ (({x} : Set F) ∪ {y})) := hz0
      have hle : Subfield.closure (Set.range (algebraMap K F) ∪ (({x} : Set F) ∪ {y})) ≤
          Ts.comap φ := by
        rw [Subfield.closure_le]
        rintro v (⟨k, rfl⟩ | hv | hv)
        · exact hcT _ (by rw [hφd, deriv_algebraMap, hC, map_zero, map_zero])
        · rw [Set.mem_singleton_iff.mp hv]; exact hxT
        · rw [Set.mem_singleton_iff.mp hv]; exact hyT
      exact hle hz
    intro z
    have hzA : z ∈ adjoin (constants M) (({φ x} : Set M) ∪ {w}) := by
      obtain ⟨zv, hzv⟩ := z
      have hzM : zv ∈
          Subfield.closure (Set.range (algebraMap F (AlgebraicClosure F)) ∪ {i}) := by
        have h2 : zv ∈ adjoin F ({i} : Set (AlgebraicClosure F)) := by rw [← hMdef]; exact hzv
        exact h2
      have hle : Subfield.closure (Set.range (algebraMap F (AlgebraicClosure F)) ∪ {i}) ≤
          Ts.map (algebraMap M (AlgebraicClosure F)) := by
        rw [Subfield.closure_le]
        rintro v (⟨k, rfl⟩ | hv)
        · exact ⟨φ k, hET k, by rw [hφ]; rfl⟩
        · rw [Set.mem_singleton_iff.mp hv]
          exact ⟨iM, hiT, by rw [hiMdef]; rfl⟩
      obtain ⟨z', hz'T, hz'⟩ := hle hzM
      have hzz : z' = ⟨zv, hzv⟩ := Subtype.ext hz'
      rw [hzz, hTs] at hz'T
      exact hz'T
    rw [← adjoin_adjoin_left] at hzA
    exact hzA
  have key := hRS 2 (CPoly.neg p) (negTree A D) d h hC' hconst' (φ x) w hx' hw2 hgen'
  -- the values
  set a0 := aeval x (toPoly (A.getD 0 [])) with ha0
  set a1 := aeval x (toPoly (A.getD 1 [])) with ha1
  set dd := aeval x (toPoly D) with hdd
  have hneg : evRaw (φ x) w (negTree A D) = φ (a1 / dd) * w := by
    simp only [negTree, evRaw, evRaw_polyE, map_div₀, ha1, hdd, map_aeval_rat]
    rw [div_eq_mul_inv]
  rw [hneg] at key
  -- the rational part
  have hrat : HasElementaryIntegral (φ (a0 / dd)) := by
    have hDm : (toPoly D).map (algebraMap ℚ (constants M)) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ (constants M)).injective).mpr hDne
    have k0 := hasElementaryIntegral_rational_in hC' (φ x) hx'
      ((toPoly (A.getD 0 [])).map (algebraMap ℚ (constants M)))
      ((toPoly D).map (algebraMap ℚ (constants M))) hDm (0 : M)
    rw [map_zero, zero_add, aeval_map_algebraMap, aeval_map_algebraMap] at k0
    rwa [map_div₀, ha0, hdd, map_aeval_rat, map_aeval_rat]
  have hsplit : φ (evRaw x y t) = φ (a0 / dd) + -iM * (φ (a1 / dd) * w) := by
    rw [hval, map_add, map_mul, hyw]
    ring
  have hiM'' : (-iM)′ = 0 := by rw [map_neg, hiM', neg_zero]
  have hscale : HasElementaryIntegral (-iM * (φ (a1 / dd) * w)) ↔
      HasElementaryIntegral (φ (a1 / dd) * w) := by
    constructor
    · intro hh
      have h2 := hh.const_mul iM hiM'
      have h3 : iM * (-iM * (φ (a1 / dd) * w)) = φ (a1 / dd) * w := by
        linear_combination (-(φ (a1 / dd) * w)) * hiM2
      rwa [h3] at h2
    · intro hh
      exact hh.const_mul (-iM) hiM''
  rw [key, ← hscale, ← hasElementaryIntegral_elementary_iff
    (isElementaryExtension_of_finiteDimensional (K := F) (L := M)) (evRaw x y t), ← hφ,
    hsplit]
  constructor
  · intro hh
    exact hrat.add hh
  · intro hh
    have h2 := hh.sub hrat
    rwa [add_sub_cancel_left] at h2

end Curves.MT.Front

/-! ### On the unified expressions -/

namespace Uni

open UE Curves Curves.MT Curves.MT.Front CPoly

/-- **A logarithmic part at rational places on `y² = p(x)`** (the reduction `Prep` that `uAuto`
reads from the expression), the candidate computed by the library and checked (`hypLogRN`).
Answers *elementary* only. -/
def uDecideHL (e : UE) : Option Bool :=
  match uAuto e with
  | some (.single pk _) => pk.run hypLogRN e
  | _ => none

/-- Is the radicand a polynomial with a negative leading coefficient? -/
def negLead (a : UE) : Bool :=
  match polyOf a with
  | some p => decide (lead (trim p) < 0) && decide (3 < (trim p).length)
  | none => false

/-- **The rescaling `w = i y`** for one square root `y` of a polynomial with a negative leading
coefficient: the `y`-part read on `w² = −p` (`negRN`), decided there by the logarithmic
candidate (`hypLogRN`). Answers *elementary* only. -/
def uDecideNeg (e : UE) : Option Bool :=
  match uAuto e with
  | some (.single (.rad 2 a) _) => if negLead a then (Prep.rad 2 a).run (negRN hypLogRN) e else none
  | _ => none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideHL` is correct.** -/
theorem uDecideHL_spec (e : UE) (ans : Bool) (h : uDecideHL e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideHL at h
  split at h
  · exact Prep.run_spec hypLogRN rawSoundN_hypLogRN _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **`uDecideNeg` is correct.** -/
theorem uDecideNeg_spec (e : UE) (ans : Bool) (h : uDecideNeg e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideNeg at h
  split at h
  · split_ifs at h
    exact Prep.run_spec (negRN hypLogRN) (rawSoundN_negRN hypLogRN rawSoundN_hypLogRN) _ e ans
      h hC hconst x ρ hx hR hG
  · cases h

end Uni
