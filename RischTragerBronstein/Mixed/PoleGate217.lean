import RischTragerBronstein.Mixed.UnifiedPseudoEll
import RischTragerBronstein.Mixed.UnifiedHypLog

/-!
# (a217) Two candidate generators that do not search where there is nothing to find

`1/((x² − 2x + 3)^(21/2) (2x² + x + 1)^10)` spent 4.3 of its 5.8 s in two *failing* candidate
searches of the reference chain:

* `PS.pseudoCand` (the pseudo-elliptic candidate) looks for the rational poles of the components
  by `CPoly.ratRootsF` on the *expanded* denominator: every divisor of its constant and leading
  coefficients (`3²¹`, `2¹⁰`, …) evaluated on a polynomial of degree 62. `PS.pseudoCandF`,
  `PS.pseudoDataF`: the same candidates tested on the *squarefree part* (`PS.polePtsF`; the
  same points in the same order), the rest of the generator verbatim (`PS.findPF`).
* `HL.hypLogCand` (the logarithmic candidate on `y² = p`) factors the denominator `M` over `ℚ`
  (`Kron.factorQ` on the expanded power) and then refuses a factor prime to `p` whose square
  divides `M`. `HL.hypLogCandF`: that refusal read from `gcd(M, M′)` first.

Both generators are untrusted: their candidates are checked as the certificate `antiR`
(`rawSoundN_antiCN`, for every generator), so nothing is to be proved about the gates;
`Uni.uDecideHLF_spec`, `Uni.uDecideNegF_spec` are `uDecideHL_spec`, `uDecideNeg_spec` for the
gated generator, and `Uni.uDecidePC_spec` holds for every generator.
-/

open Polynomial Differential IntermediateField

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

/-- The squarefree part `d / gcd(d, d′)` of a polynomial (untrusted use). -/
def sqfPart217 (d : CPoly ℚ) : CPoly ℚ :=
  let d := trim d
  let g := KS.qgcd d (trim (CPoly.deriv d))
  if (trim g).length ≤ 1 then d else KS.qdiv d g

/-- The factors common with `sp` removed from `h` (at most `k` times). -/
def stripBy217 (sp : CPoly ℚ) : ℕ → CPoly ℚ → CPoly ℚ
  | 0, h => h
  | k + 1, h =>
    let g := KS.qgcd h sp
    if (trim g).length ≤ 1 then h else stripBy217 sp k (KS.qdiv h g)

namespace PS

/-- `polePts` with the rational roots of a denominator read on its squarefree part: the
candidates of `CPoly.ratRootsQ` on the denominator itself (the same list, in the same order),
each tested on the squarefree part. -/
def polePtsF (n : ℕ) (B : CPoly ℚ) (v : KS.RVec) : List (ℚ × List ℚ) :=
  let dens := ((List.range n).drop 1).map fun j ↦ (KS.rvGet v j).den
  let rts := (dens.flatMap fun (d : CPoly ℚ) ↦
    if (trim d).length ≤ 1 then []
    else
      let S := sqfPart217 d
      ((CPoly.ratRootsQ (trim d)).filter fun q ↦ CPoly.evalQ S q == 0).dedup).dedup
  (rts.map fun (α : ℚ) ↦ (α, branches n (Kron.evalC B α))).filter fun (ab : ℚ × List ℚ) ↦
    !ab.2.isEmpty

/-- **The search for `p`** (`findP` with `polePtsF`; the rest verbatim): degrees
`d ≤ ⌈deg B / n⌉ + 1`, the orders of `N` at the poles (and at infinity when `n d = deg B`),
the Hermite system solved over `ℚ`; the first `p` whose moments are constant. Untrusted. -/
def findPF (n : ℕ) (B : CPoly ℚ) (v : KS.RVec) : Option (CPoly ℚ × List ℚ) :=
  let B := trim B
  let D := B.length - 1
  let pts := (polePtsF n B v).take 4
  if pts.isEmpty then none else
  let dmax := (D + n - 1) / n + 1
  -- the branches at infinity (`n d = deg B`, the leading coefficient an `n`-th power)
  let binf : List ℚ := branches n (lead B)
  let revB : CPoly ℚ := B.reverse
  (List.range (dmax + 1)).findSome? fun d ↦
    let top := max D (n * d)
    -- `(orders at infinity, total of the finite orders)`
    let infOpts : List ℕ :=
      if n * d = D ∧ !binf.isEmpty then (List.range (D + 1)) else [0]
    infOpts.findSome? fun kinf ↦
      if top < kinf + pts.length then none else
      let K := top - kinf
      if K > 12 then none else
      (comps pts.length K).findSome? fun ks ↦
        -- the branch choices: the first point fixed when `n` is even and there is no infinity
        let brs : List (List ℚ) :=
          (pts.zipIdx.map fun (ab : (ℚ × List ℚ) × ℕ) ↦
            if ab.2 = 0 ∧ kinf = 0 then ab.1.2.take 1 else ab.1.2) ++
          (if kinf = 0 then [] else [if n % 2 = 0 then binf.take 1 else binf])
        (choices brs).findSome? fun ch ↦
          let rowsF := (List.zip pts (List.zip ks ch)).flatMap
            fun (t : (ℚ × List ℚ) × ℕ × ℚ) ↦
              let α := t.1.1
              let k := t.2.1
              let β := t.2.2
              rowsAt d α (rootSeries n (taylorAt B α) β k) k
          let rowsI := if kinf = 0 then [] else
            rowsInf d (rootSeries n (revB.take (kinf + 1)) (ch.getLastD 0) kinf) kinf
          match KX.solveLin (d + 1) (rowsF ++ rowsI) with
          | none => none
          | some cs =>
            let p := trim cs
            if p.isEmpty then none else
            (moments n B p v).map fun ms ↦ (p, ms)

/-- **The candidate**: `R₀` integrated as a rational function, and

`∑_{aⁿ = 1} R(a)/(n a^{n−1}) log(y/p − a)` with `R(a) = ∑_k m_k a^{n−1−k}`. Untrusted. -/
def pseudoCandF (n : ℕ) (B : CPoly ℚ) (t : EE) : Option KAntiR := do
  if n < 2 ∨ n > 6 then none
  if (trim B).length > 9 then none
  let v ← KS.PE.canon n B (KS.eeToPE n B t)
  if (v.drop 1).all KS.RF.isZ then none
  let (p, ms) ← findPF n B v
  let R0 := KS.rvGet v 0
  let c0 : KAntiR := if R0.isZ then ⟨EE.cst 0, [], []⟩ else KX.ratCandL R0.num R0.den
  -- `R(a)`: the coefficient of `a^{n−1−k}` is `m_k`
  let Ra : CPoly ℚ := trim ((List.range n).map fun i ↦ if i + 1 < n then ms.getD (n - 2 - i) 0
    else 0)
  let P : CPoly ℚ := (-1 : ℚ) :: (List.replicate (n - 1) 0 ++ [1])
  let U : EE := EE.mul EE.y (EE.inv (polyE p))
  pure ⟨c0.v, c0.logs, c0.rs ++ [(Ra, P, U)]⟩

/-- (`pseudoData` with `findPF`.) The data `(p, [m₁, …, m_{n−1}])` of the candidate (for the
display of the real form). -/
def pseudoDataF (n : ℕ) (B : CPoly ℚ) (t : EE) : Option (CPoly ℚ × List ℚ) := do
  if n < 2 ∨ n > 6 then none
  if (trim B).length > 9 then none
  let v ← KS.PE.canon n B (KS.eeToPE n B t)
  if (v.drop 1).all KS.RF.isZ then none
  findPF n B v

end PS

namespace HL

/-- The denominator `M` of the `y`-part has a factor prime to `sp` whose square divides it
(read from `gcd(M, M′)`): `placesOf` then answers `none`. -/
def repPole (sp : CPoly ℚ) (t : EE) : Bool :=
  match KS.PE.canon 2 sp (KS.eeToPE 2 sp t) with
  | none => false
  | some v =>
    let R1 := KS.rvGet v 1
    if R1.isZ then false
    else
      let N0 := trim (CPoly.mul R1.num sp)
      let g := KS.qgcd N0 R1.den
      let M := trim (KS.qdiv R1.den g)
      let h := KS.qgcd M (trim (CPoly.deriv M))
      1 < (trim (stripBy217 sp (trim h).length (trim h))).length

/-- **`hypLogCand` behind the gate `repPole`** (untrusted, as `hypLogCand` is). -/
def hypLogCandF (sp : CPoly ℚ) (t : EE) : Option KAntiR :=
  if repPole sp t then none else hypLogCand sp t

end HL

/-- **The decision by the gated logarithmic candidate** (`hypLogRN` with `HL.hypLogCandF`). -/
def hypLogRNF : ℕ → CPoly ℚ → EE → Option Bool :=
  antiCN fun n p t ↦ if n = 2 then HL.hypLogCandF (trim p) t else none

universe u

/-- **`hypLogRNF` is sound** (`rawSoundN_antiCN`: whatever the generator). -/
theorem rawSoundN_hypLogRNF : RawSoundN.{u} hypLogRNF := rawSoundN_antiCN _

end Curves.MT.Front

namespace Uni

open UE Curves Curves.MT Curves.MT.Front CPoly

/-- **`uDecideHL` with the gated generator.** -/
def uDecideHLF (e : UE) : Option Bool :=
  match uAuto e with
  | some (.single pk _) => pk.run hypLogRNF e
  | _ => none

/-- **`uDecideNeg` with the gated generator.** -/
def uDecideNegF (e : UE) : Option Bool :=
  match uAuto e with
  | some (.single (.rad 2 a) _) =>
    if negLead a then (Prep.rad 2 a).run (negRN hypLogRNF) e else none
  | _ => none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideHLF` is correct.** -/
theorem uDecideHLF_spec (e : UE) (ans : Bool) (h : uDecideHLF e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideHLF at h
  split at h
  · exact Prep.run_spec hypLogRNF rawSoundN_hypLogRNF _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **`uDecideNegF` is correct.** -/
theorem uDecideNegF_spec (e : UE) (ans : Bool) (h : uDecideNegF e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideNegF at h
  split at h
  · split_ifs at h
    exact Prep.run_spec (negRN hypLogRNF) (rawSoundN_negRN hypLogRNF rawSoundN_hypLogRNF) _ e ans
      h hC hconst x ρ hx hR hG
  · cases h

end Uni
