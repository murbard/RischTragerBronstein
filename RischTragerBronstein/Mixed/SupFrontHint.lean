import RischTragerBronstein.Algebraic.SupFrontOracleFirst
import RischTragerBronstein.Mixed.TorsHint

/-!
# The front end with poles at points, with the torsion oracle by proposal

`supPtsFrontH M f n A D B np maxOrd`: `supPtsFrontO` (`SupFrontOracleFirst.lean`) with
`torsOracleH` in place of `torsOracle`: the two primes and the orders of the reduced divisor are
proposed by `Cantor.hint` (the primes below `B` of good reduction, the first `np` where the
order is at most `maxOrd`), for a hyperelliptic curve of odd degree. Same specification
(`supPtsFrontH_specI`, from `superFrontPts_spec` and `torsOracleH_spec`).
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC

namespace Sup

/-- `supPtsFrontO` with the torsion oracle by proposal (`torsOracleH`, `Cantor.hint`). -/
def supPtsFrontH (M f : CPoly ℚ) (n : ℕ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B np maxOrd : ℕ) :
    Option Bool :=
  if hM : Kron.irredQ M = true then
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    let TU := (adaptBasis (Kron.degC M) (ptsResidues M f n A D)).getD ([], [])
    letI : QCoords (NF M) := coordsOf M TU.1 TU.2
    match nfZeta M n with
    | some ζ =>
      if 0 < n ∧ isPrimRoot M n ζ = true then
        superFrontPtsK2 (Sup.KerNF.kerNF M) (liftK (K := NF M) f) n ζ
          (torsOr (torsOracleH (nfRedAt (M := M) (M.map Rat.num))
              (searchCert (liftK (K := NF M) f) n)
              (Cantor.hint (nfRedAt (M := M) (M.map Rat.num))
                (searchCert (liftK (K := NF M) f) n) (primesBelow B) np maxOrd
                (liftK (K := NF M) f) n)
              (liftK (K := NF M) f) n)
            (torsSearch (liftK (K := NF M) f) n 2))
          (nfRoots M) (nfNth M n) (A.map (liftK (K := NF M))) (liftK (K := NF M) D)
      else none
    | none => none
  else none

open Differential IntermediateField

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Correctness of `supPtsFrontH`**: every answer is correct. -/
theorem supPtsFrontH_specI (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (M f : CPoly ℚ) (n : ℕ) (hy : y ^ n = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (B np maxOrd : ℕ)
    (ι0 : ∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) (ans : Bool)
    (h : supPtsFrontH M f n A D B np maxOrd = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  unfold supPtsFrontH at h
  split_ifs at h with hM
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  simp only at h
  letI : QCoords (NF M) := coordsOf M
    ((adaptBasis (Kron.degC M) (ptsResidues M f n A D)).getD ([], [])).1
    ((adaptBasis (Kron.degC M) (ptsResidues M f n A D)).getD ([], [])).2
  split at h
  swap
  · cases h
  split_ifs at h with hz
  obtain ⟨hn, hζ⟩ := hz
  let ι : NF M →+* Kc := ι0
  have hyK : y ^ n = aeval x ((toPoly (liftK (K := NF M) f)).map ι) := by
    rw [map_liftK_comp]; exact hy
  have hmZ : toPoly M = (toPoly (M.map Rat.num)).map (Int.castRingHom ℚ) :=
    (Kron.polyZ_map M (int_of_irredQ hM)).symm
  have hspec := superFrontPtsK2_spec (Sup.KerNF.kerNF M) hC x y hx ι (liftK (K := NF M) f) hn hyK
    hgen (isPrimRoot_spec hn hζ) _
    (fun hsq hcop ↦ torsOr_spec
      (torsOracleH_spec (nfRedAt (M := M) (M.map Rat.num)) _
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) _ hsq hcop)
      (torsSearch_spec _ hn 2)) _ _ _ _ ans h
  rw [hspec]
  have hA : ∀ j, (toPoly ((A.map (liftK (K := NF M))).getD j [])).map ι =
      (toPoly (A.getD j [])).map (algebraMap ℚ Kc) := fun j ↦ by
    rw [show ([] : CPoly (NF M)) = liftK (K := NF M) [] from rfl, List.getD_map, map_liftK_comp]
  simp only [hA, map_liftK_comp]

end Sup
