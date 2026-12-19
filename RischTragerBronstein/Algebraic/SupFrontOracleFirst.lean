import RischTragerBronstein.Algebraic.SupMobFrontIota

/-!
# The cyclotomic front ends with the torsion oracle first

`supPtsFrontC` and `supMobFrontA` ask `torsSearch` (a search for a principal divisor, by linear
algebra over the number field) before `torsOracle` (the orders of the reductions modulo two
primes). When the divisor is not torsion the search cannot succeed, and over a field of degree
`6` or more it is long. `supPtsFrontO`, `supMobFrontO` ask the oracle first; the specifications
are the same (`torsOr_spec` is symmetric in its two oracles).
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC

namespace Sup

/-- `supPtsFrontC` with the torsion oracle before the search. -/
def supPtsFrontO (M f : CPoly ℚ) (n : ℕ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) :
    Option Bool :=
  if hM : Kron.irredQ M = true then
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    let TU := (adaptBasis (Kron.degC M) (ptsResidues M f n A D)).getD ([], [])
    letI : QCoords (NF M) := coordsOf M TU.1 TU.2
    match nfZeta M n with
    | some ζ =>
      if 0 < n ∧ isPrimRoot M n ζ = true then
        superFrontPtsK2 (Sup.KerNF.kerNF M) (liftK (K := NF M) f) n ζ
          (torsOr (torsOracleKH (nfRedAt (M := M) (M.map Rat.num)) (Sup.KerNF.kerNF M) (primesBelow B) B
              (liftK (K := NF M) f) n)
            (torsSearchK (redTbl (nfRedAt (M := M) (M.map Rat.num)) redPs) (Sup.KerNF.kerNF M) (liftK (K := NF M) f) n 2))
          (nfRoots M) (nfNth M n) (A.map (liftK (K := NF M))) (liftK (K := NF M) D)
      else none
    | none => none
  else none

/-- `supMobFrontA` with the torsion oracle before the search. -/
def supMobFrontO (M e f : CPoly ℚ) (n : ℕ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) :
    Option Bool :=
  if hM : Kron.irredQ M = true then
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    let TU := (adaptBasis (Kron.degC M) (mobResidues M e f n A D)).getD ([], [])
    letI : QCoords (NF M) := coordsOf M TU.1 TU.2
    match nfZeta M n with
    | some ζ =>
      if 0 < n ∧ isPrimRoot M n ζ = true then
        superFrontMobFK2 (Sup.KerNF.kerNF M) (liftK (K := NF M) f) n ζ
          (fun P ↦ torsOr
            (torsOracleKH (nfRedAt (M := M) (M.map Rat.num)) (Sup.KerNF.kerNF M) (primesBelow B) B P n)
            (torsSearchK (redTbl (nfRedAt (M := M) (M.map Rat.num)) redPs) (Sup.KerNF.kerNF M) P n 2))
          (nfRoots M) (nfNth M n) (NFC.mk M e) (A.map (liftK (K := NF M)))
          (liftK (K := NF M) D)
      else none
    | none => none
  else none

section Spec

open Differential IntermediateField

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Correctness of `supPtsFrontO`**: every answer is correct. -/
theorem supPtsFrontO_specI (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (M f : CPoly ℚ) (n : ℕ) (hy : y ^ n = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (B : ℕ)
    (ι0 : ∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) (ans : Bool)
    (h : supPtsFrontO M f n A D B = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  unfold supPtsFrontO at h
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
      (torsOracleKH_spec (nfRedAt (M := M) (M.map Rat.num)) (Sup.KerNF.kerNF M)
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) (primesBelow B) B hsq hcop)
      (torsSearchK_spec (nfRedAt (M := M) (M.map Rat.num))
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) redPs (Sup.KerNF.kerNF M) _ hn 2)) _ _ _ _ ans h
  rw [hspec]
  have hA : ∀ j, (toPoly ((A.map (liftK (K := NF M))).getD j [])).map ι =
      (toPoly (A.getD j [])).map (algebraMap ℚ Kc) := fun j ↦ by
    rw [show ([] : CPoly (NF M)) = liftK (K := NF M) [] from rfl, List.getD_map, map_liftK_comp]
  simp only [hA, map_liftK_comp]

/-- **Correctness of `supMobFrontO`**: every answer is correct. -/
theorem supMobFrontO_specI (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (M e f : CPoly ℚ) (n : ℕ) (hy : y ^ n = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (B : ℕ)
    (ι0 : ∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) (ans : Bool)
    (h : supMobFrontO M e f n A D B = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  unfold supMobFrontO at h
  split_ifs at h with hM
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  simp only at h
  letI : QCoords (NF M) := coordsOf M
    ((adaptBasis (Kron.degC M) (mobResidues M e f n A D)).getD ([], [])).1
    ((adaptBasis (Kron.degC M) (mobResidues M e f n A D)).getD ([], [])).2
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
  have hspec := superFrontMobFK2_spec (Sup.KerNF.kerNF M) hC x y hx ι (liftK (K := NF M) f) hn hyK
    hgen (isPrimRoot_spec hn hζ) _
    (fun P hsq hcop ↦ torsOr_spec
      (torsOracleKH_spec (nfRedAt (M := M) (M.map Rat.num)) (Sup.KerNF.kerNF M)
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) (primesBelow B) B hsq hcop)
      (torsSearchK_spec (nfRedAt (M := M) (M.map Rat.num))
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) redPs (Sup.KerNF.kerNF M) P hn 2)) _ _
    (NFC.mk M e) _ _ ans h
  rw [hspec]
  have hA : ∀ j, (toPoly ((A.map (liftK (K := NF M))).getD j [])).map ι =
      (toPoly (A.getD j [])).map (algebraMap ℚ Kc) := fun j ↦ by
    rw [show ([] : CPoly (NF M)) = liftK (K := NF M) [] from rfl, List.getD_map, map_liftK_comp]
  simp only [hA, map_liftK_comp]

end Spec

end Sup
