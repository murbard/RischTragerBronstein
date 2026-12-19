import RischTragerBronstein.Algebraic.SupMobFront

/-!
# The number-field front ends, for constants containing the number field

`hypPtsFront_spec`, `hypMobFront_spec`, `supPtsFrontC_spec`, `supMobFrontA_spec` assume the
constant field algebraically closed; the proofs use it only to embed the number field `ℚ[γ]/(M)`
in the constants. Here the embedding is a hypothesis (`…_specI`), so the theorems apply over any
constant field containing a root of `M` — in particular after a *finite* extension of the
constants, which does not change elementary integrability
(`hasElementaryIntegral_elementary_iff`).
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC

namespace Sup

section Spec

open Differential IntermediateField

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Correctness of `hypPtsFront`**: every answer is correct. -/
theorem hypPtsFront_specI (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (M f : CPoly ℚ) (hy : y ^ 2 = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (B : ℕ)
    (ι0 : ∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) (ans : Bool) (h : hypPtsFront M f A D B = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  unfold hypPtsFront at h
  split_ifs at h with hM
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  simp only at h
  letI : QCoords (NF M) := coordsOf M
    ((adaptBasis (Kron.degC M) (ptsResiduesZ M f 2 (-1) (nfSqrt M) A D)).getD ([], [])).1
    ((adaptBasis (Kron.degC M) (ptsResiduesZ M f 2 (-1) (nfSqrt M) A D)).getD ([], [])).2
  let ι : NF M →+* Kc := ι0
  have hyK : y ^ 2 = aeval x ((toPoly (liftK (K := NF M) f)).map ι) := by
    rw [map_liftK_comp]; exact hy
  have hmZ : toPoly M = (toPoly (M.map Rat.num)).map (Int.castRingHom ℚ) :=
    (Kron.polyZ_map M (int_of_irredQ hM)).symm
  have hspec := superFrontPtsK_spec (Sup.KerNF.kerNF M) hC x y hx ι (liftK (K := NF M) f)
    (by norm_num) hyK hgen
    (IsPrimitiveRoot.neg_one 0 (by norm_num)) _
    (fun hsq hcop ↦ torsOr_spec (torsSearchK_spec (nfRedAt (M := M) (M.map Rat.num))
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) redPs (Sup.KerNF.kerNF M) _ (by norm_num) 2)
      (torsOracleKH_spec (nfRedAt (M := M) (M.map Rat.num)) (Sup.KerNF.kerNF M)
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) (primesBelow B) B hsq hcop)) _ _ _ _ ans h
  rw [hspec]
  have hA : ∀ j, (toPoly ((A.map (liftK (K := NF M))).getD j [])).map ι =
      (toPoly (A.getD j [])).map (algebraMap ℚ Kc) := fun j ↦ by
    rw [show ([] : CPoly (NF M)) = liftK (K := NF M) [] from rfl, List.getD_map, map_liftK_comp]
  simp only [hA, map_liftK_comp]

/-- **Correctness of `hypMobFront`**: every answer is correct. -/
theorem hypMobFront_specI (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (M e f : CPoly ℚ) (hy : y ^ 2 = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (B : ℕ)
    (ι0 : ∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) (ans : Bool) (h : hypMobFront M e f A D B = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  unfold hypMobFront at h
  split_ifs at h with hM
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  simp only at h
  letI : QCoords (NF M) := coordsOf M
    ((adaptBasis (Kron.degC M) (mobResiduesZ M e f 2 (-1) (nfSqrt M) A D)).getD ([], [])).1
    ((adaptBasis (Kron.degC M) (mobResiduesZ M e f 2 (-1) (nfSqrt M) A D)).getD ([], [])).2
  let ι : NF M →+* Kc := ι0
  have hyK : y ^ 2 = aeval x ((toPoly (liftK (K := NF M) f)).map ι) := by
    rw [map_liftK_comp]; exact hy
  have hmZ : toPoly M = (toPoly (M.map Rat.num)).map (Int.castRingHom ℚ) :=
    (Kron.polyZ_map M (int_of_irredQ hM)).symm
  have hspec := superFrontMobFK_spec (Sup.KerNF.kerNF M) hC x y hx ι (liftK (K := NF M) f)
    (by norm_num) hyK hgen
    (IsPrimitiveRoot.neg_one 0 (by norm_num)) _
    (fun P hsq hcop ↦ torsOr_spec (torsSearchK_spec (nfRedAt (M := M) (M.map Rat.num))
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) redPs (Sup.KerNF.kerNF M) P (by norm_num) 2)
      (torsOracleKH_spec (nfRedAt (M := M) (M.map Rat.num)) (Sup.KerNF.kerNF M)
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) (primesBelow B) B hsq hcop)) _ _ (NFC.mk M e) _ _ ans h
  rw [hspec]
  have hA : ∀ j, (toPoly ((A.map (liftK (K := NF M))).getD j [])).map ι =
      (toPoly (A.getD j [])).map (algebraMap ℚ Kc) := fun j ↦ by
    rw [show ([] : CPoly (NF M)) = liftK (K := NF M) [] from rfl, List.getD_map, map_liftK_comp]
  simp only [hA, map_liftK_comp]

/-- **Correctness of `supPtsFrontC`**: every answer is correct. -/
theorem supPtsFrontC_specI (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (M f : CPoly ℚ) (n : ℕ) (hy : y ^ n = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (B : ℕ)
    (ι0 : ∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) (ans : Bool) (h : supPtsFrontC M f n A D B = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  unfold supPtsFrontC at h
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
  have hspec := superFrontPtsK_spec (Sup.KerNF.kerNF M) hC x y hx ι (liftK (K := NF M) f) hn hyK
    hgen (isPrimRoot_spec hn hζ) _
    (fun hsq hcop ↦ torsOr_spec (torsSearchK_spec (nfRedAt (M := M) (M.map Rat.num))
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) redPs (Sup.KerNF.kerNF M) _ hn 2)
      (torsOracleKH_spec (nfRedAt (M := M) (M.map Rat.num)) (Sup.KerNF.kerNF M)
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) (primesBelow B) B hsq hcop)) _ _ _ _ ans h
  rw [hspec]
  have hA : ∀ j, (toPoly ((A.map (liftK (K := NF M))).getD j [])).map ι =
      (toPoly (A.getD j [])).map (algebraMap ℚ Kc) := fun j ↦ by
    rw [show ([] : CPoly (NF M)) = liftK (K := NF M) [] from rfl, List.getD_map, map_liftK_comp]
  simp only [hA, map_liftK_comp]

/-- **Correctness of `supMobFrontA`**: every answer is correct. -/
theorem supMobFrontA_specI (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (M e f : CPoly ℚ) (n : ℕ) (hy : y ^ n = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (B : ℕ)
    (ι0 : ∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) (ans : Bool) (h : supMobFrontA M e f n A D B = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  unfold supMobFrontA at h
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
  have hspec := superFrontMobFK_spec (Sup.KerNF.kerNF M) hC x y hx ι (liftK (K := NF M) f) hn hyK
    hgen (isPrimRoot_spec hn hζ) _
    (fun P hsq hcop ↦ torsOr_spec (torsSearchK_spec (nfRedAt (M := M) (M.map Rat.num))
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) redPs (Sup.KerNF.kerNF M) P hn 2)
      (torsOracleKH_spec (nfRedAt (M := M) (M.map Rat.num)) (Sup.KerNF.kerNF M)
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) (primesBelow B) B hsq hcop)) _ _
    (NFC.mk M e) _ _ ans h
  rw [hspec]
  have hA : ∀ j, (toPoly ((A.map (liftK (K := NF M))).getD j [])).map ι =
      (toPoly (A.getD j [])).map (algebraMap ℚ Kc) := fun j ↦ by
    rw [show ([] : CPoly (NF M)) = liftK (K := NF M) [] from rfl, List.getD_map, map_liftK_comp]
  simp only [hA, map_liftK_comp]

end Spec

end Sup
