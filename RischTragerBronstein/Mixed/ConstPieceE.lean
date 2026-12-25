import RischTragerBronstein.Mixed.TowerField
import RischTragerBronstein.Mixed.TorsNegProp

/-!
# Constant curves with irrational poles: both answers (a101)

a96's route (`uDecideCN`, `ConstPiece.lean`) answers only *not elementary*: one residue
component certified of infinite order over the subfield of its points. Here the full decision of
the library, `superFrontPts` (`superFront_spec`: every component torsion with a checked principal
multiple, the logarithms built and the exactness test run, or one component of infinite order),
runs over the same field of the poles (`PF.buildField`, degree at most 8, checked by `irredQ`;
the roots and ordinates proposed and checked), with the basis adapted to the residues of a96, and
the torsion oracle over that field: first a principal multiple `N Γ`, `N ≤ 2`, searched
directly (`torsSearch`), then the two primes and orders proposed (`PF.hintT`) and checked
(`torsOracleF`).

* `superLogDecideG` (the logarithm data of each component computed once; `logMT` read it as a
  function, so the witness of a component, a linear system over the field, was computed at each
  of its readings: 26 s → see below), **`superLogDecideG_eq`**, `superFrontFG`,
  `superFrontPtsG`, **`superFrontPtsG_eq`** (equal to `superFrontPts`);
* `supPtsE`, **`supPtsE_spec`** (`superFrontPts_spec`, `torsOr_spec`, `torsSearch_spec`,
  `torsOracleF_spec`);
* `kumSupPtsE`, **`kumSupPtsE_spec`** (`kum_transfer`), `certRNPE`, **`rawSoundN_certPE`**;
* `Uni.uDecideSHE`, **`uDecideSHE_spec`**, `Uni.uDecideQ4E` (a83's cubic model),
  **`uDecideQ4E_spec`**, `Uni.uDecideCE = uDecideE0G (uDecideQ4E orElse uDecideSHE)`,
  **`uDecideCE_spec`**.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField

namespace Sup

/-! ### The logarithms computed once -/

section Once

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

open EllQuad.QCoords

/-- **`superLogDecideF` with the logarithm data computed once per component**: `logMT` reads the
data `NW j` of every component several times (in the multiplier, in the target, in each term of
the sum), and `superLogDecideF` passes it as a function, so the witness of each component (a
linear system over the field) was computed again at every reading. -/
def superLogDecideG {m : ℕ} (f : CPoly F) (n : ℕ) (ζ : F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (B B₁ : BPoly F) (a b : Fin m → F)
    (G : Fin m → BPoly F) : Option Bool :=
  if hn : 0 < n then
    let ts : List (Option (Option ℕ)) :=
      (List.finRange (dim F)).map fun j ↦ torsJ n ζ a b G tors j
    let tj : Fin (dim F) → Option (Option ℕ) := fun j ↦ ts.getD j none
    if (List.finRange (dim F)).any fun j ↦ (tj j).isNone then none
    else if (List.finRange (dim F)).any fun j ↦ tj j == some none then some false
    else
      let ls : List (Option (ℕ × BPoly F)) :=
        (List.finRange (dim F)).map fun j ↦ logJT f n ζ a b G (tj j) j
      let lj : Fin (dim F) → Option (ℕ × BPoly F) := fun j ↦ ls.getD j none
      if (List.finRange (dim F)).all fun j ↦ (lj j).isSome then
        let nw : List (ℕ × BPoly F) := (List.finRange (dim F)).map fun j ↦ (lj j).getD (1, [[1]])
        let NW : Fin (dim F) → ℕ × BPoly F := fun j ↦ nw.getD j (1, [[1]])
        let MT := logMT f n ζ a b G B B₁ NW
        some (exactTest f n hn MT.1 MT.2 (basisN n (f.length - 1) (boundH f n B B₁ G + n))).isSome
      else none
  else none

/-- **`superLogDecideG` is `superLogDecideF`.** -/
theorem superLogDecideG_eq {m : ℕ} (f : CPoly F) (n : ℕ) (ζ : F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (B B₁ : BPoly F) (a b : Fin m → F)
    (G : Fin m → BPoly F) :
    superLogDecideG f n ζ tors B B₁ a b G = superLogDecideF f n ζ tors B B₁ a b G := by
  unfold superLogDecideG superLogDecideF
  simp only [getD_map_finRange]

/-! (a238) `superLogDecideG` asks `torsJ`, whose multiplicities `mqJ` recompute the common
denominator `denJ` (the coordinates of all the residues) at every point and every root of unity.
`superLogDecideGL` computes it once per component (`torsJL`, `mqJL` of a175). -/

/-- `logJT` with the common denominator computed once. -/
def logJTL {m : ℕ} (f : CPoly F) (n : ℕ) (ζ : F) (a b : Fin m → F) (G : Fin m → BPoly F)
    (t : Option (Option ℕ)) (j : Fin (dim F)) : Option (ℕ × BPoly F) :=
  match t with
  | some (some N) =>
    let L := denJ n ζ a b G j
    (witW f n (f.length - 1) (ptA n a) (ptB n ζ b) (mqJL n ζ a b G j L) N).map fun W ↦ (N, W)
  | _ => none

lemma logJTL_eq {m : ℕ} (f : CPoly F) (n : ℕ) (ζ : F) (a b : Fin m → F) (G : Fin m → BPoly F)
    (t : Option (Option ℕ)) (j : Fin (dim F)) :
    logJTL f n ζ a b G t j = logJT f n ζ a b G t j := by
  rcases t with _ | _ | N <;> rfl

/-- **`superLogDecideG` with the common denominator of each component computed once.** -/
def superLogDecideGL {m : ℕ} (f : CPoly F) (n : ℕ) (ζ : F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (B B₁ : BPoly F) (a b : Fin m → F)
    (G : Fin m → BPoly F) : Option Bool :=
  if hn : 0 < n then
    let ts : List (Option (Option ℕ)) :=
      (List.finRange (dim F)).map fun j ↦ torsJL n ζ a b G tors j
    let tj : Fin (dim F) → Option (Option ℕ) := fun j ↦ ts.getD j none
    if (List.finRange (dim F)).any fun j ↦ (tj j).isNone then none
    else if (List.finRange (dim F)).any fun j ↦ tj j == some none then some false
    else
      let ls : List (Option (ℕ × BPoly F)) :=
        (List.finRange (dim F)).map fun j ↦ logJTL f n ζ a b G (tj j) j
      let lj : Fin (dim F) → Option (ℕ × BPoly F) := fun j ↦ ls.getD j none
      if (List.finRange (dim F)).all fun j ↦ (lj j).isSome then
        let nw : List (ℕ × BPoly F) := (List.finRange (dim F)).map fun j ↦ (lj j).getD (1, [[1]])
        let NW : Fin (dim F) → ℕ × BPoly F := fun j ↦ nw.getD j (1, [[1]])
        let MT := logMT f n ζ a b G B B₁ NW
        some (exactTest f n hn MT.1 MT.2 (basisN n (f.length - 1) (boundH f n B B₁ G + n))).isSome
      else none
  else none

theorem superLogDecideGL_eq {m : ℕ} (f : CPoly F) (n : ℕ) (ζ : F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (B B₁ : BPoly F) (a b : Fin m → F)
    (G : Fin m → BPoly F) :
    superLogDecideGL f n ζ tors B B₁ a b G = superLogDecideG f n ζ tors B B₁ a b G := by
  unfold superLogDecideGL superLogDecideG
  simp only [torsJL_eq, logJTL_eq]

@[csimp] theorem superLogDecideG_eq_GL : @superLogDecideG = @superLogDecideGL := by
  funext F _ _ _ _ m f n ζ tors B B₁ a b G
  exact (superLogDecideGL_eq f n ζ tors B B₁ a b G).symm

/-- `superFrontFF` with `superLogDecideG`. -/
def superFrontFG (f : CPoly F) (n : ℕ) (ζ : F) (tors : List (F × F × ℕ) → Option (Option ℕ))
    (A : List (CPoly F)) (D : CPoly F) {m : ℕ} (a b : Fin m → F) : Option Bool :=
  let cd := (List.range (n - 1)).map fun k ↦
    compData f D (nbPartK f D) n (k + 1) (A.getD (k + 1) []) a
  if cd.all Option.isSome then
    let dat := cd.map fun o ↦ o.getD ([], [], [], [])
    let B : BPoly F := [] :: dat.map fun d ↦ d.2.2.1
    let B₁ : BPoly F := [] :: dat.map fun d ↦ d.2.2.2
    let G : Fin m → BPoly F := fun i ↦ [] :: dat.map fun d ↦ [d.2.1.getD i 0]
    superLogDecideG f n ζ tors B B₁ a b G
  else none

theorem superFrontFG_eq (f : CPoly F) (n : ℕ) (ζ : F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (A : List (CPoly F)) (D : CPoly F) {m : ℕ}
    (a b : Fin m → F) : superFrontFG f n ζ tors A D a b = superFrontFF f n ζ tors A D a b := by
  unfold superFrontFG superFrontFF
  simp only [superLogDecideG_eq]

/-- `superFrontPtsF` with `superFrontFG`. -/
def superFrontPtsG (f : CPoly F) (n : ℕ) (ζ : F) (tors : List (F × F × ℕ) → Option (Option ℕ))
    (rootsF : CPoly F → List F) (nthF : F → F) (A : List (CPoly F)) (D : CPoly F) : Option Bool :=
  let as := (rootsF (nbPartK f D)).dedup
  let a : Fin as.length → F := fun i ↦ as.get i
  let bs := as.map fun α ↦ nthF (evalC f α)
  let b : Fin as.length → F := fun i ↦ bs.getD i 0
  if squarefreeCheck f && decide (f.getD (f.length - 1) 0 ≠ 0) && decide (0 < f.length - 1) &&
      decide (Nat.Coprime n (f.length - 1)) && !isZero D &&
      (List.finRange as.length).all (fun i ↦ decide (b i ≠ 0 ∧ b i ^ n = evalC f (a i))) then
    superFrontFG f n ζ tors A D a b
  else none

theorem superFrontPtsG_eq (f : CPoly F) (n : ℕ) (ζ : F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (rootsF : CPoly F → List F) (nthF : F → F)
    (A : List (CPoly F)) (D : CPoly F) :
    superFrontPtsG f n ζ tors rootsF nthF A D = superFrontPts f n ζ tors rootsF nthF A D := by
  rw [← superFrontPtsF_eq]
  unfold superFrontPtsG superFrontPtsF
  simp only [superFrontFG_eq]

end Once

/-- **The full decision over the field of the poles** `ℚ[θ]/(M)` (`y² = f`, `deg f` odd): the
roots `rts` and ordinates `ods` proposed, the coordinates adapted to the residues, the torsion
oracle `torsSearch` (`N ≤ 2`) then `torsOracleF` with the primes of `PF.hintT`. -/
def supPtsE (M f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (rts ods : List (CPoly ℚ))
    (B np maxOrd : ℕ) : Option Bool :=
  if hM : Kron.irredQ M = true then
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    let TU := (adaptBasis (Kron.degC M) (PF.residuesR M f A D rts ods)).getD ([], [])
    letI : QCoords (NF M) := coordsOf M TU.1 TU.2
    -- (a192) first the non-torsion oracle by the group law modulo primes (`Mixed/TorsNeg.lean`):
    -- the search `torsSearch` does not end on a residue divisor of large degree
    superFrontPtsG (liftK (K := NF M) f) 2 (-1)
      (torsOr (torsNegNF M (liftK (K := NF M) f) 2)
        (torsOr (torsSearch (liftK (K := NF M) f) 2 2)
          (torsOracleF (nfRedAt (M := M) (M.map Rat.num)) (searchCert (liftK (K := NF M) f) 2)
            (PF.hintT (nfRedAt (M := M) (M.map Rat.num)) (searchCert (liftK (K := NF M) f) 2)
              (primesBelow B) np maxOrd (liftK (K := NF M) f) 2)
            (liftK (K := NF M) f) 2)))
      (fun _ ↦ rts.map (NFC.mk M)) (PF.nthL M ods) (A.map (liftK (K := NF M)))
      (liftK (K := NF M) D)
  else none

/-! ### (a238) The coordinate system checked once

`coordsOf M T us` is `if coordsChk M T us then … else nfCoords`. The compiler specializes the
functions under `supPtsE` on this instance *term* and evaluates it where a coordinate is read, so
the check (`deg M` sums of products in the field) ran again at every reading of a coordinate
(11 % of the samples under `denJ` on `1/((x + 2)(y + 1))`, `y² = 3x⁴ + 2x² − x + 3`).
`supPtsEF` runs the check once and passes the structure `coordsOfT` built from its proof. -/

/-- The coordinates of the basis `us`, the check `coordsChk` given. -/
def coordsOfT (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] (T : List (List ℚ))
    (us : List (CPoly ℚ)) (h : coordsChk M T us = true) : QCoords (NF M) where
  dim := Kron.degC M
  coord := fun i ↦ ∑ l : Fin (Kron.degC M), ((T.getD i []).getD l 0 : ℚ) • coordNF M l
  bvec := fun i ↦ NFC.mk M (us.getD i [])
  repr := fun z ↦ by
    have hb : ∀ l : Fin (Kron.degC M), NFC.mk M (monomial (l : ℕ) (1 : ℚ)) =
        ∑ i : Fin (Kron.degC M),
          ((((T.getD i []).getD l 0 : ℚ)) : NF M) * NFC.mk M (us.getD i []) := by
      intro l
      have := (List.all_eq_true.mp h) l (List.mem_finRange l)
      exact of_decide_eq_true this
    have h0 := (nfCoords (f := M)).repr z
    change z = ∑ l : Fin (Kron.degC M), ((coordNF M l z : ℚ) : NF M) *
      NFC.mk M (monomial (l : ℕ) (1 : ℚ)) at h0
    conv_lhs => rw [h0]
    simp only [hb, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Rat.cast_sum,
      Rat.cast_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring

lemma coordsOf_eq_T (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] (T : List (List ℚ))
    (us : List (CPoly ℚ)) (h : coordsChk M T us = true) :
    coordsOf M T us = coordsOfT M T us h := by
  unfold coordsOf coordsOfT
  rw [dif_pos h]

lemma coordsOf_eq_nf (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] (T : List (List ℚ))
    (us : List (CPoly ℚ)) (h : ¬ coordsChk M T us = true) :
    coordsOf M T us = nfCoords (f := M) := by
  unfold coordsOf
  rw [dif_neg h]

/-- The body of `supPtsE`, over a coordinate system of the field. -/
def supPtsEQ (M f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (rts ods : List (CPoly ℚ))
    (B np maxOrd : ℕ) [Fact (Irreducible (toPoly M))] [QCoords (NF M)] : Option Bool :=
  superFrontPtsG (liftK (K := NF M) f) 2 (-1)
    (torsOr (torsNegNF M (liftK (K := NF M) f) 2)
      (torsOr (torsSearch (liftK (K := NF M) f) 2 2)
        (torsOracleF (nfRedAt (M := M) (M.map Rat.num)) (searchCert (liftK (K := NF M) f) 2)
          (PF.hintT (nfRedAt (M := M) (M.map Rat.num)) (searchCert (liftK (K := NF M) f) 2)
            (primesBelow B) np maxOrd (liftK (K := NF M) f) 2)
          (liftK (K := NF M) f) 2)))
    (fun _ ↦ rts.map (NFC.mk M)) (PF.nthL M ods) (A.map (liftK (K := NF M)))
    (liftK (K := NF M) D)

/-- `supPtsEQ` in the coordinates `coordsOf M T us`, the check run once. -/
def supPtsEC (M f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (rts ods : List (CPoly ℚ))
    (B np maxOrd : ℕ) [Fact (Irreducible (toPoly M))] (T : List (List ℚ))
    (us : List (CPoly ℚ)) : Option Bool :=
  if hc : coordsChk M T us = true then
    letI : QCoords (NF M) := coordsOfT M T us hc
    supPtsEQ M f A D rts ods B np maxOrd
  else
    letI : QCoords (NF M) := nfCoords (f := M)
    supPtsEQ M f A D rts ods B np maxOrd

lemma supPtsEC_eq (M f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (rts ods : List (CPoly ℚ))
    (B np maxOrd : ℕ) [Fact (Irreducible (toPoly M))] (T : List (List ℚ))
    (us : List (CPoly ℚ)) :
    supPtsEC M f A D rts ods B np maxOrd T us =
      @supPtsEQ M f A D rts ods B np maxOrd _ (coordsOf M T us) := by
  unfold supPtsEC
  split_ifs with hc
  · rw [coordsOf_eq_T M T us hc]
  · rw [coordsOf_eq_nf M T us hc]

/-- **`supPtsE` with the check of the coordinates run once.** -/
def supPtsEF (M f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (rts ods : List (CPoly ℚ))
    (B np maxOrd : ℕ) : Option Bool :=
  if hM : Kron.irredQ M = true then
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    let TU := (adaptBasis (Kron.degC M) (PF.residuesR M f A D rts ods)).getD ([], [])
    supPtsEC M f A D rts ods B np maxOrd TU.1 TU.2
  else none

theorem supPtsEF_eq (M f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (rts ods : List (CPoly ℚ)) (B np maxOrd : ℕ) :
    supPtsEF M f A D rts ods B np maxOrd = supPtsE M f A D rts ods B np maxOrd := by
  unfold supPtsEF supPtsE
  split_ifs with hM
  · simp only [supPtsEC_eq]
    rfl
  · rfl

@[csimp] theorem supPtsE_eq_F : @supPtsE = @supPtsEF := by
  funext M f A D rts ods B np maxOrd
  exact (supPtsEF_eq M f A D rts ods B np maxOrd).symm

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`supPtsE` is correct**: every answer is correct. -/
theorem supPtsE_spec (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (M f : CPoly ℚ) (hy : y ^ 2 = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (rts ods : List (CPoly ℚ)) (B np maxOrd : ℕ)
    (ι0 : ∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) (ans : Bool)
    (h : supPtsE M f A D rts ods B np maxOrd = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  unfold supPtsE at h
  split_ifs at h with hM
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  simp only at h
  letI : QCoords (NF M) := coordsOf M
    ((adaptBasis (Kron.degC M) (PF.residuesR M f A D rts ods)).getD ([], [])).1
    ((adaptBasis (Kron.degC M) (PF.residuesR M f A D rts ods)).getD ([], [])).2
  rw [superFrontPtsG_eq] at h
  let ι : NF M →+* Kc := ι0
  have hyK : y ^ 2 = aeval x ((toPoly (liftK (K := NF M) f)).map ι) := by
    rw [map_liftK_comp]; exact hy
  have hmZ : toPoly M = (toPoly (M.map Rat.num)).map (Int.castRingHom ℚ) :=
    (Kron.polyZ_map M (int_of_irredQ hM)).symm
  have hspec := superFrontPts_spec hC x y hx ι (liftK (K := NF M) f) (by norm_num) hyK hgen
    (IsPrimitiveRoot.neg_one 0 (by norm_num)) _
    (fun hsq hcop ↦ torsOr_spec (torsNegNF_spec M _ 2 hsq hcop)
      (torsOr_spec (torsSearch_spec _ (by norm_num) 2)
        (torsOracleF_spec (nfRedAt (M := M) (M.map Rat.num)) _
          (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) _ hsq hcop))) _ _ _ _ ans h
  have hA : ∀ j, (toPoly ((A.map (liftK (K := NF M))).getD j [])).map ι =
      (toPoly (A.getD j [])).map (algebraMap ℚ Kc) := fun j ↦ by
    rw [show ([] : CPoly (NF M)) = liftK (K := NF M) [] from rfl, List.getD_map, map_liftK_comp]
  simpa only [hA, map_liftK_comp] using hspec

end Sup

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC GenAnti

universe u

/-- **On the curve `y² = p`**: the field of the poles built by `PF.buildField` (degree at most
`cap`), then `supPtsE`; both answers. -/
def kumSupPtsE (p : CPoly ℚ) (e : EE) (cap B np maxOrd : ℕ) : Option Bool :=
  (kumData 2 p e).bind fun AD ↦
    match PF.buildField cap p AD.2 with
    | some (M, rts, ods) => supPtsE M p AD.1 AD.2 rts ods B np maxOrd
    | none => none

theorem kumSupPtsE_spec {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
    [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (p : CPoly ℚ) (e : EE) (cap B np maxOrd : ℕ) (ans : Bool)
    (h : kumSupPtsE p e cap B np maxOrd = some ans)
    (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC 2 p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  simp only at hf
  split at hf
  swap
  · cases hf
  rename_i M rts ods _
  have hM : Irreducible (toPoly M) := by
    unfold supPtsE at hf
    split_ifs at hf with hM
    exact Kron.irredQ_sound M hM
  exact kum_transfer 2 p e A D hd M hM ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      supPtsE_spec hC x y hx M p hy hg A D rts ods B np maxOrd (@ι0) ans hf) T hn hgen

/-- **The raw run** on a square root of odd degree with constant coefficients, both answers. -/
def certRNPE (cap B np maxOrd : ℕ) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (n = 2) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf &&
      decide ((trim p).length % 2 = 0) then
    kumSupPtsE p t cap B np maxOrd
  else none

theorem rawSoundN_certPE (cap B np maxOrd : ℕ) : RawSoundN.{u} (certRNPE cap B np maxOrd) := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNPE at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hn, hsqc⟩, hlen⟩, hnf⟩, -⟩ := hok
  subst hn
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  exact raw_of_tree 2 (by norm_num) p hsq hdeg t hnf d
    (fun T hn' hg' ↦ kumSupPtsE_spec p t cap B np maxOrd d h T hn' hg') hC hconst x y hx hy hgen

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front

/-- **One square root of odd degree with constant coefficients, poles over a number field, both
answers** (the field of the poles of degree at most 8, the primes below 400, the first 12 with a
reduced order at most 400). -/
def uDecideSHE (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run (certRNPE 8 400 12 400) e
  | _ => none

/-- **A quartic with constant coefficients and irrational poles, both answers**: the cubic model
of a83 (`quartProp`, `biratRun`), then `uDecideSHE`. -/
def uDecideQ4E (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 2 a] =>
    (polyOf a).bind fun q ↦
      (Q4.quartProp (CPoly.trim q) (.root 2 a)).bind fun d ↦
        biratRun uDecideSHE (.root 2 a) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 e
  | _ => none

/-- **`g(exp x)` on a constant curve with irrational poles, both answers** (`g(v)/v`,
`uDecideE0G`). -/
def uDecideCE (e : UE) : Option Bool :=
  uDecideE0G (fun e₀ ↦ (uDecideQ4E e₀).orElse fun _ ↦ uDecideSHE e₀) e

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideSHE` is correct.** -/
theorem uDecideSHE_spec (e : UE) (ans : Bool) (h : uDecideSHE e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSHE at h
  split at h
  · exact Prep.run_spec _ (rawSoundN_certPE 8 400 12 400) _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **`uDecideQ4E` is correct.** -/
theorem uDecideQ4E_spec (e : UE) (ans : Bool) (h : uDecideQ4E e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideQ4E at h
  split at h
  · obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact biratRun_spec uDecideSHE
      (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
        uDecideSHE_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
      _ _ _ _ _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **`uDecideCE` is correct** (the shape of `uDecideS_spec`; both answers). -/
theorem uDecideCE_spec (e : UE) (ans : Bool) (h : uDecideCE e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideE0G_spec (fun e₀ ↦ (uDecideQ4E e₀).orElse fun _ ↦ uDecideSHE e₀)
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦ by
      rcases orElse_some_T h' with h1 | h1
      · exact uDecideQ4E_spec e₀ ans' h1 hC' hc' x' ρ' hx' hR' hG'
      · exact uDecideSHE_spec e₀ ans' h1 hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
