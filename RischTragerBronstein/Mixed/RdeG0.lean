import RischTragerBronstein.Computable.RDERationalW
import RischTragerBronstein.Computable.NullSpace
import RischTragerBronstein.Computable.PrimPoly

/-!
# The parametric Risch differential equation over `C(x)`, arbitrary coefficient

`CPoly.prdeG f ws`, for a computable field `R` (the constants `C`: `ℚ`, a number field `NFC.NF M`,
…), a fraction `f = Gn / Gd ∈ R(x)` — **any** fraction: no condition on its poles, on its behaviour at
infinity, on its residues — and fractions `ws = [w₁, …, w_m]`: a basis **over `R`** of the space of
pairs `(c, y)`, `c ∈ Rᵐ`, `y ∈ R(x)`, with

  `y′ + f y = ∑ cⱼ wⱼ`,

the solutions of the homogeneous equation included (the pairs `(0, y)`).

The method (Bronstein, *Symbolic Integration I*, §6.1–6.5 at the base `x′ = 1`):

* weak normalisation by an extra denominator (§6.1): `E = ∏ gcd(S, r − k)^k` over the natural
  numbers `k` that are residues of `f` at simple poles (`extraDenG`: the `extraDenW` of
  `Computable/RDERationalW.lean` with each candidate taken once and monic factors; the annihilating
  polynomial of the residues is found by `findMu`); with `D` the product of the denominators of the `wⱼ`, every
  solution is `Y / (D E)` with a polynomial `Y` (`rde_denominator_rational_W`: normal part of the
  denominator, §6.2; there is no special part at the base);
* the degree bound (§6.3, all the cancellation cases at once): `Y` satisfies
  `P₁ Y′ + P₀ Y = (∑ cⱼ Vⱼ) M`, and `deg Y` is `0`, or is read off the degrees, or is the natural
  number `−lc P₀ / lc P₁` when `deg P₀ + 1 = deg P₁` (`ode_deg_cases`, `degBoundG`);
* the linear system on the coefficients of `Y` and the parameters: its `R`-null space (`nullBasis`).

Results, for every field `S ⊇ R` and every model `K` of `S(x)` (`IsFractionRing S[X] K`, `d/dx`):

* `prdeG_sound`: every returned pair solves the equation;
* `prdeG_complete`: every solution `(c, y)`, `c ∈ Sᵐ`, `y ∈ S(x)`, is an `S`-combination of the
  returned pairs. No hypothesis on `f`, none on the homogeneous equation.
* `rdeG` / `rdeG_sound` / `rdeG_complete`: the one-parameter decision `y′ + f y = g`, which
  subsumes `rdeRationalW` (no `hhom`, no coprimality, no `μ`).

**Which null space.** The basis is a basis of the `R`-null space of a matrix over `R` (the constants
of the data), and by `nullBasis_complete` it spans the `S`-null space for every `S ⊇ R`. This is
what the constant systems of the Risch equation need. It is *not* the `ℚ`-null space of an
`R`-matrix (the relations with rational coefficients, needed by the exponential-independence
certificates when `R ⊋ ℚ`); for `R = ℚ` the two coincide.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace CPoly

open Differential

section Defs

variable {R : Type*} [Field R] [DecidableEq R]

/-- The degree of a coefficient list (`0` for the zero polynomial). -/
def natDeg (p : CPoly R) : ℕ := (trim p).length - 1

/-- A fraction with a zero denominator is read as `0`. -/
def cleanF (q : CPoly R × CPoly R) : CPoly R × CPoly R := if isZero q.2 then ([], [1]) else q

/-- A fraction in lowest terms. -/
def redF (q : CPoly R × CPoly R) : CPoly R × CPoly R :=
  (div (cleanF q).1 (gcd (cleanF q).1 (cleanF q).2), div (cleanF q).2 (gcd (cleanF q).1 (cleanF q).2))

/-- The product of the denominators. -/
def cden : List (CPoly R × CPoly R) → CPoly R
  | [] => [1]
  | p :: L => mul (cleanF p).2 (cden L)

/-- The numerators over the common denominator `cden`. -/
def cnum : List (CPoly R × CPoly R) → List (CPoly R)
  | [] => []
  | p :: L => mul (cleanF p).1 (cden L) :: (cnum L).map (mul (cleanF p).2)

/-- A monic associate (`0` for `0`). -/
def monicC (p : CPoly R) : CPoly R := smul (lead (trim p))⁻¹ (trim p)

/-- The extra denominator `∏ gcd(S, r − k)^k`, each factor monic. -/
def extraDenM (S r : CPoly R) (ks : List ℕ) : CPoly R :=
  (ks.map fun (k : ℕ) ↦ powC (monicC (gcd S (sub r [((k : ℕ) : R)]))) k).foldr mul [1]

/-- `X ^ e`. -/
def xpow (e : ℕ) : CPoly R := monomial e 1

/-- The operator `Y ↦ P₁ Y′ + P₀ Y` on `X ^ e`. -/
def opCol (P1 P0 : CPoly R) (e : ℕ) : CPoly R :=
  add (mul P1 (deriv (xpow e))) (mul P0 (xpow e))

variable [HasNatTest R]

/-- **The degree bound** for `P₁ Y′ + P₀ Y = Rp`, `deg Rp ≤ dR`. -/
def degBoundG (P1 P0 : CPoly R) (dR : ℕ) : ℕ :=
  max (dR + 1 - natDeg P1)
    (if isZero P0 then 0 else
      max (dR - natDeg P0)
        (if natDeg P0 + 1 = natDeg P1 then
          (HasNatTest.natTest (-(lead (trim P0)) / lead (trim P1))).getD 0 else 0))

variable [HasRatRoots R]

/-- The extra denominator for the coefficient `Gn / Gd`, given an annihilating polynomial `μ` of
its residues at the simple poles: `extraDenW` with each natural candidate taken once and each
factor monic. -/
def extraDenG (μ Gn Gd : CPoly R) : CPoly R :=
  extraDenM (simplePart Gd) (residuePolyW Gn Gd) (natCands (HasRatRoots.ratRoots μ)).dedup

/-- The extra denominator of the weak normalisation. -/
def prdeE (f : CPoly R × CPoly R) : CPoly R :=
  extraDenG (findMu (simplePart (redF f).2) (residuePolyW (redF f).1 (redF f).2)) (redF f).1 (redF f).2

/-- The denominator of the solutions. -/
def prdeDen (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) : CPoly R :=
  mul (cden ws) (prdeE f)

/-- `P₁ = Gd D'`. -/
def prdeP1 (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) : CPoly R :=
  mul (redF f).2 (prdeDen f ws)

/-- `P₀ = Gn D' − Gd D'′`. -/
def prdeP0 (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) : CPoly R :=
  sub (mul (redF f).1 (prdeDen f ws)) (mul (redF f).2 (deriv (prdeDen f ws)))

/-- The multiplier `E D' Gd` of the right-hand sides. -/
def prdeM (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) : CPoly R :=
  mul (mul (prdeE f) (prdeDen f ws)) (redF f).2

/-- The degree bound of the numerator `Y`. -/
def prdeN (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) : ℕ :=
  degBoundG (prdeP1 f ws) (prdeP0 f ws) (((cnum ws).map natDeg).foldr max 0 + natDeg (prdeM f ws))

/-- The columns of the linear system: `P₁ (Xᵉ)′ + P₀ Xᵉ` (`e ≤ N`), then `−Vⱼ M`. -/
def prdeCols (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) : List (CPoly R) :=
  (List.range (prdeN f ws + 1 + ws.length)).map fun i ↦
    if i ≤ prdeN f ws then opCol (prdeP1 f ws) (prdeP0 f ws) i
    else neg (mul ((cnum ws).getD (i - (prdeN f ws + 1)) []) (prdeM f ws))

/-- The solution attached to a relation `u`: the parameters and `Y / D'`. -/
def prdeOut (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) (u : CPoly R) :
    List R × (CPoly R × CPoly R) :=
  ((List.range ws.length).map fun j ↦ u.getD (prdeN f ws + 1 + j) 0,
    ((List.range (prdeN f ws + 1)).map fun e ↦ u.getD e 0, prdeDen f ws))

/-- **The parametric Risch differential equation over `R(x)`**, arbitrary coefficient `f`: a basis
over `R` of the pairs `(c, y)` with `y′ + f y = ∑ cⱼ wⱼ`. -/
def prdeG (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) :
    List (List R × (CPoly R × CPoly R)) :=
  (nullBasis (prdeCols f ws)).map (prdeOut f ws)

/-- **The Risch differential equation `y′ + f y = g` over `R(x)`**, arbitrary `f`: a solution, or
`none`. -/
def rdeG (f g : CPoly R × CPoly R) : Option (CPoly R × CPoly R) :=
  ((prdeG f [g]).find? fun r ↦ decide (r.1.getD 0 0 ≠ 0)).map fun r ↦
    (smul (r.1.getD 0 0)⁻¹ r.2.1, r.2.2)

end Defs

/-! ### Lists and sums -/

section Lists

variable {R S : Type*} [Field R] [DecidableEq R] [Field S]

lemma getD_range_map {α : Type*} (f : ℕ → α) (d : α) (n i : ℕ) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

lemma toPoly_range_map (f : ℕ → R) : ∀ n : ℕ,
    toPoly ((List.range n).map f) = ∑ e ∈ Finset.range n, C (f e) * X ^ e
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, toPoly_append, toPoly_range_map f n,
      Finset.sum_range_succ]
    simp [toPoly_cons]

lemma lcomb_eq_sum : ∀ (a : List R) (vs : List (CPoly R)),
    lcomb a vs = ∑ i ∈ Finset.range vs.length, C (a.getD i 0) * toPoly (vs.getD i [])
  | [], vs => by simp [lcomb]
  | x :: a, [] => by simp [lcomb]
  | x :: a, v :: vs => by
    have ih := lcomb_eq_sum a vs
    simp only [lcomb] at ih
    simp only [lcomb, List.zipWith_cons_cons, List.sum_cons, List.length_cons,
      Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, ih]
    ring

lemma lcombS_eq_sum (ι : R →+* S) : ∀ (a : List S) (vs : List (CPoly R)),
    lcombS ι a vs = ∑ i ∈ Finset.range vs.length, C (a.getD i 0) * (toPoly (vs.getD i [])).map ι
  | [], vs => by simp [lcombS]
  | x :: a, [] => by simp [lcombS]
  | x :: a, v :: vs => by
    have ih := lcombS_eq_sum ι a vs
    simp only [lcombS] at ih
    simp only [lcombS, List.zipWith_cons_cons, List.sum_cons, List.length_cons,
      Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, ih]
    ring

lemma toPoly_unitLG (j : ℕ) : toPoly (unitL j : CPoly R) = X ^ j := by
  rw [unitL, toPoly_append]
  have : toPoly (List.replicate j (0 : R)) = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ, toPoly_cons, ih]; simp
  rw [this]
  simp [toPoly_cons]

/-- **Coordinates from the null-space basis**, over any extension `S` of `R`. -/
lemma nullBasis_coeffsG (ι : R →+* S) (cols : List (CPoly R)) (cv : List S)
    (hl : cv.length = cols.length) (h0 : lcombS ι cv cols = 0) :
    ∃ β : List S, ∀ j, j < cols.length → cv.getD j 0 =
      ∑ k ∈ Finset.range (nullBasis cols).length,
        β.getD k 0 * ι (((nullBasis cols).getD k []).getD j 0) := by
  classical
  obtain ⟨β, -, heq⟩ := nullBasis_complete ι cols cv hl h0
  refine ⟨β, fun j hj ↦ ?_⟩
  have hsnd : (nsItems cols).map Prod.snd = (List.range cols.length).map unitL := by
    simp only [nsItems, List.map_map]
    rfl
  rw [hsnd, lcombS_eq_sum, lcombS_eq_sum, List.length_map, List.length_range] at heq
  have := congrArg (fun P : S[X] ↦ P.coeff j) heq
  simp only [finsetSum_coeff, coeff_C_mul, coeff_map, coeff_toPoly] at this
  rw [← this]
  rw [Finset.sum_eq_single j]
  · rw [getD_range_map _ _ _ _ hj]
    have : (unitL j : CPoly R).getD j 0 = 1 := by
      rw [← coeff_toPoly, toPoly_unitLG, coeff_X_pow, if_pos rfl]
    rw [this, map_one, mul_one]
  · intro i hi hij
    rw [getD_range_map _ _ _ _ (Finset.mem_range.mp hi)]
    have : (unitL i : CPoly R).getD j 0 = 0 := by
      rw [← coeff_toPoly, toPoly_unitLG, coeff_X_pow, if_neg (fun h ↦ hij h.symm)]
    rw [this, map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr hj) h

end Lists

/-! ### The degree bound -/

section Degree

/-- **The degree of a polynomial solution** of `P₁ Y′ + P₀ Y = Rp`: `deg Y = 0`, or `P₁ Y′`
dominates, or `P₀ Y` dominates, or the leading terms cancel and `deg Y = −lc P₀ / lc P₁`. -/
lemma ode_deg_cases {F : Type*} [Field F] [CharZero F] (P1 P0 Y : F[X]) (hP1 : P1 ≠ 0) :
    Y.natDegree = 0 ∨
    Y.natDegree + P1.natDegree ≤ (P1 * derivative Y + P0 * Y).natDegree + 1 ∨
    (P0 ≠ 0 ∧ Y.natDegree + P0.natDegree ≤ (P1 * derivative Y + P0 * Y).natDegree) ∨
    (P0 ≠ 0 ∧ P0.natDegree + 1 = P1.natDegree ∧
      (Y.natDegree : F) * P1.leadingCoeff + P0.leadingCoeff = 0) := by
  by_cases hk : Y.natDegree = 0
  · exact Or.inl hk
  right
  have hk1 : 1 ≤ Y.natDegree := Nat.one_le_iff_ne_zero.mpr hk
  have hY0 : Y ≠ 0 := fun h ↦ hk (by rw [h, natDegree_zero])
  have hdY : (derivative Y).natDegree = Y.natDegree - 1 := natDegree_derivative Y
  have hdY0 : derivative Y ≠ 0 := fun h ↦ hk (derivative_eq_zero.mp h)
  have h1 : (P1 * derivative Y).natDegree = P1.natDegree + (Y.natDegree - 1) := by
    rw [natDegree_mul hP1 hdY0, hdY]
  by_cases hP0 : P0 = 0
  · left
    rw [hP0, zero_mul, add_zero, h1]
    omega
  have h0 : (P0 * Y).natDegree = P0.natDegree + Y.natDegree := natDegree_mul hP0 hY0
  rcases lt_trichotomy (P0.natDegree + 1) P1.natDegree with hlt | heq | hgt
  · left
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h0, h1]; omega), h1]
    omega
  · by_cases hpiv : (Y.natDegree : F) * P1.leadingCoeff + P0.leadingCoeff = 0
    · exact Or.inr (Or.inr ⟨hP0, heq, hpiv⟩)
    · refine Or.inr (Or.inl ⟨hP0, ?_⟩)
      have hlcd : (derivative Y).leadingCoeff = (Y.natDegree : F) * Y.leadingCoeff := by
        rw [leadingCoeff, hdY, coeff_derivative, Nat.sub_add_cancel hk1, leadingCoeff]
        have : ((Y.natDegree - 1 : ℕ) : F) + 1 = (Y.natDegree : F) := by
          rw [← Nat.cast_add_one, Nat.sub_add_cancel hk1]
        rw [this]
        ring
      have e1 : P0.natDegree + Y.natDegree = (P1 * derivative Y).natDegree := by rw [h1]; omega
      have hc : (P1 * derivative Y + P0 * Y).coeff (P0.natDegree + Y.natDegree) =
          ((Y.natDegree : F) * P1.leadingCoeff + P0.leadingCoeff) * Y.leadingCoeff := by
        rw [coeff_add]
        have c1 : (P1 * derivative Y).coeff (P0.natDegree + Y.natDegree) =
            P1.leadingCoeff * ((Y.natDegree : F) * Y.leadingCoeff) := by
          rw [e1, coeff_natDegree, leadingCoeff_mul, hlcd]
        have c0 : (P0 * Y).coeff (P0.natDegree + Y.natDegree) =
            P0.leadingCoeff * Y.leadingCoeff := by
          rw [← h0, coeff_natDegree, leadingCoeff_mul]
        rw [c1, c0]
        ring
      have hne : (P1 * derivative Y + P0 * Y).coeff (P0.natDegree + Y.natDegree) ≠ 0 := by
        rw [hc]
        exact mul_ne_zero hpiv (leadingCoeff_ne_zero.mpr hY0)
      rw [add_comm]
      exact le_natDegree_of_ne_zero hne
  · refine Or.inr (Or.inl ⟨hP0, ?_⟩)
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [h0, h1]; omega), h0]
    omega

variable {R S : Type*} [Field R] [DecidableEq R] [CharZero R] [Field S] [CharZero S]

lemma natDeg_eq (p : CPoly R) : natDeg p = (toPoly p).natDegree := by
  unfold natDeg
  by_cases h : trim p = []
  · rw [h, (trim_eq_nil_iff p).mp h]
    simp
  · exact (natDegree_toPoly_of_trim_ne_nil h).1.symm

lemma lead_trim_eq {p : CPoly R} (hp : toPoly p ≠ 0) :
    lead (trim p) = (toPoly p).leadingCoeff := by
  have h : trim p ≠ [] := fun h0 ↦ hp ((trim_eq_nil_iff p).mp h0)
  obtain ⟨h1, h2, -⟩ := natDegree_toPoly_of_trim_ne_nil h
  rw [leadingCoeff, h1, h2]

lemma toPoly_monicC (p : CPoly R) :
    toPoly (monicC p) = C (lead (trim p))⁻¹ * toPoly p := by
  rw [monicC, toPoly_smul, toPoly_trim]

lemma toPoly_monicC_assoc (p : CPoly R) :
    toPoly p = C (lead (trim p)) * toPoly (monicC p) := by
  by_cases h : toPoly p = 0
  · rw [toPoly_monicC, h, mul_zero, mul_zero]
  · have hl : lead (trim p) ≠ 0 := by
      rw [lead_trim_eq h]; exact leadingCoeff_ne_zero.mpr h
    rw [toPoly_monicC, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hl, C_1, one_mul]

lemma toPoly_extraDenM (S r : CPoly R) (ks : List ℕ) :
    toPoly (extraDenM S r ks) =
      (ks.map fun (k : ℕ) ↦ toPoly (monicC (gcd S (sub r [((k : ℕ) : R)]))) ^ k).prod := by
  unfold extraDenM
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.foldr_cons, toPoly_mul, List.prod_cons, toPoly_powC]
    rw [ih]

lemma pow_gcd_dvd_extraDenM (S r : CPoly R) {ks : List ℕ} {k : ℕ} (hk : k ∈ ks) :
    toPoly (gcd S (sub r [(k : R)])) ^ k ∣ toPoly (extraDenM S r ks) := by
  have h1 : toPoly (monicC (gcd S (sub r [(k : R)]))) ^ k ∣ toPoly (extraDenM S r ks) := by
    rw [toPoly_extraDenM]
    exact List.dvd_prod (List.mem_map_of_mem hk)
  by_cases h : toPoly (gcd S (sub r [(k : R)])) = 0
  · rwa [toPoly_monicC, h, mul_zero, ← h] at h1
  · have hl : lead (trim (gcd S (sub r [(k : R)]))) ≠ 0 := by
      rw [lead_trim_eq h]; exact leadingCoeff_ne_zero.mpr h
    rw [toPoly_monicC_assoc (gcd S (sub r [(k : R)])), mul_pow, ← C_pow]
    exact (IsUnit.mul_left_dvd (isUnit_C.mpr (pow_ne_zero k hl).isUnit)).mpr h1

lemma extraDenM_ne_zero (S r : CPoly R) (hS0 : toPoly S ≠ 0) (ks : List ℕ) :
    toPoly (extraDenM S r ks) ≠ 0 := by
  rw [toPoly_extraDenM]
  refine List.prod_ne_zero fun h0 ↦ ?_
  obtain ⟨k, -, hk⟩ := List.mem_map.mp h0
  have hg : toPoly (gcd S (sub r [(k : R)])) ≠ 0 := fun hg ↦ hS0 (by
    have := (egcd_dvd S (sub r [(k : R)])).1
    rw [← toPoly_gcd, hg] at this
    exact zero_dvd_iff.mp this)
  have hl : lead (trim (gcd S (sub r [(k : R)]))) ≠ 0 := by
    rw [lead_trim_eq hg]; exact leadingCoeff_ne_zero.mpr hg
  refine pow_ne_zero _ ?_ hk
  rw [toPoly_monicC]
  exact mul_ne_zero (C_ne_zero.mpr (inv_ne_zero hl)) hg

variable [HasNatTest R]

/-- **The degree bound is a bound**, over every extension of the constants. -/
lemma degBoundG_spec (ι : R →+* S) (P1 P0 : CPoly R) (hP1 : toPoly P1 ≠ 0) (dR : ℕ) (Y : S[X])
    (h : ((toPoly P1).map ι * derivative Y + (toPoly P0).map ι * Y).natDegree ≤ dR) :
    Y.natDegree ≤ degBoundG P1 P0 dR := by
  have hinj : Function.Injective ι := ι.injective
  have hP1S : (toPoly P1).map ι ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hP1
  have hd1 : ((toPoly P1).map ι).natDegree = natDeg P1 := by
    rw [natDegree_map_eq_of_injective hinj, natDeg_eq]
  have hd0 : ((toPoly P0).map ι).natDegree = natDeg P0 := by
    rw [natDegree_map_eq_of_injective hinj, natDeg_eq]
  unfold degBoundG
  rcases ode_deg_cases ((toPoly P1).map ι) ((toPoly P0).map ι) Y hP1S with
    hk | hk | ⟨h0, hk⟩ | ⟨h0, heq, hpiv⟩
  · rw [hk]; exact Nat.zero_le _
  · rw [hd1] at hk
    exact le_max_of_le_left (by omega)
  · have h0' : toPoly P0 ≠ 0 := fun hz ↦ h0 (by rw [hz, Polynomial.map_zero])
    have hz : ¬(isZero P0 = true) := fun hz ↦ h0' ((isZero_iff _).mp hz)
    rw [if_neg hz]
    rw [hd0] at hk
    exact le_max_of_le_right (le_max_of_le_left (by omega))
  · have h0' : toPoly P0 ≠ 0 := fun hz ↦ h0 (by rw [hz, Polynomial.map_zero])
    have hz : ¬(isZero P0 = true) := fun hz ↦ h0' ((isZero_iff _).mp hz)
    rw [hd0, hd1] at heq
    rw [if_neg hz, if_pos heq]
    rw [leadingCoeff_map_of_injective hinj, leadingCoeff_map_of_injective hinj, ← lead_trim_eq hP1, ← lead_trim_eq h0',
      ← map_natCast ι, ← map_mul, ← map_add] at hpiv
    have hpiv' : (Y.natDegree : R) * lead (trim P1) + lead (trim P0) = 0 :=
      hinj (by rw [hpiv, map_zero])
    have hl1 : lead (trim P1) ≠ 0 := by
      rw [lead_trim_eq hP1]; exact leadingCoeff_ne_zero.mpr hP1
    have hnat : -(lead (trim P0)) / lead (trim P1) = (Y.natDegree : R) := by
      field_simp
      linear_combination -hpiv'
    rw [(HasNatTest.natTest_spec _ _).mpr hnat, Option.getD_some]
    exact le_max_of_le_right (le_max_of_le_right le_rfl)

end Degree

/-! ### Fractions -/

section Frac

variable {R S K : Type*} [Field R] [DecidableEq R] [CharZero R] [Field S] [CharZero S]
variable [Differential S[X]] [Field K] [Algebra S[X] K] [IsFractionRing S[X] K]
variable [Differential K] [DifferentialAlgebra S[X] K]

local notation "φ" => algebraMap S[X] K

lemma cleanF_den_ne_zero (q : CPoly R × CPoly R) : toPoly (cleanF q).2 ≠ 0 := by
  unfold cleanF
  split_ifs with h
  · simp [toPoly_cons]
  · exact fun h0 ↦ h ((isZero_iff _).mpr h0)

lemma ev_cleanF (ι : R →+* S) (q : CPoly R × CPoly R) : ev K ι (cleanF q) = ev K ι q := by
  unfold cleanF
  split_ifs with h
  · rw [ev, ev, (isZero_iff q.2).mp h]
    simp
  · rfl

lemma ev_mul_den (ι : R →+* S) (q : CPoly R × CPoly R) :
    ev K ι q * φ ((toPoly (cleanF q).2).map ι) = φ ((toPoly (cleanF q).1).map ι) := by
  rw [← ev_cleanF, ev]
  exact div_mul_cancel₀ _ (map_toPoly_ne_zero ι (cleanF_den_ne_zero q))

/-- The reduced fraction: non-zero denominator, coprime, same value. -/
lemma redF_spec (q : CPoly R × CPoly R) :
    toPoly (redF q).2 ≠ 0 ∧ IsCoprime (toPoly (redF q).1) (toPoly (redF q).2) ∧
      ∃ g : R[X], g ≠ 0 ∧ toPoly (cleanF q).1 = toPoly (redF q).1 * g ∧
        toPoly (cleanF q).2 = toPoly (redF q).2 * g := by
  simp only [redF]
  have hc2 := cleanF_den_ne_zero q
  obtain ⟨hd1, hd2⟩ := egcd_dvd (cleanF q).1 (cleanF q).2
  have hb := egcd_spec (cleanF q).1 (cleanF q).2
  rw [← toPoly_gcd] at hd1 hd2 hb
  have hg0 : toPoly (gcd (cleanF q).1 (cleanF q).2) ≠ 0 := fun h0 ↦
    hc2 (by simpa [h0] using hd2)
  have e1 := div_mul_of_dvd (cleanF q).1 _ hg0 hd1
  have e2 := div_mul_of_dvd (cleanF q).2 _ hg0 hd2
  generalize toPoly (gcd (cleanF q).1 (cleanF q).2) = g at hb hg0 e1 e2
  generalize toPoly (egcd (cleanF q).1 (cleanF q).2).2.1 = s at hb
  generalize toPoly (egcd (cleanF q).1 (cleanF q).2).2.2 = t at hb
  generalize toPoly (div (cleanF q).1 (gcd (cleanF q).1 (cleanF q).2)) = r1 at e1 ⊢
  generalize toPoly (div (cleanF q).2 (gcd (cleanF q).1 (cleanF q).2)) = r2 at e2 ⊢
  refine ⟨fun h0 ↦ hc2 (by rw [e2, h0, zero_mul]), ⟨s, t, ?_⟩, g, hg0, e1, e2⟩
  apply mul_right_cancel₀ hg0
  rw [e1, e2] at hb
  linear_combination hb

lemma ev_redF (ι : R →+* S) (q : CPoly R × CPoly R) : ev K ι (redF q) = ev K ι q := by
  obtain ⟨h2, -, g, hg, e1, e2⟩ := redF_spec q
  rw [← ev_cleanF ι q, ev, ev, e1, e2, Polynomial.map_mul, Polynomial.map_mul, map_mul, map_mul]
  have hgK : φ (g.map ι) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S[X] K)).mpr
      ((Polynomial.map_ne_zero_iff ι.injective).mpr hg)
  have h2K := map_toPoly_ne_zero (K := K) ι h2
  field_simp

lemma cden_ne_zero : ∀ ws : List (CPoly R × CPoly R), toPoly (cden ws) ≠ 0
  | [] => by simp [cden, toPoly_cons]
  | p :: L => by
    rw [cden, toPoly_mul]
    exact mul_ne_zero (cleanF_den_ne_zero p) (cden_ne_zero L)

lemma length_cnum : ∀ ws : List (CPoly R × CPoly R), (cnum ws).length = ws.length
  | [] => rfl
  | p :: L => by simp [cnum, length_cnum L]

/-- The fractions over the common denominator. -/
lemma cnum_spec (ι : R →+* S) : ∀ (ws : List (CPoly R × CPoly R)) (j : ℕ), j < ws.length →
    ev K ι (ws.getD j ([], [1])) * φ ((toPoly (cden ws)).map ι) =
      φ ((toPoly ((cnum ws).getD j [])).map ι)
  | [], j, h => absurd h (Nat.not_lt_zero _)
  | p :: L, 0, _ => by
    simp only [List.getD_cons_zero, cnum, cden, toPoly_mul, Polynomial.map_mul, map_mul]
    rw [← mul_assoc, ev_mul_den]
  | p :: L, j + 1, h => by
    have hj : j < L.length := by simpa using h
    have ih := cnum_spec ι L j hj
    have hjc : j < (cnum L).length := by rw [length_cnum]; exact hj
    simp only [List.getD_cons_succ, cnum, cden]
    rw [List.getD_eq_getElem ((cnum L).map _) _ (by rw [List.length_map]; exact hjc), List.getElem_map,
      ← List.getD_eq_getElem _ [] hjc]
    simp only [toPoly_mul, Polynomial.map_mul, map_mul]
    rw [← ih]
    ring

lemma natDeg_le_foldr (Vs : List (CPoly R)) (j : ℕ) (hj : j < Vs.length) :
    natDeg (Vs.getD j []) ≤ (Vs.map natDeg).foldr max 0 := by
  induction Vs generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v Vs ih =>
    rw [List.map_cons, List.foldr_cons]
    cases j with
    | zero => exact le_max_left _ _
    | succ j =>
      rw [List.getD_cons_succ]
      exact (ih j (by simpa using hj)).trans (le_max_right _ _)

end Frac

/-! ### Soundness and completeness -/

section Spec

variable {R S K : Type*} [Field R] [DecidableEq R] [CharZero R] [Field S] [CharZero S]
variable [Differential S[X]] [Field K] [Algebra S[X] K] [IsFractionRing S[X] K]
variable [Differential K] [DifferentialAlgebra S[X] K]
variable [HasRatRoots R] [HasNatTest R]

local notation "φ" => algebraMap S[X] K

lemma prdeDen_eq (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) :
    prdeDen f ws = mul (cden ws) (extraDenG (findMu (simplePart (redF f).2)
      (residuePolyW (redF f).1 (redF f).2)) (redF f).1 (redF f).2) := rfl

lemma prdeOut_den (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) (u : CPoly R) :
    (prdeOut f ws u).2.2 = prdeDen f ws := rfl

attribute [local irreducible] prdeN prdeE prdeDen prdeP1 prdeP0 prdeM redF degBoundG

omit [DecidableEq R] [CharZero R] [HasRatRoots R] [HasNatTest R] in
/-- The operator on `Y / D'`. -/
lemma op_frac (hD : ∀ P : S[X], P′ = derivative P) (Gn Gd D' Y : S[X]) (hGd : φ Gd ≠ 0)
    (hD' : φ D' ≠ 0) :
    (φ Y / φ D')′ + φ Gn / φ Gd * (φ Y / φ D') =
      φ (Gd * D' * derivative Y + (Gn * D' - Gd * derivative D') * Y) / (φ Gd * φ D' ^ 2) := by
  rw [Derivation.leibniz_div, deriv_algebraMap, deriv_algebraMap, hD, hD]
  simp only [smul_eq_mul, map_add, map_mul, map_sub]
  field_simp
  ring

set_option maxHeartbeats 1600000 in
/-- **The denominator**: every solution of `y′ + (Gn/Gd) y = A / D` is `Y / (D E)`. -/
theorem prde_den (ι : R →+* S) (hD : ∀ P : S[X], P′ = derivative P) {Gn Gd D : CPoly R}
    (hD0 : toPoly D ≠ 0) (hGd0 : toPoly Gd ≠ 0) (hcop : IsCoprime (toPoly Gn) (toPoly Gd))
    (A : S[X]) (y : K)
    (hy : y′ + φ ((toPoly Gn).map ι) / φ ((toPoly Gd).map ι) * y = φ A / φ ((toPoly D).map ι)) :
    ∃ Ys : S[X], y * φ ((toPoly (mul D (extraDenG (findMu (simplePart Gd) (residuePolyW Gn Gd))
      Gn Gd))).map ι) = φ Ys := by
  have hιinj : Function.Injective ι := ι.injective
  obtain ⟨⟨hS0, hcopR⟩, hS0', hSd', hcop', hScop', hS', -⟩ := simplePart_props_map ι Gd hGd0
  obtain ⟨t, ht⟩ := residuePolyW_bezout Gn Gd hS0 hcopR.symm
  obtain ⟨hμ0, q, hq⟩ := muCheck_spec (muCheck_findMu (simplePart Gd) (residuePolyW Gn Gd) hS0)
  generalize findMu (simplePart Gd) (residuePolyW Gn Gd) = μ at hμ0 hq ⊢
  have hES' : ∀ k : ℕ, k ≠ 0 → ((toPoly μ).map ι).eval (k : S) = 0 →
      ∀ p : S[X], Irreducible p → p ∣ (toPoly (simplePart Gd)).map ι →
      p ∣ (toPoly (residuePolyW Gn Gd)).map ι - C (k : S) →
      p ^ k ∣ (toPoly (extraDenG μ Gn Gd)).map ι := by
    intro k hk hev p hp hpS hpr
    have hevR : (toPoly μ).eval ((k : ℚ) : R) = 0 := by
      rw [← map_natCast ι, eval_map, eval₂_at_apply] at hev
      rw [Rat.cast_natCast]
      exact hιinj (by rw [hev, map_zero])
    have hmem : k ∈ natCands (HasRatRoots.ratRoots μ) :=
      mem_natCands hk (HasRatRoots.ratRoots_spec _ _ hμ0 hevR)
    have hTk : (toPoly (gcd (simplePart Gd) (sub (residuePolyW Gn Gd) [(k : R)]))).map ι ^ k ∣
        (toPoly (extraDenG μ Gn Gd)).map ι := by
      rw [← Polynomial.map_pow]
      exact Polynomial.map_dvd ι (pow_gcd_dvd_extraDenM _ _ (List.mem_dedup.mpr hmem))
    refine (pow_dvd_pow_of_dvd ?_ k).trans hTk
    have hb := egcd_spec (simplePart Gd) (sub (residuePolyW Gn Gd) [(k : R)])
    rw [← toPoly_gcd] at hb
    have := congrArg (Polynomial.map ι) hb
    simp only [Polynomial.map_add, Polynomial.map_mul, toPoly_sub, Polynomial.map_sub,
      toPoly_cons, toPoly_nil, mul_zero, add_zero, Polynomial.map_natCast, map_natCast] at this
    rw [← this]
    have hpr' : p ∣ (toPoly (residuePolyW Gn Gd)).map ι - (k : S[X]) := by
      rwa [← C_eq_natCast]
    exact dvd_add (Dvd.dvd.mul_left hpS _) (Dvd.dvd.mul_left hpr' _)
  generalize extraDenG μ Gn Gd = E at hES' ⊢
  generalize residuePolyW Gn Gd = r at ht hq hES'
  generalize simplePart Gd = Sp at hS0 hcopR hS0' hSd' hcop' hScop' hS' ht hq hES'
  have hDS : (toPoly D).map ι ≠ 0 := (Polynomial.map_ne_zero_iff hιinj).mpr hD0
  have hGdS : (toPoly Gd).map ι ≠ 0 := (Polynomial.map_ne_zero_iff hιinj).mpr hGd0
  have hrS : (toPoly Sp).map ι ∣ (toPoly r).map ι * derivative ((toPoly Gd).map ι) -
      (toPoly Gn).map ι := by
    refine ⟨-(t.map ι), ?_⟩
    have := congrArg (Polynomial.map ι) ht
    simp only [Polynomial.map_add, Polynomial.map_mul, ← derivative_map] at this
    rw [← this]; ring
  have hμS : (toPoly Sp).map ι ∣ ((toPoly μ).map ι).comp ((toPoly r).map ι) :=
    ⟨q.map ι, by rw [← Polynomial.map_comp, hq, Polynomial.map_mul]⟩
  obtain ⟨Ys, hYs⟩ := rde_denominator_rational_W (K := K) hD _ _ _ _ _ _ _ _ hDS hGdS
    (hcop.map (mapRingHom ι)) hS' hrS hμS hES' y hy
  exact ⟨Ys, by rw [toPoly_mul, Polynomial.map_mul]; exact hYs⟩

/-- The value of the solution attached to a relation. -/
lemma toPoly_out (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) (u : CPoly R) :
    toPoly (prdeOut f ws u).2.1 =
      ∑ e ∈ Finset.range (prdeN f ws + 1), C (u.getD e 0) * X ^ e := by
  simp only [prdeOut]
  exact toPoly_range_map _ _

omit [CharZero R] [HasRatRoots R] [HasNatTest R] in
lemma toPoly_xpow (e : ℕ) : toPoly (xpow e : CPoly R) = X ^ e := by
  rw [xpow, toPoly_monomial, C_1, one_mul]

omit [CharZero R] [HasRatRoots R] [HasNatTest R] in
lemma toPoly_opCol (P1 P0 : CPoly R) (e : ℕ) :
    toPoly (opCol P1 P0 e) = toPoly P1 * derivative (X ^ e) + toPoly P0 * X ^ e := by
  rw [opCol, toPoly_add, toPoly_mul, toPoly_mul, toPoly_deriv, toPoly_xpow]

lemma length_prdeCols (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) :
    (prdeCols f ws).length = prdeN f ws + 1 + ws.length := by
  simp [prdeCols]

lemma getD_prdeCols_lo (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) (e : ℕ)
    (he : e < prdeN f ws + 1) :
    (prdeCols f ws).getD e [] = opCol (prdeP1 f ws) (prdeP0 f ws) e := by
  rw [prdeCols, getD_range_map _ _ _ _ (by omega), if_pos (by omega)]

lemma getD_prdeCols_hi (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) (j : ℕ)
    (hj : j < ws.length) :
    (prdeCols f ws).getD (prdeN f ws + 1 + j) [] =
      neg (mul ((cnum ws).getD j []) (prdeM f ws)) := by
  rw [prdeCols, getD_range_map _ _ _ _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

omit [HasNatTest R] in
lemma prdeE_ne_zero (f : CPoly R × CPoly R) : toPoly (prdeE f) ≠ 0 := by
  obtain ⟨h2, -, -⟩ := redF_spec f
  obtain ⟨S₀, G₁, G, q₁, q₂, σ, τ, σ', τ', E1, E2, E3, E4, E5, E6⟩ := simplePart_data (redF f).2 h2
  rw [prdeE]
  exact extraDenM_ne_zero _ _ (simplePart_props h2 E1 E2 E3 E4 E5 E6).1 _

omit [HasNatTest R] in
lemma prdeDen_ne_zero (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) :
    toPoly (prdeDen f ws) ≠ 0 := by
  rw [prdeDen, toPoly_mul]
  exact mul_ne_zero (cden_ne_zero ws) (prdeE_ne_zero f)

/-- The non-zero denominators, in `K`. -/
lemma prde_data (ι : R →+* S) (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) :
    φ ((toPoly (redF f).2).map ι) ≠ 0 ∧ φ ((toPoly (cden ws)).map ι) ≠ 0 ∧
      φ ((toPoly (prdeE f)).map ι) ≠ 0 ∧ φ ((toPoly (prdeDen f ws)).map ι) ≠ 0 ∧
      φ ((toPoly (prdeDen f ws)).map ι) =
        φ ((toPoly (cden ws)).map ι) * φ ((toPoly (prdeE f)).map ι) ∧
      φ ((toPoly (prdeM f ws)).map ι) = φ ((toPoly (prdeE f)).map ι) *
        φ ((toPoly (prdeDen f ws)).map ι) * φ ((toPoly (redF f).2).map ι) := by
  obtain ⟨h2, -, -⟩ := redF_spec f
  refine ⟨map_toPoly_ne_zero ι h2, map_toPoly_ne_zero ι (cden_ne_zero ws),
    map_toPoly_ne_zero ι (prdeE_ne_zero f), map_toPoly_ne_zero ι (prdeDen_ne_zero f ws), ?_, ?_⟩
  · rw [prdeDen, toPoly_mul, Polynomial.map_mul, map_mul]
  · rw [prdeM, toPoly_mul, toPoly_mul, Polynomial.map_mul, Polynomial.map_mul, map_mul, map_mul]

/-- The numerator of the operator, from the lists. -/
lemma prde_num (ι : R →+* S) (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) (Y : S[X]) :
    (toPoly (redF f).2).map ι * (toPoly (prdeDen f ws)).map ι * derivative Y +
      ((toPoly (redF f).1).map ι * (toPoly (prdeDen f ws)).map ι -
        (toPoly (redF f).2).map ι * derivative ((toPoly (prdeDen f ws)).map ι)) * Y =
    (toPoly (prdeP1 f ws)).map ι * derivative Y + (toPoly (prdeP0 f ws)).map ι * Y := by
  simp only [prdeP1, prdeP0, toPoly_mul, toPoly_sub, toPoly_deriv, Polynomial.map_mul,
    Polynomial.map_sub, derivative_map]

/-- **Soundness**: every returned pair `(c, Y / D')` satisfies `y′ + f y = ∑ cⱼ wⱼ`, in every
model `K` of `S(x)`, `S ⊇ R`. -/
theorem prdeG_sound (ι : R →+* S) (hD : ∀ P : S[X], P′ = derivative P) (f : CPoly R × CPoly R)
    (ws : List (CPoly R × CPoly R)) :
    ∀ r ∈ prdeG f ws, (ev K ι r.2)′ + ev K ι f * ev K ι r.2 =
      ∑ j ∈ Finset.range ws.length, φ (C (ι (r.1.getD j 0))) * ev K ι (ws.getD j ([], [1])) := by
  intro r hr
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hGd, hDw, hE, hD', hDeq, hMeq⟩ := prde_data (K := K) ι f ws
  have hrel := nullBasis_sound (prdeCols f ws) u hu
  rw [lcomb_eq_sum, length_prdeCols, Finset.sum_range_add] at hrel
  have hA : ∑ e ∈ Finset.range (prdeN f ws + 1),
      C (u.getD e 0) * toPoly ((prdeCols f ws).getD e []) =
      toPoly (prdeP1 f ws) * derivative (toPoly (prdeOut f ws u).2.1) +
        toPoly (prdeP0 f ws) * toPoly (prdeOut f ws u).2.1 := by
    rw [toPoly_out, derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [getD_prdeCols_lo f ws e (Finset.mem_range.mp he), toPoly_opCol, derivative_C_mul]
    ring
  have hB : ∑ j ∈ Finset.range ws.length, C (u.getD (prdeN f ws + 1 + j) 0) *
        toPoly ((prdeCols f ws).getD (prdeN f ws + 1 + j) []) =
      -∑ j ∈ Finset.range ws.length, C (u.getD (prdeN f ws + 1 + j) 0) *
        (toPoly ((cnum ws).getD j []) * toPoly (prdeM f ws)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [getD_prdeCols_hi f ws j (Finset.mem_range.mp hj), toPoly_neg, toPoly_mul]
    ring
  rw [hA, hB] at hrel
  have hpoly : toPoly (prdeP1 f ws) * derivative (toPoly (prdeOut f ws u).2.1) +
      toPoly (prdeP0 f ws) * toPoly (prdeOut f ws u).2.1 =
      ∑ j ∈ Finset.range ws.length, C (u.getD (prdeN f ws + 1 + j) 0) *
        (toPoly ((cnum ws).getD j []) * toPoly (prdeM f ws)) := by
    linear_combination hrel
  have hpolyS : (toPoly (prdeP1 f ws)).map ι * derivative ((toPoly (prdeOut f ws u).2.1).map ι) +
      (toPoly (prdeP0 f ws)).map ι * (toPoly (prdeOut f ws u).2.1).map ι =
      ∑ j ∈ Finset.range ws.length, C (ι (u.getD (prdeN f ws + 1 + j) 0)) *
        ((toPoly ((cnum ws).getD j [])).map ι * (toPoly (prdeM f ws)).map ι) := by
    have := congrArg (Polynomial.map ι) hpoly
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_C,
      derivative_map] using this
  rw [← ev_redF ι f]
  show (φ ((toPoly (prdeOut f ws u).2.1).map ι) / φ ((toPoly (prdeDen f ws)).map ι))′ +
    φ ((toPoly (redF f).1).map ι) / φ ((toPoly (redF f).2).map ι) *
      (φ ((toPoly (prdeOut f ws u).2.1).map ι) / φ ((toPoly (prdeDen f ws)).map ι)) = _
  rw [op_frac hD _ _ _ _ hGd hD', prde_num, hpolyS, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hcn := cnum_spec (K := K) ι ws j (Finset.mem_range.mp hj)
  have hpar : (prdeOut f ws u).1.getD j 0 = u.getD (prdeN f ws + 1 + j) 0 :=
    getD_range_map _ _ _ _ (Finset.mem_range.mp hj)
  rw [hpar, map_mul, map_mul, ← hcn, hMeq, hDeq]
  rw [hDeq] at hD'
  field_simp

set_option maxHeartbeats 1600000 in
/-- **Completeness**: over every extension `S` of the constants, every solution `(c, y)` of
`y′ + f y = ∑ cⱼ wⱼ` (`c ∈ Sᵐ`, `y ∈ S(x)`) is an `S`-combination of the returned pairs. No
hypothesis on `f` or on the homogeneous equation. -/
theorem prdeG_complete (ι : R →+* S) (hD : ∀ P : S[X], P′ = derivative P) (f : CPoly R × CPoly R)
    (ws : List (CPoly R × CPoly R)) (c : List S) (y : K)
    (hy : y′ + ev K ι f * y =
      ∑ j ∈ Finset.range ws.length, φ (C (c.getD j 0)) * ev K ι (ws.getD j ([], [1]))) :
    ∃ β : List S,
      (∀ j, j < ws.length → c.getD j 0 = ∑ k ∈ Finset.range (prdeG f ws).length,
        β.getD k 0 * ι (((prdeG f ws).getD k ([], ([], [1]))).1.getD j 0)) ∧
      y = ∑ k ∈ Finset.range (prdeG f ws).length,
        φ (C (β.getD k 0)) * ev K ι ((prdeG f ws).getD k ([], ([], [1]))).2 := by
  classical
  have hinj : Function.Injective φ := IsFractionRing.injective S[X] K
  obtain ⟨hGd, hDw, hE, hD', hDeq, hMeq⟩ := prde_data (K := K) ι f ws
  obtain ⟨h2, hcop, -⟩ := redF_spec f
  -- the right-hand side over the common denominator
  obtain ⟨A, hAdef⟩ : ∃ A : S[X], A = ∑ j ∈ Finset.range ws.length,
      C (c.getD j 0) * (toPoly ((cnum ws).getD j [])).map ι := ⟨_, rfl⟩
  have hrhs : ∑ j ∈ Finset.range ws.length, φ (C (c.getD j 0)) * ev K ι (ws.getD j ([], [1])) =
      φ A / φ ((toPoly (cden ws)).map ι) := by
    rw [hAdef, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [map_mul, ← cnum_spec (K := K) ι ws j (Finset.mem_range.mp hj)]
    field_simp
  rw [hrhs, ← ev_redF ι f] at hy
  -- the denominator
  obtain ⟨Ys, hYs⟩ := prde_den ι hD (cden_ne_zero ws) h2 hcop A y hy
  rw [← prdeDen_eq] at hYs
  have hyY : y = φ Ys / φ ((toPoly (prdeDen f ws)).map ι) := by
    rw [← hYs]; field_simp
  -- the polynomial equation
  have hpoly : (toPoly (prdeP1 f ws)).map ι * derivative Ys + (toPoly (prdeP0 f ws)).map ι * Ys =
      A * (toPoly (prdeM f ws)).map ι := by
    apply hinj
    rw [← prde_num, map_mul φ A, hMeq]
    have hy' := hy
    rw [hyY] at hy'
    change (φ Ys / φ ((toPoly (prdeDen f ws)).map ι))′ +
      φ ((toPoly (redF f).1).map ι) / φ ((toPoly (redF f).2).map ι) *
        (φ Ys / φ ((toPoly (prdeDen f ws)).map ι)) = _ at hy'
    rw [op_frac hD _ _ _ _ hGd hD',
      div_eq_div_iff (mul_ne_zero hGd (pow_ne_zero 2 hD')) hDw] at hy'
    apply mul_right_cancel₀ hDw
    rw [hy']
    rw [hDeq]
    ring
  -- the degree
  have hP1ne : toPoly (prdeP1 f ws) ≠ 0 := by
    rw [prdeP1, toPoly_mul]
    exact mul_ne_zero h2 (prdeDen_ne_zero f ws)
  have hAdeg : A.natDegree ≤ ((cnum ws).map natDeg).foldr max 0 := by
    rw [hAdef]
    refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_map_eq_of_injective ι.injective, ← natDeg_eq]
    exact natDeg_le_foldr _ j (by rw [length_cnum]; exact Finset.mem_range.mp hj)
  have hdeg : Ys.natDegree ≤ prdeN f ws := by
    rw [prdeN]
    refine degBoundG_spec ι _ _ hP1ne _ Ys ?_
    rw [hpoly]
    refine natDegree_mul_le.trans (add_le_add hAdeg ?_)
    rw [natDegree_map_eq_of_injective ι.injective, natDeg_eq]
  have hYsum : Ys = ∑ e ∈ Finset.range (prdeN f ws + 1), C (Ys.coeff e) * X ^ e := by
    conv_lhs => rw [Ys.as_sum_range' (prdeN f ws + 1) (by omega)]
    exact Finset.sum_congr rfl fun e _ ↦ (C_mul_X_pow_eq_monomial).symm
  -- the relation among the columns
  obtain ⟨cv, hcv⟩ : ∃ cv : List S, cv = (List.range (prdeN f ws + 1 + ws.length)).map fun i ↦
      if i ≤ prdeN f ws then Ys.coeff i else c.getD (i - (prdeN f ws + 1)) 0 := ⟨_, rfl⟩
  have hcvlo : ∀ e, e < prdeN f ws + 1 → cv.getD e 0 = Ys.coeff e := fun e he ↦ by
    rw [hcv, getD_range_map _ _ _ _ (by omega), if_pos (by omega)]
  have hcvhi : ∀ j, j < ws.length → cv.getD (prdeN f ws + 1 + j) 0 = c.getD j 0 := fun j hj ↦ by
    rw [hcv, getD_range_map _ _ _ _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  have hrel : lcombS ι cv (prdeCols f ws) = 0 := by
    rw [lcombS_eq_sum, length_prdeCols, Finset.sum_range_add]
    have hA' : ∑ e ∈ Finset.range (prdeN f ws + 1),
        C (cv.getD e 0) * (toPoly ((prdeCols f ws).getD e [])).map ι =
        (toPoly (prdeP1 f ws)).map ι * derivative Ys + (toPoly (prdeP0 f ws)).map ι * Ys := by
      have key : ∀ Z : S[X], Z = ∑ e ∈ Finset.range (prdeN f ws + 1), C (Ys.coeff e) * X ^ e →
          ∑ e ∈ Finset.range (prdeN f ws + 1),
            C (cv.getD e 0) * (toPoly ((prdeCols f ws).getD e [])).map ι =
          (toPoly (prdeP1 f ws)).map ι * derivative Z + (toPoly (prdeP0 f ws)).map ι * Z := by
        rintro Z rfl
        rw [derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [hcvlo e (Finset.mem_range.mp he), getD_prdeCols_lo f ws e (Finset.mem_range.mp he),
          toPoly_opCol, derivative_C_mul]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
          ← derivative_map]
        ring
      exact key Ys hYsum
    have hB' : ∑ j ∈ Finset.range ws.length, C (cv.getD (prdeN f ws + 1 + j) 0) *
        (toPoly ((prdeCols f ws).getD (prdeN f ws + 1 + j) [])).map ι =
        -(A * (toPoly (prdeM f ws)).map ι) := by
      rw [hAdef, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hcvhi j (Finset.mem_range.mp hj), getD_prdeCols_hi f ws j (Finset.mem_range.mp hj),
        toPoly_neg, toPoly_mul, Polynomial.map_neg, Polynomial.map_mul]
      ring
    rw [hA', hB', hpoly]
    ring
  obtain ⟨β, hβ⟩ := nullBasis_coeffsG ι (prdeCols f ws) cv
    (by rw [hcv, length_prdeCols]; simp) hrel
  -- the output
  have hlen : (prdeG f ws).length = (nullBasis (prdeCols f ws)).length := by simp [prdeG]
  have hget : ∀ k, k < (nullBasis (prdeCols f ws)).length →
      (prdeG f ws).getD k ([], ([], [1])) =
        prdeOut f ws ((nullBasis (prdeCols f ws)).getD k []) := fun k hk ↦ by
    rw [prdeG, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
      ← List.getD_eq_getElem _ [] hk]
  refine ⟨β, fun j hj ↦ ?_, ?_⟩
  · have h1 := hβ (prdeN f ws + 1 + j) (by rw [length_prdeCols]; omega)
    rw [hcvhi j hj] at h1
    rw [h1, hlen]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hget k (Finset.mem_range.mp hk)]
    show _ = β.getD k 0 * ι (((List.range ws.length).map fun j ↦
      ((nullBasis (prdeCols f ws)).getD k []).getD (prdeN f ws + 1 + j) 0).getD j 0)
    rw [getD_range_map _ _ _ _ hj]
  · have hYs2 : Ys = ∑ k ∈ Finset.range (nullBasis (prdeCols f ws)).length,
        C (β.getD k 0) *
          (toPoly (prdeOut f ws ((nullBasis (prdeCols f ws)).getD k [])).2.1).map ι := by
      conv_lhs => rw [hYsum]
      simp only [toPoly_out, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [← hcvlo e (Finset.mem_range.mp he),
        hβ e (by rw [length_prdeCols]; have := Finset.mem_range.mp he; omega), map_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [C_mul]
      ring
    rw [hyY, hlen]
    conv_lhs => rw [hYs2]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hget k (Finset.mem_range.mp hk), map_mul, mul_div_assoc]
    rfl

/-! ### One right-hand side: the decision `y′ + f y = g` -/

omit [CharZero R] [HasRatRoots R] [HasNatTest R] [DecidableEq R] in
lemma deriv_const (hD : ∀ P : S[X], P′ = derivative P) (s : S) : (φ (C s))′ = 0 := by
  rw [deriv_algebraMap, hD, derivative_C, map_zero]

/-- **Soundness of `rdeG`.** -/
theorem rdeG_sound (ι : R →+* S) (hD : ∀ P : S[X], P′ = derivative P) {f g yq : CPoly R × CPoly R}
    (h : rdeG f g = some yq) : (ev K ι yq)′ + ev K ι f * ev K ι yq = ev K ι g := by
  simp only [rdeG, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hr
  have hc : r.1.getD 0 0 ≠ 0 := by simpa using List.find?_some hr
  have hs := prdeG_sound (K := K) ι hD f [g] r hmem
  simp only [List.length_singleton, Finset.sum_range_one, List.getD_cons_zero] at hs
  have hιc : ι (r.1.getD 0 0) ≠ 0 := (map_ne_zero ι).mpr hc
  have hφc : φ (C (ι (r.1.getD 0 0))) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S[X] K)).mpr (C_ne_zero.mpr hιc)
  have hev : ev K ι (smul (r.1.getD 0 0)⁻¹ r.2.1, r.2.2) =
      φ (C (ι (r.1.getD 0 0)⁻¹)) * ev K ι r.2 := by
    simp only [ev, toPoly_smul, Polynomial.map_mul, Polynomial.map_C, map_mul]
    ring
  have hinv : φ (C (ι (r.1.getD 0 0)⁻¹)) * φ (C (ι (r.1.getD 0 0))) = 1 := by
    rw [← map_mul, ← C_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, C_1, map_one]
  rw [hev, Derivation.leibniz, deriv_const hD]
  simp only [smul_eq_mul, mul_zero, add_zero]
  calc φ (C (ι (r.1.getD 0 0)⁻¹)) * (ev K ι r.2)′ +
        ev K ι f * (φ (C (ι (r.1.getD 0 0)⁻¹)) * ev K ι r.2)
      = φ (C (ι (r.1.getD 0 0)⁻¹)) * ((ev K ι r.2)′ + ev K ι f * ev K ι r.2) := by ring
    _ = ev K ι g := by rw [hs, ← mul_assoc, hinv, one_mul]

/-- **Completeness of `rdeG`**: `none` means that `y′ + f y = g` has no solution in `S(x)`, for
every extension `S` of the constants. No hypothesis on `f`, `g` or the homogeneous equation: this
is `rdeRationalW_complete` without `hhom`, `hcop`, `hGn0` and `μ`. -/
theorem rdeG_complete (ι : R →+* S) (hD : ∀ P : S[X], P′ = derivative P) {f g : CPoly R × CPoly R}
    (h : rdeG f g = none) (y : K) : y′ + ev K ι f * y ≠ ev K ι g := by
  intro hy
  simp only [rdeG, Option.map_eq_none_iff, List.find?_eq_none] at h
  obtain ⟨β, hβ, -⟩ := prdeG_complete (K := K) ι hD f [g] [1] y (by
    simp only [List.length_singleton, Finset.sum_range_one, List.getD_cons_zero]
    rw [hy, C_1, map_one, one_mul])
  have h1 := hβ 0 (by simp)
  rw [List.getD_cons_zero] at h1
  have h0 : ∑ k ∈ Finset.range (prdeG f [g]).length,
      β.getD k 0 * ι (((prdeG f [g]).getD k ([], ([], [1]))).1.getD 0 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have hm : (prdeG f [g]).getD k ([], ([], [1])) ∈ prdeG f [g] := by
      rw [List.getD_eq_getElem _ _ hk']
      exact List.getElem_mem hk'
    have := h _ hm
    have hz : ((prdeG f [g]).getD k ([], ([], [1]))).1.getD 0 0 = 0 := by simpa using this
    rw [hz, map_zero, mul_zero]
  rw [h0] at h1
  exact one_ne_zero h1

/-- **`rdeG` subsumes `rdeRationalW`**: whenever the weakly normalised solver of
`Computable/RDERationalW.lean` returns a solution, so does `rdeG` (in any model `K` of `S(x)`;
only used to transport the solution). Together with `rdeG_complete`, which has none of the
hypotheses `hhom`, `hcop`, `hGn0`, `hμ` of `rdeRationalW_complete`, `rdeG` decides at least as
much, with a hypothesis-free completeness theorem. -/
theorem rdeG_isSome_of_rdeRationalW (K' : Type*) [Field K'] [Algebra S[X] K']
    [IsFractionRing S[X] K'] [Differential K'] [DifferentialAlgebra S[X] K']
    (ι : R →+* S) (hD : ∀ P : S[X], P′ = derivative P)
    {μ Gn Gd A D Y D' : CPoly R} (hD0 : toPoly D ≠ 0) (hGd0 : toPoly Gd ≠ 0)
    (h : rdeRationalW μ Gn Gd A D = some (Y, D')) : (rdeG (Gn, Gd) (A, D)).isSome = true := by
  by_contra hn
  have hnone : rdeG (Gn, Gd) (A, D) = none := by
    cases hr : rdeG (Gn, Gd) (A, D) with
    | none => rfl
    | some v => rw [hr] at hn; simp at hn
  exact rdeG_complete (K := K') ι hD hnone (ev K' ι (Y, D'))
    (rdeRationalW_sound (K := K') ι hD hD0 hGd0 h)

end Spec

end CPoly
