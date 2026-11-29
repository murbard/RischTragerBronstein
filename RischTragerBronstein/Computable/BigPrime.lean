import RischTragerBronstein.Computable.KronComplete
import RischTragerBronstein.Computable.DegCert
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Data.ZMod.ValMinAbs

/-!
# No factor of a given degree, by the factorisation modulo a large prime

For an integral `F ∈ ℚ[x]` with leading coefficient `L` and a prime `p ∤ L`, let
`F ≡ L g₁ ⋯ g_r (mod p)` with the `gᵢ` monic and irreducible modulo `p` (`irrChk`, by the
distinct-degree computation `ddf` on each `gᵢ`). An integral factor `G` of `F` of degree `e`,
scaled to the leading coefficient `L`, is congruent to `L ∏_{i ∈ S} gᵢ` for a sublist `S`
(`exists_sublist_of_dvd`), and its coefficients are bounded through its values at `e + 1`
integers `a` (where it divides `L F(a)`) by Lagrange interpolation (`coeff_lagr_le`). When `p`
exceeds twice this bound, the scaled factor *is* the symmetric lift of `L ∏_S gᵢ`
(`ZMod.valMinAbs`), so that testing the `2^r` lifts for divisibility decides the question
(`bigNo_sound`).

The primes are Mersenne primes (`2^127 − 1`, `2^521 − 1`, `2^1279 − 1`), proved prime by the
Lucas–Lehmer test. The factorisation modulo `p` (`factorU`) is an untrusted search.
-/

open Polynomial

namespace CPoly

namespace BigPrime

open Kron DegCert

section Field

variable {R : Type*} [Field R] [DecidableEq R]

lemma toPoly_prodL : ∀ S : List (CPoly R), toPoly (S.foldr mul [1]) = (S.map toPoly).prod
  | [] => by simp [toPoly_cons]
  | g :: S => by
    rw [List.foldr_cons, toPoly_mul, toPoly_prodL S, List.map_cons, List.prod_cons]

/-- The last coefficient is `1`. -/
def monicL (g : CPoly R) : Bool := g.getLast? == some 1

lemma monicL_spec {g : CPoly R} (h : monicL g = true) :
    (toPoly g).Monic ∧ (toPoly g).natDegree = g.length - 1 := by
  rw [monicL, beq_iff_eq] at h
  obtain ⟨l, rfl⟩ : ∃ l, g = l ++ [1] := by
    have hne : g ≠ [] := fun h0 ↦ by rw [h0] at h; simp at h
    refine ⟨g.dropLast, ?_⟩
    have h1 := List.dropLast_append_getLast hne
    have h2 : g.getLast hne = 1 := by
      have := List.getLast?_eq_some_getLast hne
      rw [h] at this
      exact (Option.some.inj this).symm
    rw [h2] at h1
    exact h1.symm
  have hp : toPoly (l ++ [1]) = X ^ l.length + toPoly l := by
    rw [toPoly_append, toPoly_cons, toPoly_nil, mul_zero, add_zero, C_1, mul_one, add_comm]
  have hdl : (toPoly l).degree < (l.length : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_toPoly, List.getD_eq_default _ _ hm]
  refine ⟨by rw [hp]; exact monic_X_pow_add hdl, ?_⟩
  rw [hp, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hdl), natDegree_X_pow]
  simp

lemma prodL_monic : ∀ S : List (CPoly R), (∀ g ∈ S, monicL g = true) →
    ((S.map toPoly).prod).Monic ∧
      ((S.map toPoly).prod).natDegree = (S.map fun g ↦ g.length - 1).sum
  | [], _ => by simp
  | g :: S, h => by
    obtain ⟨hm, hd⟩ := monicL_spec (h g List.mem_cons_self)
    obtain ⟨hm', hd'⟩ := prodL_monic S fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg')
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    exact ⟨hm.mul hm', by rw [hm.natDegree_mul hm', hd, hd']⟩

/-- **A divisor of a product of irreducibles is, up to a unit, the product of a sublist.** -/
lemma exists_sublist_of_dvd : ∀ (gs : List (CPoly R)), (∀ g ∈ gs, Irreducible (toPoly g)) →
    ∀ D : R[X], D ∣ (gs.map toPoly).prod →
      ∃ S : List (CPoly R), S.Sublist gs ∧ Associated D (S.map toPoly).prod
  | [], _, D, hD => ⟨[], List.Sublist.refl _, by
      simp only [List.map_nil, List.prod_nil] at hD ⊢
      exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hD)⟩
  | g :: gs, h, D, hD => by
    have hg := h g List.mem_cons_self
    have hgs : ∀ g' ∈ gs, Irreducible (toPoly g') := fun g' hg' ↦
      h g' (List.mem_cons_of_mem _ hg')
    rw [List.map_cons, List.prod_cons] at hD
    by_cases hdv : toPoly g ∣ D
    · obtain ⟨D', rfl⟩ := hdv
      have hD' : D' ∣ (gs.map toPoly).prod := (mul_dvd_mul_iff_left hg.ne_zero).mp hD
      obtain ⟨S, hS, hA⟩ := exists_sublist_of_dvd gs hgs D' hD'
      refine ⟨g :: S, hS.cons₂ g, ?_⟩
      rw [List.map_cons, List.prod_cons]
      exact hA.mul_left _
    · have hcop : IsCoprime (toPoly g) D := hg.coprime_iff_not_dvd.mpr hdv
      have hD' : D ∣ (gs.map toPoly).prod := hcop.symm.dvd_of_dvd_mul_left hD
      obtain ⟨S, hS, hA⟩ := exists_sublist_of_dvd gs hgs D hD'
      exact ⟨S, hS.cons g, hA⟩

lemma getD_replicate_zero (n i : ℕ) : (List.replicate n 0).getD i 0 = 0 := by
  by_cases h : i < n
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  · rw [List.getD_eq_default _ _ (by simpa using h)]

/-- **The irreducibility check modulo `p`**: `g` is monic of degree `d ≥ 1`, and the
distinct-degree computation finds no factor of degree `< d`. -/
def irrChk (p : ℕ) (g : CPoly R) : Bool :=
  decide (2 ≤ g.length) && monicL g &&
    decide (ddf p g (g.length - 2) [0, 1] g = some (List.replicate (g.length - 2) 0))

theorem irrChk_sound [Finite R] (p : ℕ) (hp : Nat.card R = p) (g : CPoly R) (h : irrChk p g = true) :
    Irreducible (toPoly g) := by
  unfold irrChk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hmon⟩, hl⟩ := h
  obtain ⟨hm, hdeg⟩ := monicL_spec hmon
  obtain ⟨-, hall⟩ := ddf_spec p hp g (g.length - 2) 0 [0, 1] g _
    (by rw [toPoly_X, pow_zero, pow_one, sub_self]; exact dvd_zero _) dvd_rfl
    (fun π _ hπ _ ↦ hπ) hl
  have hg0 : toPoly g ≠ 0 := hm.ne_zero
  have hnu : ¬IsUnit (toPoly g) := fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨π, hπ, hπg⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg0
  have hπ1 : 0 < π.natDegree := hπ.natDegree_pos
  have hπ2 : π.natDegree ≤ g.length - 1 := hdeg ▸ natDegree_le_of_dvd hπg hg0
  have hπ3 : π.natDegree = g.length - 1 := by
    by_contra hne
    obtain ⟨h', h0, hdg, hπh⟩ := hall (π.natDegree - 1) (by omega)
    rw [getD_replicate_zero] at hdg
    have := natDegree_le_of_dvd (hπh π hπ hπg (by omega)) h0
    omega
  obtain ⟨q, hq⟩ := hπg
  have hq0 : q ≠ 0 := fun h0 ↦ hg0 (by rw [hq, h0, mul_zero])
  have hqd : q.natDegree = 0 := by
    have := congrArg natDegree hq
    rw [natDegree_mul hπ.ne_zero hq0] at this
    omega
  have hqu : IsUnit q := by
    rw [eq_C_of_natDegree_eq_zero hqd] at hq0 ⊢
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp hq0))
  rw [hq]
  exact (associated_mul_unit_right π q hqu).irreducible hπ

lemma getD_map_zero {α β : Type*} [Zero α] [Zero β] (ψ : α → β) (h0 : ψ 0 = 0) (l : List α)
    (i : ℕ) : (l.map ψ).getD i 0 = ψ (l.getD i 0) := by
  induction l generalizing i with
  | nil => simp [h0]
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih i

end Field

/-! ### The bound on the coefficients -/

/-- The sum of the absolute values of the coefficients. -/
def absSum (l : CPoly ℚ) : ℚ := (l.map fun q ↦ |q|).sum

lemma abs_getD_le (l : CPoly ℚ) (i : ℕ) : |l.getD i 0| ≤ absSum l := by
  induction l generalizing i with
  | nil => simp [absSum]
  | cons a l ih =>
    have hnn : 0 ≤ absSum l := List.sum_nonneg fun x hx ↦ by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
      exact abs_nonneg q
    have hc : absSum (a :: l) = |a| + absSum l := by simp [absSum]
    cases i with
    | zero =>
      rw [hc, List.getD_cons_zero]
      linarith
    | succ i =>
      rw [hc, List.getD_cons_succ]
      linarith [ih i, abs_nonneg a]

/-- A bound on the coefficients of the polynomials of degree `< pts.length` whose values at the
points are bounded by `vs`. -/
def bdQ (ptsQ vs : List ℚ) : ℚ :=
  ((List.range ptsQ.length).map fun k ↦ vs.getD k 0 * absSum (basisL ptsQ k)).sum

lemma coeff_lagr_le (ptsQ vals vs : List ℚ)
    (hv : ∀ k < ptsQ.length, |vals.getD k 0| ≤ vs.getD k 0) (i : ℕ) :
    |(toPoly (lagr ptsQ vals)).coeff i| ≤ bdQ ptsQ vs := by
  rw [toPoly_lagr, finsetSum_coeff, bdQ, list_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [coeff_C_mul, abs_mul, coeff_toPoly]
  exact mul_le_mul (hv k (Finset.mem_range.mp hk)) (abs_getD_le _ _) (abs_nonneg _)
    ((abs_nonneg _).trans (hv k (Finset.mem_range.mp hk)))

/-! ### The test -/

section Test

variable (p : ℕ) [Fact p.Prime]

local notation "φ" => Int.castRingHom (ZMod p)

/-- The candidate factor of the sublist `S`: the symmetric lift of `L ∏ S`. -/
def candQ (L : ℤ) (S : List (CPoly (ZMod p))) : CPoly ℚ :=
  (smul (φ L) (S.foldr mul [1])).map fun a ↦ ((a.valMinAbs : ℤ) : ℚ)

/-- The part of the test that does not depend on the degree: `F` is integral, `p` does not
divide its leading coefficient `L`, and `F ≡ L ∏ gs (mod p)` with the `gs` irreducible. -/
def bigPre (gsZ : List (List ℤ)) (F : CPoly ℚ) : Bool :=
  let L : ℤ := (F.getD (F.length - 1) 0).num
  let f : CPoly (ZMod p) := (F.map Rat.num).map φ
  let gs : List (CPoly (ZMod p)) := gsZ.map fun g ↦ g.map φ
  F.all (fun q ↦ q.den == 1) && decide (2 ≤ F.length) && decide ((trim f).length = F.length) &&
    gs.all (irrChk p) && decide (trim (smul (φ L) (gs.foldr mul [1])) = trim f)

/-- The bound on the coefficients of a factor of degree `e` is below `p / 2`. -/
def bigBnd (F : CPoly ℚ) (e : ℕ) : Bool :=
  let L : ℤ := (F.getD (F.length - 1) 0).num
  let pts := ptsFor F (e + 1)
  decide (2 * bdQ (pts.map fun a : ℤ ↦ (a : ℚ))
    (pts.map fun a : ℤ ↦ |(L : ℚ) * evalC F (a : ℚ)|) < (p : ℚ))

/-- The part of the test for the degree `e`: the bound, and no lift of a sublist of total degree
`e` divides `F`. -/
def bigDeg (gsZ : List (List ℤ)) (F : CPoly ℚ) (e : ℕ) : Bool :=
  let L : ℤ := (F.getD (F.length - 1) 0).num
  let gs : List (CPoly (ZMod p)) := gsZ.map fun g ↦ g.map φ
  bigBnd p F e &&
    gs.sublists.all fun S ↦
      decide ((S.map fun g ↦ g.length - 1).sum ≠ e) || !isZero (divMod F (candQ p L S)).2

set_option maxHeartbeats 800000 in
-- one long argument
/-- **No factor of degree `e`.** -/
theorem big_sound (gsZ : List (List ℤ)) (F : CPoly ℚ) (e : ℕ) (hpre : bigPre p gsZ F = true)
    (hdeg : bigDeg p gsZ F e = true) (g : ℚ[X]) (hg : g ∣ toPoly F) : g.natDegree ≠ e := by
  classical
  intro hge
  unfold bigPre at hpre
  unfold bigDeg bigBnd at hdeg
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at hdeg
  obtain ⟨⟨⟨⟨hint, h2⟩, hlen⟩, hirr⟩, hprod⟩ := hpre
  obtain ⟨hbd, hsub⟩ := hdeg
  set L : ℤ := (F.getD (F.length - 1) 0).num with hL
  set f : CPoly (ZMod p) := (F.map Rat.num).map φ with hfdef
  set gs : List (CPoly (ZMod p)) := gsZ.map fun g ↦ g.map φ with hgs
  set pts := ptsFor F (e + 1) with hpts
  set ptsQ := pts.map fun a : ℤ ↦ (a : ℚ) with hptsQ
  set vs := pts.map fun a : ℤ ↦ |(L : ℚ) * evalC F (a : ℚ)| with hvs
  have hfpoly : toPoly f = (polyZ F).map φ := toPoly_mapL _ _
  have htr : trim f ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen; omega
  have hf0 : toPoly f ≠ 0 := fun h0 ↦ htr ((trim_eq_nil_iff f).mpr h0)
  have hfdeg : (toPoly f).natDegree = F.length - 1 := by
    have := length_trim htr
    omega
  have hFZ0 : polyZ F ≠ 0 := fun h0 ↦ hf0 (by rw [hfpoly, h0, Polynomial.map_zero])
  have hF0 : toPoly F ≠ 0 := fun h0 ↦ hFZ0
    ((Polynomial.map_eq_zero_iff (RingHom.injective_int (Int.castRingHom ℚ))).mp
      (by rw [polyZ_map F hint, h0]))
  -- the leading coefficient
  have hLcoeff : (polyZ F).coeff (F.length - 1) = L := by
    rw [polyZ, coeff_toPoly, hL, getD_map_zero Rat.num rfl]
  have hfc : (toPoly f).coeff (F.length - 1) = φ L := by rw [hfpoly, coeff_map, hLcoeff]
  have hφL : φ L ≠ 0 := by
    rw [← hfc, ← hfdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf0
  have hL0 : L ≠ 0 := fun h0 ↦ hφL (by rw [h0, map_zero])
  have hFZdeg : (polyZ F).natDegree = F.length - 1 := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [hLcoeff]; exact hL0))
    have := natDegree_toPoly_lt (F.map Rat.num)
    simpa [polyZ] using this
  have hFZlc : (polyZ F).leadingCoeff = L := by rw [leadingCoeff, hFZdeg, hLcoeff]
  -- an integral factor, scaled to the leading coefficient `L`
  rw [← polyZ_map F hint] at hg
  obtain ⟨G, ⟨H, hGH⟩, hGdeg⟩ := exists_int_factor hFZ0 hg
  have hG0 : G ≠ 0 := fun h0 ↦ hFZ0 (by rw [hGH, h0, zero_mul])
  have hH0 : H ≠ 0 := fun h0 ↦ hFZ0 (by rw [hGH, h0, mul_zero])
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = H.leadingCoeff := ⟨_, rfl⟩
  have hlc : G.leadingCoeff * c = L := by rw [hc, ← leadingCoeff_mul, ← hGH, hFZlc]
  have hc0 : c ≠ 0 := by rw [hc]; exact leadingCoeff_ne_zero.mpr hH0
  obtain ⟨Gs, hGs⟩ : ∃ Gs : ℤ[X], Gs = C c * G := ⟨_, rfl⟩
  have hGs0 : Gs ≠ 0 := by rw [hGs]; exact mul_ne_zero (C_ne_zero.mpr hc0) hG0
  have hGsd : Gs.natDegree = e := by rw [hGs, natDegree_C_mul hc0, hGdeg, hge]
  have hGslc : Gs.leadingCoeff = L := by
    rw [hGs, leadingCoeff_mul, leadingCoeff_C, mul_comm, hlc]
  have hφc : φ c ≠ 0 := fun h0 ↦ hφL (by rw [← hlc, map_mul, h0, mul_zero])
  have hGslcφ : (Gs.map φ).leadingCoeff = φ L := by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero φ (by rw [hGslc]; exact hφL), hGslc]
  -- the factorisation modulo `p`
  have hprodP : toPoly f = C (φ L) * (gs.map toPoly).prod := by
    have := congrArg toPoly hprod
    rw [toPoly_trim, toPoly_trim, toPoly_smul, toPoly_prodL] at this
    exact this.symm
  have hgsirr : ∀ g' ∈ gs, Irreducible (toPoly g') := fun g' hg' ↦
    irrChk_sound p (by simp) g' (hirr g' hg')
  have hgsmon : ∀ g' ∈ gs, monicL g' = true := fun g' hg' ↦ by
    have := hirr g' hg'
    simp only [irrChk, Bool.and_eq_true] at this
    exact this.1.2
  have hdvd : G.map φ ∣ (gs.map toPoly).prod := by
    have h1 : G.map φ ∣ toPoly f := ⟨H.map φ, by rw [hfpoly, hGH, Polynomial.map_mul]⟩
    rw [hprodP] at h1
    exact (IsUnit.dvd_mul_left (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hφL))).mp h1
  obtain ⟨S, hS, hA⟩ := exists_sublist_of_dvd gs hgsirr (G.map φ) hdvd
  obtain ⟨hSm, hSd⟩ := prodL_monic S fun g' hg' ↦ hgsmon g' (hS.subset hg')
  obtain ⟨u, hu⟩ := hA
  have hGsφ : Gs.map φ = C (φ L) * (S.map toPoly).prod := by
    obtain ⟨a, ha⟩ : ∃ a : ZMod p, (↑u⁻¹ : (ZMod p)[X]) = C a :=
      ⟨_, eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit u⁻¹.isUnit)⟩
    have hGφ : G.map φ = C a * (S.map toPoly).prod := by
      rw [← hu, ← ha, mul_comm (G.map φ), ← mul_assoc, Units.inv_mul, one_mul]
    have h1 : Gs.map φ = C (φ c * a) * (S.map toPoly).prod := by
      rw [hGs, Polynomial.map_mul, map_C, hGφ, C_mul]
      ring
    have h2 : (Gs.map φ).leadingCoeff = φ c * a := by
      rw [h1, leadingCoeff_mul, leadingCoeff_C, hSm.leadingCoeff, mul_one]
    have h3 : φ c * a = φ L := h2.symm.trans hGslcφ
    rw [h1, h3]
  have hSsum : (S.map fun g ↦ g.length - 1).sum = e := by
    have h1 : (Gs.map φ).natDegree = e := by
      rw [natDegree_map_of_leadingCoeff_ne_zero φ (by rw [hGslc]; exact hφL), hGsd]
    rw [hGsφ, natDegree_C_mul hφL, hSd] at h1
    exact h1
  rcases hsub S (List.mem_sublists.mpr hS) with hne | hz
  · exact hne hSsum
  -- the bound on the coefficients of `Gs`
  have hplen : pts.length = e + 1 := ptsFor_length F hF0 (e + 1)
  have hnd : ptsQ.Nodup := (ptsFor_nodup F (e + 1)).map Int.cast_injective
  have hqlen : ptsQ.length = e + 1 := by rw [hptsQ, List.length_map, hplen]
  obtain ⟨vals, hvals⟩ : ∃ vals : List ℚ, vals = pts.map fun a : ℤ ↦ ((Gs.eval a : ℤ) : ℚ) :=
    ⟨_, rfl⟩
  have e1 : ∀ k (hk : k < pts.length), ptsQ.getD k 0 = ((pts[k] : ℤ) : ℚ) := fun k hk ↦ by
    rw [List.getD_eq_getElem _ _ (by rw [hqlen, ← hplen]; exact hk)]
    simp [hptsQ]
  have e2 : ∀ k (hk : k < pts.length), vals.getD k 0 = ((Gs.eval pts[k] : ℤ) : ℚ) :=
    fun k hk ↦ by
      rw [List.getD_eq_getElem _ _ (by rw [hvals, List.length_map]; exact hk)]
      simp [hvals]
  have e3 : ∀ k (hk : k < pts.length),
      vs.getD k 0 = |(L : ℚ) * evalC F ((pts[k] : ℤ) : ℚ)| := fun k hk ↦ by
    rw [List.getD_eq_getElem _ _ (by rw [hvs, List.length_map]; exact hk)]
    simp [hvs]
  have hinterp : toPoly (lagr ptsQ vals) = Gs.map (Int.castRingHom ℚ) := by
    have hcard : ptsQ.toFinset.card = e + 1 := by
      rw [List.toFinset_card_of_nodup hnd, hqlen]
    have hgnd : (toPoly (lagr ptsQ vals)).natDegree ≤ e := by
      have := natDegree_lagr ptsQ vals
      rw [hqlen, Nat.add_sub_cancel] at this
      exact this
    have hgdeg : (toPoly (lagr ptsQ vals)).degree < ptsQ.toFinset.card := by
      rw [hcard]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hgnd)
    have hGdeg' : (Gs.map (Int.castRingHom ℚ)).degree < ptsQ.toFinset.card := by
      rw [hcard, degree_map_eq_of_injective (RingHom.injective_int _), degree_eq_natDegree hGs0,
        hGsd]
      exact_mod_cast Nat.lt_succ_self e
    refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq _ hgdeg hGdeg' fun x hx ↦ ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    have hk' : k < pts.length := by rw [hplen, ← hqlen]; exact hk
    have := eval_lagr ptsQ vals hnd k hk
    rw [e2 k hk', List.getD_eq_getElem _ _ hk] at this
    have hx' : ptsQ[k] = ((pts[k] : ℤ) : ℚ) := by
      have := e1 k hk'
      rwa [List.getD_eq_getElem _ _ hk] at this
    rw [this, hx', eval_map]
    exact (Polynomial.eval₂_hom (Int.castRingHom ℚ) pts[k]).symm
  have hv : ∀ k < ptsQ.length, |vals.getD k 0| ≤ vs.getD k 0 := by
    intro k hk
    have hk' : k < pts.length := by rw [hplen, ← hqlen]; exact hk
    rw [e2 k hk', e3 k hk', evalC_polyZ F hint]
    have ha : (polyZ F).eval pts[k] ≠ 0 := by
      have := ptsFor_ne F (e + 1) (List.getElem_mem hk')
      rw [evalC_polyZ F hint] at this
      exact_mod_cast this
    have hd1 : Gs.eval pts[k] ∣ L * (polyZ F).eval pts[k] := by
      rw [hGs, eval_mul, eval_C, hGH, eval_mul]
      exact mul_dvd_mul (Dvd.intro_left _ hlc) (dvd_mul_right _ _)
    have h1 : |Gs.eval pts[k]| ≤ |L * (polyZ F).eval pts[k]| := by
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact_mod_cast Int.natAbs_le_of_dvd_ne_zero hd1 (mul_ne_zero hL0 ha)
    exact_mod_cast h1
  have hbound : ∀ i, |((Gs.coeff i : ℤ) : ℚ)| ≤ bdQ ptsQ vs := by
    intro i
    have := coeff_lagr_le ptsQ vals vs hv i
    rw [hinterp, coeff_map] at this
    simpa using this
  -- the symmetric lift recovers the coefficients
  have hcoef : ∀ i, (φ (Gs.coeff i)).valMinAbs = Gs.coeff i := by
    intro i
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rw [ZMod.valMinAbs_spec]
    refine ⟨eq_intCast φ _, ?_⟩
    have h2' : (2 : ℚ) * |((Gs.coeff i : ℤ) : ℚ)| < (p : ℚ) :=
      lt_of_le_of_lt (by linarith [hbound i]) hbd
    have h3 : 2 * |Gs.coeff i| < (p : ℤ) := by exact_mod_cast h2'
    have h5 := le_abs_self (Gs.coeff i)
    have h6 := neg_abs_le (Gs.coeff i)
    rw [Set.mem_Ioc]
    constructor <;> linarith
  have hlist : toPoly (smul (φ L) (S.foldr mul [1])) = Gs.map φ := by
    rw [toPoly_smul, toPoly_prodL, hGsφ]
  have hcand : toPoly (candQ p L S) = Gs.map (Int.castRingHom ℚ) := by
    ext i
    rw [candQ, coeff_toPoly, getD_map_zero _ (by simp), ← coeff_toPoly, hlist, coeff_map, hcoef,
      coeff_map]
    rfl
  have hGsQ0 : Gs.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hGs0
  have hdvdQ : toPoly (candQ p L S) ∣ toPoly F := by
    rw [hcand, ← polyZ_map F hint, hGH, hGs, Polynomial.map_mul, Polynomial.map_mul, map_C]
    exact (IsUnit.mul_left_dvd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      (by simpa using hc0)))).mpr (dvd_mul_right _ _)
  have hr0 : toPoly (divMod F (candQ p L S)).2 = 0 := by
    have hspec := divMod_spec F (candQ p L S)
    refine toPoly_eq_zero_of_dvd_of_degree_lt ?_
      (divMod_degree_lt F _ (by rw [hcand]; exact hGsQ0))
    have : toPoly (divMod F (candQ p L S)).2 =
        toPoly F - toPoly (divMod F (candQ p L S)).1 * toPoly (candQ p L S) := by
      rw [hspec]; ring
    rw [this]
    exact dvd_sub hdvdQ (dvd_mul_left _ _)
  rw [(isZero_iff _).mpr hr0] at hz
  cases hz

end Test

/-! ### The search for the factorisation modulo `p` (untrusted) -/

section Search

variable {R : Type*} [Field R] [DecidableEq R]

/-- The monic multiple. -/
def mkMonic (g : CPoly R) : CPoly R :=
  let t := trim g
  smul (t.getLastD 1)⁻¹ t

/-- The distinct-degree pieces `(d, h_d)` of a squarefree `f` (`w = X^{p^{d-1}} mod f`). -/
def ddfU (p : ℕ) (f : CPoly R) : ℕ → ℕ → CPoly R → CPoly R → List (ℕ × CPoly R)
  | 0, _, _, cur => if (trim cur).length ≤ 1 then [] else [((trim cur).length - 1, mkMonic cur)]
  | n + 1, d, w, cur =>
    if (trim cur).length ≤ 1 then []
    else if (trim cur).length - 1 < 2 * d then [((trim cur).length - 1, mkMonic cur)]
    else
      let w' := powMod f w p
      let g := mkMonic (egcd cur (sub w' [0, 1])).1
      if (trim g).length ≤ 1 then ddfU p f n (d + 1) w' cur
      else (d, g) :: ddfU p f n (d + 1) w' (mkMonic (divMod cur g).1)

/-- Equal-degree splitting (`p` odd): the factors of degree `d` of a product `h` of such. -/
def edfU (p d : ℕ) : ℕ → ℕ → CPoly R → List (CPoly R)
  | 0, _, h => [h]
  | k + 1, a, h =>
    if (trim h).length - 1 ≤ d then [h]
    else
      let w := powMod h [(a : R), 1] ((p ^ d - 1) / 2)
      let g := mkMonic (egcd h (sub w [1])).1
      let dg := (trim g).length - 1
      if 0 < dg ∧ dg < (trim h).length - 1 then
        edfU p d k (a + 1) g ++ edfU p d k (a + 1) (mkMonic (divMod h g).1)
      else edfU p d k (a + 1) h

/-- The monic irreducible factors of a squarefree `f` (untrusted). -/
def factorU (p : ℕ) (f : CPoly R) : List (CPoly R) :=
  let f1 := mkMonic f
  (ddfU p f1 f1.length 1 [0, 1] f1).flatMap fun dh ↦ edfU p dh.1 64 0 dh.2

end Search

/-! ### The Mersenne primes -/

theorem prime127 : (mersenne 127).Prime := lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem prime521 : (mersenne 521).Prime := lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem prime1279 : (mersenne 1279).Prime := lucas_lehmer_sufficiency _ (by simp) (by norm_num)

/-- The exponents of the primes `2^k − 1` used. -/
def bigExps : List ℕ := [127, 521, 1279]

/-- `bigPre` for the prime `2^k − 1`. -/
def preK (k : ℕ) (gsZ : List (List ℤ)) (F : CPoly ℚ) : Bool :=
  if k = 127 then haveI : Fact (mersenne 127).Prime := ⟨prime127⟩; bigPre (mersenne 127) gsZ F
  else if k = 521 then
    haveI : Fact (mersenne 521).Prime := ⟨prime521⟩; bigPre (mersenne 521) gsZ F
  else if k = 1279 then
    haveI : Fact (mersenne 1279).Prime := ⟨prime1279⟩; bigPre (mersenne 1279) gsZ F
  else false

/-- `bigDeg` for the prime `2^k − 1`. -/
def degK (k : ℕ) (gsZ : List (List ℤ)) (F : CPoly ℚ) (e : ℕ) : Bool :=
  if k = 127 then haveI : Fact (mersenne 127).Prime := ⟨prime127⟩; bigDeg (mersenne 127) gsZ F e
  else if k = 521 then
    haveI : Fact (mersenne 521).Prime := ⟨prime521⟩; bigDeg (mersenne 521) gsZ F e
  else if k = 1279 then
    haveI : Fact (mersenne 1279).Prime := ⟨prime1279⟩; bigDeg (mersenne 1279) gsZ F e
  else false

/-- **No factor of degree `e`**, for each of the primes. -/
theorem bigK_sound (k : ℕ) (gsZ : List (List ℤ)) (F : CPoly ℚ) (e : ℕ)
    (hpre : preK k gsZ F = true) (hdeg : degK k gsZ F e = true) (g : ℚ[X])
    (hg : g ∣ toPoly F) : g.natDegree ≠ e := by
  unfold preK at hpre
  unfold degK at hdeg
  split_ifs at hpre hdeg
  · haveI : Fact (mersenne 127).Prime := ⟨prime127⟩
    exact big_sound (mersenne 127) gsZ F e hpre hdeg g hg
  · haveI : Fact (mersenne 521).Prime := ⟨prime521⟩
    exact big_sound (mersenne 521) gsZ F e hpre hdeg g hg
  · haveI : Fact (mersenne 1279).Prime := ⟨prime1279⟩
    exact big_sound (mersenne 1279) gsZ F e hpre hdeg g hg

/-- The factors of `F` modulo `p`, as integer lists (untrusted). -/
def facP (p : ℕ) [Fact p.Prime] (F : CPoly ℚ) : List (List ℤ) :=
  (factorU p ((F.map Rat.num).map (Int.castRingHom (ZMod p)))).map fun g ↦
    g.map fun a ↦ (a.val : ℤ)

/-- The factors modulo `2^k − 1`, and whether the bounds hold for the degrees `≤ n / 2` (with
at most `14` factors, to keep the number of sublists small). -/
def tryK (k : ℕ) (F : CPoly ℚ) : Option (ℕ × List (List ℤ)) :=
  if k = 127 then
    haveI : Fact (mersenne 127).Prime := ⟨prime127⟩
    if (List.range ((F.length - 1) / 2)).all fun e ↦ bigBnd (mersenne 127) F (e + 1) then
      let gs := facP (mersenne 127) F
      if gs.length ≤ 14 then some (k, gs) else none
    else none
  else if k = 521 then
    haveI : Fact (mersenne 521).Prime := ⟨prime521⟩
    if (List.range ((F.length - 1) / 2)).all fun e ↦ bigBnd (mersenne 521) F (e + 1) then
      let gs := facP (mersenne 521) F
      if gs.length ≤ 14 then some (k, gs) else none
    else none
  else if k = 1279 then
    haveI : Fact (mersenne 1279).Prime := ⟨prime1279⟩
    if (List.range ((F.length - 1) / 2)).all fun e ↦ bigBnd (mersenne 1279) F (e + 1) then
      let gs := facP (mersenne 1279) F
      if gs.length ≤ 14 then some (k, gs) else none
    else none
  else none

/-- The prime and the factorisation used for `F` (untrusted; `(0, [])` if none). -/
def bigData (F : CPoly ℚ) : ℕ × List (List ℤ) :=
  if F.all (fun q ↦ q.den == 1) && decide (2 ≤ F.length) then
    (bigExps.findSome? fun k ↦ tryK k F).getD (0, [])
  else (0, [])

end BigPrime

end CPoly
