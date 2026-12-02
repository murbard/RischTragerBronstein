import RischTragerBronstein.Mixed.ExpSumRdePoly

/-!
# The parametric Laurent recursion over `C(x)(v)`, `v = exp p(x)`

`y′ + χ y = a_s + K a_t` with `χ = ∑_{k ≤ d} S_k vᵏ` (`d ≥ 1`, `S_k` polynomials in `x`), the
coefficients `a_s = ∑ N_{s,k} vᵏ / δ_s`, `a_t = ∑ N_{t,k} vᵏ / δ_t` and a constant `K`. When
`S₀ + r p′ ≠ 0` for the negative integers `r`, a solution `y ∈ C(x)(v)` is a polynomial
`∑ zₖ vᵏ` (`Differential.XB.rde_poly_expBase`) whose coefficients are determined from the top:
the equation of the degree `k = i + d` gives
`z_i = (B_k − z_k′ − k p′ z_k − ∑_{j < d} S_j z_{k−j}) / S_d`,
affine in `K` (`lauL`: rational functions over `ℚ(i)` as numerator and denominator, `RF`, and
affine forms `a + K b`, `AF`). The equations of the degrees `k < d` are then identities
`U_k + K W_k = 0` between polynomials over `ℚ(i)` (`lauCons`), which hold for every solution
(**`Uni.lauCons_spec`**). No constant `K` satisfies one of them (`noK`) ⟹ no solution for any
constant: `x eˣ cos(eˣ) + x cos(eˣ + 1)`, `χ = i v`, `S₀ = 0` (the edge rule needs `S₀ ≠ 0`).
A `K` that satisfies them is the candidate of the conditional rule:
`x e²ˣ cos(eˣ) + cos(eˣ + 1)` is elementary only for `K = 1`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace Uni

open CPoly

section RF

variable {R : Type*} [Field R] [DecidableEq R]

/-- A rational function: numerator and denominator. -/
abbrev RF (R : Type*) := CPoly R × CPoly R

/-- An affine form `a + K b` in one constant `K`. -/
abbrev AF (R : Type*) := RF R × RF R

def rfZ : RF R := ([], [1])
def rfAdd (a b : RF R) : RF R :=
  (CPoly.add (CPoly.mul a.1 b.2) (CPoly.mul b.1 a.2), CPoly.mul a.2 b.2)
def rfSub (a b : RF R) : RF R :=
  (CPoly.sub (CPoly.mul a.1 b.2) (CPoly.mul b.1 a.2), CPoly.mul a.2 b.2)
def rfMul (P : CPoly R) (a : RF R) : RF R := (CPoly.mul P a.1, a.2)
def rfDiv (P : CPoly R) (a : RF R) : RF R := (a.1, CPoly.mul a.2 P)
def rfDer (a : RF R) : RF R :=
  (CPoly.sub (CPoly.mul (CPoly.deriv a.1) a.2) (CPoly.mul a.1 (CPoly.deriv a.2)),
    CPoly.mul a.2 a.2)

def afZ : AF R := (rfZ, rfZ)
def afAdd (a b : AF R) : AF R := (rfAdd a.1 b.1, rfAdd a.2 b.2)
def afSub (a b : AF R) : AF R := (rfSub a.1 b.1, rfSub a.2 b.2)
def afMul (P : CPoly R) (a : AF R) : AF R := (rfMul P a.1, rfMul P a.2)
def afDiv (P : CPoly R) (a : AF R) : AF R := (rfDiv P a.1, rfDiv P a.2)
def afDer (a : AF R) : AF R := (rfDer a.1, rfDer a.2)

/-- `∑_{j < n} g j`. -/
def afSumN (g : ℕ → AF R) : ℕ → AF R
  | 0 => afZ
  | n + 1 => afAdd (afSumN g n) (g n)

/-- The right-hand side at the degree `k`: `N_{s,k}/δ_s + K N_{t,k}/δ_t`. -/
def bAt (us wt : List (CPoly R) × CPoly R) (k : ℕ) : AF R :=
  ((us.1.getD k [], us.2), (wt.1.getD k [], wt.2))

/-- The coefficient `z_i` from the equation of the degree `i + d`. -/
def lauStep (p' : CPoly R) (S : List (CPoly R)) (us wt : List (CPoly R) × CPoly R) (d : ℕ)
    (Zf : ℕ → AF R) (i : ℕ) : AF R :=
  afDiv (S.getD d [])
    (afSub (afSub (afSub (bAt us wt (i + d)) (afDer (Zf (i + d))))
      (afMul (CPoly.smul ((i + d : ℕ) : R) p') (Zf (i + d))))
      (afSumN (fun j ↦ afMul (S.getD j []) (Zf (i + d - j))) d))

/-- The coefficient `z_i` read from the list of the computed coefficients, `0` from `c` on. -/
def zAt (L : List (AF R)) (c i : ℕ) : AF R := if i < c then L.getD (c - 1 - i) afZ else afZ

/-- The coefficients `z_{c−1}, …, z_{c−m}`. -/
def lauL (p' : CPoly R) (S : List (CPoly R)) (us wt : List (CPoly R) × CPoly R) (d c : ℕ) :
    ℕ → List (AF R)
  | 0 => []
  | m + 1 => lauL p' S us wt d c m ++
      [lauStep p' S us wt d (zAt (lauL p' S us wt d c m) c) (c - 1 - m)]

/-- The equation of the degree `k`, minus its right-hand side. -/
def lauR (p' : CPoly R) (S : List (CPoly R)) (us wt : List (CPoly R) × CPoly R) (d : ℕ)
    (Zf : ℕ → AF R) (k : ℕ) : AF R :=
  afSub (afAdd (afAdd (afDer (Zf k)) (afMul (CPoly.smul (k : R) p') (Zf k)))
    (afSumN (fun j ↦ if j ≤ k then afMul (S.getD j []) (Zf (k - j)) else afZ) (d + 1)))
    (bAt us wt k)

/-- **The conditions**: for every degree `k < d`, the pair `(U_k, W_k)` of polynomials with
`U_k + K W_k = 0` for every solution. -/
def lauCons (p' : CPoly R) (S : List (CPoly R)) (us wt : List (CPoly R) × CPoly R) :
    List (CPoly R × CPoly R) :=
  (List.range (S.length - 1)).map fun k ↦
    let c := max us.1.length wt.1.length - (S.length - 1)
    let r := lauR p' S us wt (S.length - 1)
      (zAt (lauL p' S us wt (S.length - 1) c c) c) k
    (CPoly.mul r.1.1 r.2.2, CPoly.mul r.2.1 r.1.2)

lemma lauL_length (p' : CPoly R) (S : List (CPoly R)) (us wt : List (CPoly R) × CPoly R)
    (d c : ℕ) : ∀ m, (lauL p' S us wt d c m).length = m
  | 0 => rfl
  | m + 1 => by rw [lauL, List.length_append, lauL_length p' S us wt d c m]; rfl

end RF

section Val

variable {R : Type*} [Field R] [DecidableEq R] {E : Type*} [Field E] [Differential E]
variable (ι : R →+* E) (x : E)

/-- The value of a polynomial. -/
noncomputable def evP (P : CPoly R) : E := eval₂ ι x (toPoly P)

noncomputable def evRF (a : RF R) : E := evP ι x a.1 / evP ι x a.2

def dnRF (a : RF R) : Prop := evP ι x a.2 ≠ 0

noncomputable def evAF (K : E) (a : AF R) : E := evRF ι x a.1 + K * evRF ι x a.2

def dnAF (a : AF R) : Prop := dnRF ι x a.1 ∧ dnRF ι x a.2

lemma evP_mul (P Q : CPoly R) : evP ι x (CPoly.mul P Q) = evP ι x P * evP ι x Q := by
  simp [evP, eval₂_mul]

lemma evP_add (P Q : CPoly R) : evP ι x (CPoly.add P Q) = evP ι x P + evP ι x Q := by
  simp [evP, eval₂_add]

lemma evP_sub (P Q : CPoly R) : evP ι x (CPoly.sub P Q) = evP ι x P - evP ι x Q := by
  simp [evP, eval₂_sub]

lemma evP_smul (r : R) (P : CPoly R) : evP ι x (CPoly.smul r P) = ι r * evP ι x P := by
  simp [evP, eval₂_mul, eval₂_C]

lemma evP_deriv (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1) (P : CPoly R) :
    evP ι x (CPoly.deriv P) = (evP ι x P)′ := by
  rw [evP, evP, toPoly_deriv, deriv_eval₂_const ι hι x hx]

lemma rfZ_dn : dnRF ι x (rfZ : RF R) := by simp [dnRF, rfZ, evP]

lemma rfZ_val : evRF ι x (rfZ : RF R) = 0 := by simp [evRF, rfZ, evP]

lemma rfAdd_val (a b : RF R) (ha : dnRF ι x a) (hb : dnRF ι x b) :
    dnRF ι x (rfAdd a b) ∧ evRF ι x (rfAdd a b) = evRF ι x a + evRF ι x b := by
  unfold dnRF at *
  refine ⟨by rw [rfAdd, evP_mul]; exact mul_ne_zero ha hb, ?_⟩
  simp only [evRF, rfAdd, evP_mul, evP_add]
  field_simp

lemma rfSub_val (a b : RF R) (ha : dnRF ι x a) (hb : dnRF ι x b) :
    dnRF ι x (rfSub a b) ∧ evRF ι x (rfSub a b) = evRF ι x a - evRF ι x b := by
  unfold dnRF at *
  refine ⟨by rw [rfSub, evP_mul]; exact mul_ne_zero ha hb, ?_⟩
  simp only [evRF, rfSub, evP_mul, evP_sub]
  field_simp

lemma rfMul_val (P : CPoly R) (a : RF R) (ha : dnRF ι x a) :
    dnRF ι x (rfMul P a) ∧ evRF ι x (rfMul P a) = evP ι x P * evRF ι x a := by
  unfold dnRF at *
  refine ⟨ha, ?_⟩
  simp only [evRF, rfMul, evP_mul]
  ring

lemma rfDiv_val (P : CPoly R) (hP : evP ι x P ≠ 0) (a : RF R) (ha : dnRF ι x a) :
    dnRF ι x (rfDiv P a) ∧ evRF ι x (rfDiv P a) = evRF ι x a / evP ι x P := by
  unfold dnRF at *
  refine ⟨by rw [rfDiv, evP_mul]; exact mul_ne_zero ha hP, ?_⟩
  simp only [evRF, rfDiv, evP_mul]
  field_simp

lemma rfDer_val (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1) (a : RF R) (ha : dnRF ι x a) :
    dnRF ι x (rfDer a) ∧ evRF ι x (rfDer a) = (evRF ι x a)′ := by
  unfold dnRF at *
  refine ⟨by rw [rfDer, evP_mul]; exact mul_ne_zero ha ha, ?_⟩
  simp only [evRF, rfDer, evP_mul, evP_sub, evP_deriv ι x hι hx]
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

lemma afZ_dn : dnAF ι x (afZ : AF R) := ⟨rfZ_dn ι x, rfZ_dn ι x⟩

lemma afZ_val (K : E) : evAF ι x K (afZ : AF R) = 0 := by
  simp [evAF, afZ, rfZ_val]

lemma afAdd_val (K : E) (a b : AF R) (ha : dnAF ι x a) (hb : dnAF ι x b) :
    dnAF ι x (afAdd a b) ∧ evAF ι x K (afAdd a b) = evAF ι x K a + evAF ι x K b := by
  obtain ⟨h1, e1⟩ := rfAdd_val ι x a.1 b.1 ha.1 hb.1
  obtain ⟨h2, e2⟩ := rfAdd_val ι x a.2 b.2 ha.2 hb.2
  refine ⟨⟨h1, h2⟩, ?_⟩
  simp only [evAF, afAdd, e1, e2]
  ring

lemma afSub_val (K : E) (a b : AF R) (ha : dnAF ι x a) (hb : dnAF ι x b) :
    dnAF ι x (afSub a b) ∧ evAF ι x K (afSub a b) = evAF ι x K a - evAF ι x K b := by
  obtain ⟨h1, e1⟩ := rfSub_val ι x a.1 b.1 ha.1 hb.1
  obtain ⟨h2, e2⟩ := rfSub_val ι x a.2 b.2 ha.2 hb.2
  refine ⟨⟨h1, h2⟩, ?_⟩
  simp only [evAF, afSub, e1, e2]
  ring

lemma afMul_val (K : E) (P : CPoly R) (a : AF R) (ha : dnAF ι x a) :
    dnAF ι x (afMul P a) ∧ evAF ι x K (afMul P a) = evP ι x P * evAF ι x K a := by
  obtain ⟨h1, e1⟩ := rfMul_val ι x P a.1 ha.1
  obtain ⟨h2, e2⟩ := rfMul_val ι x P a.2 ha.2
  refine ⟨⟨h1, h2⟩, ?_⟩
  simp only [evAF, afMul, e1, e2]
  ring

lemma afDiv_val (K : E) (P : CPoly R) (hP : evP ι x P ≠ 0) (a : AF R) (ha : dnAF ι x a) :
    dnAF ι x (afDiv P a) ∧ evAF ι x K (afDiv P a) = evAF ι x K a / evP ι x P := by
  obtain ⟨h1, e1⟩ := rfDiv_val ι x P hP a.1 ha.1
  obtain ⟨h2, e2⟩ := rfDiv_val ι x P hP a.2 ha.2
  refine ⟨⟨h1, h2⟩, ?_⟩
  simp only [evAF, afDiv, e1, e2]
  ring

lemma afDer_val (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1) (K : E) (hK : K′ = 0) (a : AF R)
    (ha : dnAF ι x a) :
    dnAF ι x (afDer a) ∧ evAF ι x K (afDer a) = (evAF ι x K a)′ := by
  obtain ⟨h1, e1⟩ := rfDer_val ι x hι hx a.1 ha.1
  obtain ⟨h2, e2⟩ := rfDer_val ι x hι hx a.2 ha.2
  refine ⟨⟨h1, h2⟩, ?_⟩
  simp only [evAF, afDer, e1, e2]
  rw [map_add, Derivation.leibniz, hK]
  simp

lemma afSumN_val (K : E) (g : ℕ → AF R) (n : ℕ) (hg : ∀ j < n, dnAF ι x (g j)) :
    dnAF ι x (afSumN g n) ∧
      evAF ι x K (afSumN g n) = ∑ j ∈ Finset.range n, evAF ι x K (g j) := by
  induction n with
  | zero => exact ⟨afZ_dn ι x, by simp [afSumN, afZ_val]⟩
  | succ n ih =>
    obtain ⟨h1, e1⟩ := ih fun j hj ↦ hg j (by omega)
    obtain ⟨h2, e2⟩ := afAdd_val ι x K _ _ h1 (hg n (by omega))
    exact ⟨h2, by rw [afSumN, e2, e1, Finset.sum_range_succ]⟩

end Val

section Spec

variable {R : Type} [Field R] [DecidableEq R] [CharZero R] {E : Type} [Field E] [Differential E]
  [CharZero E]

set_option maxHeartbeats 3200000 in
-- the coefficients from the top, then the equations of the low degrees
/-- **The conditions of the Laurent recursion hold for every solution**: if
`y′ + χ y = a_s + K a_t` has a solution `y ∈ C(x)(v)`, `K` a constant, then every pair
`(U, W)` of `lauCons` has `U + K W = 0` coefficient by coefficient. -/
theorem lauCons_spec (ι : R →+* E) (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1)
    (v lv : E) (hv0 : v ≠ 0) (hv : v′ = lv * v) (p' : CPoly R) (hlv : lv = evP ι x p')
    (hl0 : lv ≠ 0) (inj : ∀ P : R[X], eval₂ ι x P = 0 → P = 0)
    (S : List (CPoly R)) (hd : 0 < S.length - 1)
    (hSd : evP ι x (S.getD (S.length - 1) []) ≠ 0)
    (hg : ∀ r : ℤ, r < 0 → evP ι x (S.getD 0 []) + (r : E) * lv ≠ 0)
    (us wt : List (CPoly R) × CPoly R) (hu0 : evP ι x us.2 ≠ 0) (hw0 : evP ι x wt.2 ≠ 0)
    (K : E) (hK : K′ = 0) (y : E) (hy : y ∈ Fl x [v])
    (h : y′ + XB.hsum v (S.map (evP ι x)) * y =
      XB.hsum v (lcomb (evP ι x us.2)⁻¹ (K * (evP ι x wt.2)⁻¹) (us.1.map (evP ι x))
        (wt.1.map (evP ι x))))
    (UW : CPoly R × CPoly R) (hUW : UW ∈ lauCons p' S us wt) (i : ℕ) :
    ι (UW.1.getD i 0) + K * ι (UW.2.getD i 0) = 0 := by
  classical
  obtain ⟨d, hddef⟩ : ∃ d, d = S.length - 1 := ⟨_, rfl⟩
  rw [← hddef] at hd hSd
  obtain ⟨c, hcdef⟩ : ∃ c, c = max us.1.length wt.1.length - d := ⟨_, rfl⟩
  have hev : ∀ l : List (CPoly R), ∀ k, (l.map (evP ι x)).getD k 0 = evP ι x (l.getD k []) :=
    fun l k ↦ getD_map_ev ι x l k
  have hPX : ∀ P : CPoly R, evP ι x P ∈ XP.PX x := fun P ↦ eval₂_mem_PX ι hι x _
  have hFl : ∀ P : CPoly R, evP ι x P ∈ Fl x [] := fun P ↦ XP.PX_le_Fl x [] (hPX P)
  obtain ⟨cs, hcsdef⟩ : ∃ cs : List E, cs = lcomb (evP ι x us.2)⁻¹ (K * (evP ι x wt.2)⁻¹)
      (us.1.map (evP ι x)) (wt.1.map (evP ι x)) := ⟨_, rfl⟩
  rw [← hcsdef] at h
  have hcs : ∀ z ∈ cs, z ∈ Fl x [] := by
    rw [hcsdef]
    refine mem_lcomb _ _ _ (inv_mem (hFl _))
      (mul_mem (const_mem_Fl x [] hK) (inv_mem (hFl _))) _ _ ?_ ?_
    · intro z hz
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hz
      exact hFl _
    · intro z hz
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hz
      exact hFl _
  have hcsk : ∀ k, cs.getD k 0 = evAF ι x K (bAt us wt k) := fun k ↦ by
    rw [hcsdef, getD_lcomb, hev, hev]
    simp only [evAF, bAt, evRF]
    ring
  have hbdn : ∀ k, dnAF ι x (bAt us wt k) := fun k ↦ ⟨hu0, hw0⟩
  have hcslen : cs.length = max us.1.length wt.1.length := by
    rw [hcsdef, length_lcomb, List.length_map, List.length_map]
  -- the solution is a polynomial in `v`
  obtain ⟨zs, -, hz0, hzeq⟩ := XB.rde_poly_expBase x hx v lv hv0 hv
    (by rw [hlv]; exact hPX _) hl0 (S.map (evP ι x))
    (fun q hq ↦ by
      obtain ⟨P, -, rfl⟩ := List.mem_map.mp hq
      exact hPX _) d (by rw [List.length_map]; omega)
    (by rw [hev]; exact hSd) (by omega)
    (fun r hr ↦ by rw [hev]; exact hg r hr) y hy cs hcs h
  have hzc : ∀ k, c ≤ k → zs k = 0 := fun k hk ↦ hz0 k (by rw [hcslen]; omega)
  -- the computed coefficients are the coefficients of the solution
  have hstep : ∀ (Zf : ℕ → AF R) (i : ℕ), (∀ j, i < j → dnAF ι x (Zf j) ∧
      evAF ι x K (Zf j) = zs j) →
      dnAF ι x (lauStep p' S us wt d Zf i) ∧ evAF ι x K (lauStep p' S us wt d Zf i) = zs i := by
    intro Zf i hZ
    have hk := hZ (i + d) (by omega)
    have hsum := afSumN_val ι x K (fun j ↦ afMul (S.getD j []) (Zf (i + d - j))) d
      (fun j hj ↦ (afMul_val ι x K _ _ (hZ (i + d - j) (by omega)).1).1)
    beta_reduce at hsum
    obtain ⟨d1, e1⟩ := afDer_val ι x hι hx K hK _ hk.1
    obtain ⟨d2, e2⟩ := afSub_val ι x K _ _ (hbdn (i + d)) d1
    obtain ⟨d3, e3⟩ := afMul_val ι x K (CPoly.smul ((i + d : ℕ) : R) p') _ hk.1
    obtain ⟨d4, e4⟩ := afSub_val ι x K _ _ d2 d3
    obtain ⟨d5, e5⟩ := afSub_val ι x K _ _ d4 hsum.1
    obtain ⟨d6, e6⟩ := afDiv_val ι x K _ hSd _ d5
    refine ⟨d6, ?_⟩
    rw [lauStep, e6, e5, e4, e3, e2, e1, hsum.2, hk.2, ← hcsk, evP_smul, map_natCast]
    have hs : ∑ j ∈ Finset.range d, evAF ι x K (afMul (S.getD j []) (Zf (i + d - j))) =
        ∑ j ∈ Finset.range d, evP ι x (S.getD j []) * zs (i + d - j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [(afMul_val ι x K _ _ (hZ (i + d - j) (by
          have := Finset.mem_range.mp hj
          omega)).1).2, (hZ (i + d - j) (by
          have := Finset.mem_range.mp hj
          omega)).2]
    rw [hs]
    have heq := hzeq (i + d)
    have hs2 : ∑ j ∈ Finset.range d,
        (if j ≤ i + d then (S.map (evP ι x)).getD j 0 * zs (i + d - j) else 0) =
        ∑ j ∈ Finset.range d, evP ι x (S.getD j []) * zs (i + d - j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [if_pos (by
          have := Finset.mem_range.mp hj
          omega), hev]
    rw [Finset.sum_range_succ, hs2, if_pos (show d ≤ i + d by omega), Nat.add_sub_cancel, hev,
      hlv] at heq
    push_cast at heq ⊢
    field_simp
    linear_combination -heq
  have hmain : ∀ m, m ≤ c → ∀ i, c - m ≤ i →
      dnAF ι x (zAt (lauL p' S us wt d c m) c i) ∧
        evAF ι x K (zAt (lauL p' S us wt d c m) c i) = zs i := by
    intro m
    induction m with
    | zero =>
      intro _ i hi
      rw [zAt, if_neg (by omega), hzc i (by omega)]
      exact ⟨afZ_dn ι x, afZ_val ι x K⟩
    | succ m ih =>
      intro hm i hi
      by_cases hic : c ≤ i
      · rw [zAt, if_neg (by omega), hzc i hic]
        exact ⟨afZ_dn ι x, afZ_val ι x K⟩
      have hlen := lauL_length p' S us wt d c m
      rcases Nat.lt_or_ge i (c - m) with hlt | hge
      · -- the new coefficient
        have hi' : i = c - 1 - m := by omega
        have hz : zAt (lauL p' S us wt d c (m + 1)) c i =
            lauStep p' S us wt d (zAt (lauL p' S us wt d c m) c) (c - 1 - m) := by
          rw [zAt, if_pos (by omega), lauL, List.getD_append_right _ _ _ _ (by omega),
            show c - 1 - i - (lauL p' S us wt d c m).length = 0 by omega]
          rfl
        rw [hz, hi']
        exact hstep _ _ fun j hj ↦ ih (by omega) j (by omega)
      · have hz : zAt (lauL p' S us wt d c (m + 1)) c i = zAt (lauL p' S us wt d c m) c i := by
          rw [zAt, zAt, if_pos (by omega), if_pos (by omega), lauL,
            List.getD_append _ _ _ _ (by omega)]
        rw [hz]
        exact ih (by omega) i hge
  have hall : ∀ i, dnAF ι x (zAt (lauL p' S us wt d c c) c i) ∧
      evAF ι x K (zAt (lauL p' S us wt d c c) c i) = zs i :=
    fun i ↦ hmain c le_rfl i (by omega)
  -- the equations of the low degrees
  unfold lauCons at hUW
  rw [← hddef] at hUW
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hUW
  simp only
  rw [← hcdef]
  obtain ⟨r, hrdef⟩ : ∃ r : AF R, r = lauR p' S us wt d (zAt (lauL p' S us wt d c c) c) k :=
    ⟨_, rfl⟩
  rw [← hrdef]
  have hsum := afSumN_val ι x K (fun j ↦ if j ≤ k then afMul (S.getD j [])
      (zAt (lauL p' S us wt d c c) c (k - j)) else afZ) (d + 1)
    (fun j _ ↦ by
      split_ifs
      · exact (afMul_val ι x K _ _ (hall (k - j)).1).1
      · exact afZ_dn ι x)
  beta_reduce at hsum
  obtain ⟨d1, e1⟩ := afDer_val ι x hι hx K hK _ (hall k).1
  obtain ⟨d3, e3⟩ := afMul_val ι x K (CPoly.smul (k : R) p') _ (hall k).1
  obtain ⟨d4, e4⟩ := afAdd_val ι x K _ _ d1 d3
  obtain ⟨d5, e5⟩ := afAdd_val ι x K _ _ d4 hsum.1
  obtain ⟨d6, e6⟩ := afSub_val ι x K _ _ d5 (hbdn k)
  have hr0 : evAF ι x K r = 0 := by
    rw [hrdef, lauR, e6, e5, e4, e3, e1, hsum.2, (hall k).2, ← hcsk, evP_smul, map_natCast]
    have hs : ∑ j ∈ Finset.range (d + 1), evAF ι x K (if j ≤ k then afMul (S.getD j [])
        (zAt (lauL p' S us wt d c c) c (k - j)) else afZ) =
        ∑ j ∈ Finset.range (d + 1),
          (if j ≤ k then (S.map (evP ι x)).getD j 0 * zs (k - j) else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by
        split_ifs
        · rw [(afMul_val ι x K _ _ (hall (k - j)).1).2, (hall (k - j)).2, hev]
        · exact afZ_val ι x K
    rw [hs, ← hzeq k, hlv]
    ring
  have d6' : dnAF ι x r := by rw [hrdef, lauR]; exact d6
  -- `U + K W = 0` with `U = r_a,num · r_b,den`, `W = r_b,num · r_a,den`
  have hlin : eval₂ ι x (toPoly (CPoly.mul r.1.1 r.2.2)) +
      K * eval₂ ι x (toPoly (CPoly.mul r.2.1 r.1.2)) = 0 := by
    have h1 := hr0
    simp only [evAF, evRF] at h1
    have ha := d6'.1
    have hb := d6'.2
    unfold dnRF at ha hb
    change evP ι x (CPoly.mul r.1.1 r.2.2) + K * evP ι x (CPoly.mul r.2.1 r.1.2) = 0
    rw [evP_mul, evP_mul]
    field_simp at h1
    linear_combination h1
  have h2 := coef_lin_zero ι hι x hx K hK _ _ hlin i
  rw [coeff_toPoly, coeff_toPoly] at h2
  exact h2

end Spec

end Uni
