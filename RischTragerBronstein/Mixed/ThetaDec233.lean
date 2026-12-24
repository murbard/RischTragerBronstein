import RischTragerBronstein.Mixed.ExactLin223
import RischTragerBronstein.Mixed.ThetaStruct233

/-!
# (a233) An exponential written as a curve `P(θ) = t`: the decision in the variable `θ`

`K ⊆ L` differential fields, `t′ = η t` transcendental over `K`, and `θ ∈ L` with
`A₀(θ) + c₁ t = 0` (`A₀ ∈ K[Y]`, `c₁ ∈ K` not zero): `t = P(θ)`, `L ⊇ K(θ)` and `θ` is
transcendental over `K` with `θ′ = Gn(θ)/Gd(θ)` (a223's `L223.gd`, `L223.gn`). For an integrand
`Fp(θ)`, a polynomial in `θ` over `K`:

* `thLoop` (not trusted): for `i = deg Fp, …, 1` the coefficient `bᵢ` of `θⁱ` of the polynomial
  part `W` solves the Risch equation `m_ν b′ + i n_{ν+1} b = [θ^{ν+i}](Gd Fp − Δ W)` over `K`;
* `thFin` (the checks): either the equation of some `i ≥ 1` has no solution (`none`), or
  `Gd Fp − Δ W = Gd · r` with `r ∈ K` (`some r`: `Fp(θ) = W(θ)′ + r`), or it is not of that form
  (`none`);
* **`th_E`**: with `some r`, `Fp(θ) = (W(θ))′ + r`;
* **`th_form`**: if `P` is irreducible and monic over `K` and `Fp(θ) = ∑ cᵢ uᵢ′/uᵢ + v′` with
  `uᵢ, v ∈ K(θ)` and constants `cᵢ ∈ K`, the answer is `some r` and
  `r = b₀′ + ∑ cᵢ eᵢ′/eᵢ + γ η` with `b₀, eᵢ ∈ K` and a constant `γ` — a Liouville form over `K`
  of `r` (`η = a′` for `t = exp a`). This is the completeness direction of `Differential.theta_liouville`.

The solver `slv` of Risch equations over `K` is a parameter: only its refusals are trusted
(`slv i g = none` means `y′ + i (n_{ν+1}/m_ν) y = g` has no solution in `K`).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

namespace T233

section Codes

variable {α : Type} (O : COps α)

/-- The coefficients of index above `k` are zero. -/
def degLe (p : GPoly α) (k : ℕ) : Bool :=
  (List.range (p.length - (k + 1))).all fun j ↦ O.isZero (p.getD (k + 1 + j) O.zero)

/-- The data read off the curve. -/
structure TD (α : Type) where
  Pc : GPoly α
  Gd : GPoly α
  Gn : GPoly α
  Fp : GPoly α
  ν : ℕ
  n : ℕ
  mi : α

/-- **The gate**: `A₁ = c₁` a constant that is not zero, `t′ = w₁ t`, `Gd` and `Gn` coprime (a
Bezout identity, checked), their degrees, `P = −A₀/c₁` of degree `n ≥ 1`, and the integrand a
polynomial in `θ`. -/
def thGate (wl A0 A1 : GPoly α) (ND : L223.Fr α) : Option (TD α) :=
  match A1 with
  | [c1] =>
    let Gd := L223.gd O A0 [c1]
    let Gn := L223.gn O wl A0 [c1]
    let ν := (GPoly.trim O Gd).length - 1
    let Pc := GPoly.mul O [O.neg (O.inv c1)] A0
    let n := (GPoly.trim O Pc).length - 1
    let e := GPoly.egcd O Gd Gn
    let c := (GPoly.trim O e.1).getD 0 O.zero
    let d0 := ND.2.getD 0 O.zero
    if decide (wl.length ≤ 2) && O.isZero (wl.getD 0 O.zero) && !O.isZero c1 &&
        !GPoly.isZero O Gd && !O.isZero c &&
        GPoly.isZero O
          (GPoly.sub O (GPoly.add O (GPoly.mul O e.2.1 Gd) (GPoly.mul O e.2.2 Gn)) [c]) &&
        degLe O Gd ν && !O.isZero (Gd.getD ν O.zero) && degLe O Gn (ν + 1) &&
        decide (1 ≤ n) && !O.isZero (Pc.getD n O.zero) && degLe O Pc n &&
        degLe O ND.2 0 && !O.isZero d0 then
      some ⟨Pc, Gd, Gn, GPoly.mul O [O.inv d0] ND.1, ν, n, O.inv (Gd.getD ν O.zero)⟩
    else none
  | _ => none

/-- (not trusted) The coefficients of the polynomial part, from the top down; `some i`: the Risch
equation of `θⁱ` was refused. -/
def thLoop (slv : ℕ → α → Option α) (Gd Gn MFp : GPoly α) (ν : ℕ) (mi : α) :
    ℕ → GPoly α → GPoly α × Option ℕ
  | 0, W => (W, none)
  | i + 1, W =>
    let c := (GPoly.sub O MFp (L223.dl O Gd Gn W)).getD (ν + (i + 1)) O.zero
    if O.isZero c then thLoop slv Gd Gn MFp ν mi i W
    else
      match slv (i + 1) (O.mul c mi) with
      | none => (W, some (i + 1))
      | some b => thLoop slv Gd Gn MFp ν mi i (GPoly.add O W (GPoly.monomial O (i + 1) b))

/-- **The checks.** `some (W, some r)`: `Gd Fp − Δ W = Gd r`; `some (W, none)`: no Liouville form. -/
def thFin (slv : ℕ → α → Option α) (Gd Gn MFp : GPoly α) (ν : ℕ) (mi : α)
    (W : GPoly α) (st : Option ℕ) : Option (GPoly α × Option α) :=
  let R := GPoly.sub O MFp (L223.dl O Gd Gn W)
  match st with
  | some i =>
    if decide (1 ≤ i) && degLe O R (ν + i) &&
        (slv i (O.mul (R.getD (ν + i) O.zero) mi)).isNone then some (W, none)
    else none
  | none =>
    if degLe O R ν then
      if GPoly.isZero O (GPoly.sub O R (GPoly.mul O Gd [O.mul (R.getD ν O.zero) mi])) then
        some (W, some (O.mul (R.getD ν O.zero) mi))
      else some (W, none)
    else none

/-- **The decision in `θ`.** -/
def thRun (slv : TD α → ℕ → α → Option α) (wl A0 A1 : GPoly α) (ND : L223.Fr α) :
    Option (GPoly α × Option α) :=
  match thGate O wl A0 A1 ND with
  | none => none
  | some D =>
    let MFp := GPoly.mul O D.Gd D.Fp
    let Ws := thLoop O (slv D) D.Gd D.Gn MFp D.ν D.mi D.Fp.length []
    thFin O (slv D) D.Gd D.Gn MFp D.ν D.mi Ws.1 Ws.2

end Codes

section SemK

variable {α : Type} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K]
  (M : CField α K O)

lemma coeffG : ∀ (p : GPoly α) (k : ℕ), (GPoly.toPoly M p).coeff k = M.sem (p.getD k O.zero)
  | [], k => by simp [M.sem_zero]
  | a :: p, 0 => by simp [GPoly.toPoly_cons]
  | a :: p, k + 1 => by
    rw [GPoly.toPoly_cons, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, coeffG p k]
    rfl

lemma degLe_spec (p : GPoly α) (k : ℕ) (h : degLe O p k = true) :
    (GPoly.toPoly M p).natDegree ≤ k := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
  rw [coeffG]
  by_cases hl : j < p.length
  · unfold degLe at h
    rw [List.all_eq_true] at h
    have := h (j - (k + 1)) (List.mem_range.mpr (by omega))
    rw [show k + 1 + (j - (k + 1)) = j by omega] at this
    exact (M.isZero_iff _).mp this
  · rw [List.getD_eq_default _ _ (by omega), M.sem_zero]

lemma toPoly_dl (Gd Gn W : GPoly α) :
    GPoly.toPoly M (L223.dl O Gd Gn W) =
      Th233.dl (GPoly.toPoly M Gn) (GPoly.toPoly M Gd) (GPoly.toPoly M W) := by
  rw [L223.dl, Th233.dl_apply, GPoly.toPoly_add, GPoly.toPoly_mul, GPoly.toPoly_mul,
    GPoly.toPoly_mapD, GPoly.toPoly_derivX]
  ring

variable (slv : ℕ → α → Option α) (Gd Gn MFp : GPoly α) (ν : ℕ) (mi : α)

/-- With `some r`: `Gd Fp − Δ W = Gd r`. -/
lemma thFin_E (W0 : GPoly α) (st : Option ℕ) (W : GPoly α) (r : α)
    (h : thFin O slv Gd Gn MFp ν mi W0 st = some (W, some r)) :
    GPoly.toPoly M MFp - Th233.dl (GPoly.toPoly M Gn) (GPoly.toPoly M Gd) (GPoly.toPoly M W) =
      GPoly.toPoly M Gd * C (M.sem r) := by
  unfold thFin at h
  cases st with
  | some i =>
    simp only at h
    split_ifs at h
    simp at h
  | none =>
    simp only at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h0 := (GPoly.isZero_iff M _).mp h2
      rw [GPoly.toPoly_sub, GPoly.toPoly_sub, GPoly.toPoly_mul, toPoly_dl, GPoly.toPoly_cons,
        GPoly.toPoly_nil, mul_zero, add_zero] at h0
      exact sub_eq_zero.mp h0
    · simp at h

variable (P : K[X]) (η : K)

/-- With a form `Gd Fp = Δ w + Gd r`: the answer is `some r₀` and `r₀ = b₀′ + r`. -/
lemma thFin_form (hM : (GPoly.toPoly M Gd).natDegree ≤ ν)
    (hN : (GPoly.toPoly M Gn).natDegree ≤ ν + 1) (hMν : (GPoly.toPoly M Gd).coeff ν ≠ 0)
    (hmi : M.sem mi = ((GPoly.toPoly M Gd).coeff ν)⁻¹)
    (hP : Th233.dl (GPoly.toPoly M Gn) (GPoly.toPoly M Gd) P = C η * GPoly.toPoly M Gd * P)
    (hPd : 1 ≤ P.natDegree)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : K, y′ = (j : K) * η * y → y = 0)
    (hslv : ∀ i g, slv i g = none → ∀ y : K, y′ +
      ((i : K) * ((GPoly.toPoly M Gn).coeff (ν + 1) / (GPoly.toPoly M Gd).coeff ν)) * y ≠ M.sem g)
    (w : K[X]) (rr : K)
    (hform : GPoly.toPoly M MFp =
      Th233.dl (GPoly.toPoly M Gn) (GPoly.toPoly M Gd) w + GPoly.toPoly M Gd * C rr)
    (W0 : GPoly α) (st : Option ℕ) (W : GPoly α) (o : Option α)
    (h : thFin O slv Gd Gn MFp ν mi W0 st = some (W, o)) :
    ∃ r, o = some r ∧ ∃ b₀ : K, M.sem r = b₀′ + rr := by
  set Mp := GPoly.toPoly M Gd with hMp
  set Np := GPoly.toPoly M Gn with hNp
  -- the form for the polynomial `Fp' = MFp / Gd` is not available: work with `MFp` directly
  have hMp0 : Mp ≠ 0 := fun h0 ↦ hMν (by rw [h0, coeff_zero])
  have hR : ∀ W' : GPoly α, GPoly.toPoly M (GPoly.sub O MFp (L223.dl O Gd Gn W')) =
      GPoly.toPoly M MFp - Th233.dl Np Mp (GPoly.toPoly M W') := fun W' ↦ by
    rw [GPoly.toPoly_sub, toPoly_dl]
  -- the two statements of `ThetaStruct233`, for `M * Fp` replaced by the polynomial `MFp`
  have hu : ∀ W' : K[X], Th233.dl Np Mp (w - W') =
      (GPoly.toPoly M MFp - Th233.dl Np Mp W') - Mp * C rr := fun W' ↦ by
    rw [map_sub, hform]; ring
  have hMr : (Mp * C rr).natDegree ≤ ν := (natDegree_mul_C_le Mp rr).trans hM
  unfold thFin at h
  cases st with
  | some i =>
    exfalso
    simp only at h
    split_ifs at h with h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h1
    obtain ⟨⟨hi, hdeg⟩, hnone⟩ := h1
    have hdeg' := degLe_spec M _ _ hdeg
    rw [hR] at hdeg'
    have hud : (Th233.dl Np Mp (w - GPoly.toPoly M W0)).natDegree ≤ ν + i := by
      rw [hu]
      exact (natDegree_sub_le _ _).trans (max_le hdeg' (hMr.trans (by omega)))
    have hle := Th233.natDegree_le_of_dl Np Mp ν P η hM hN hMν hP hPd hhom _ i hud
    have hc := Th233.coeff_dl_top Np Mp ν hM hN (w - GPoly.toPoly M W0) i hi hle
    rw [hu, coeff_sub, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hMr (by omega)), sub_zero,
      ← hR, coeffG] at hc
    refine hslv i _ hnone ((w - GPoly.toPoly M W0).coeff i) ?_
    rw [M.sem_mul, hmi, hc]
    field_simp
  | none =>
    simp only at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨_, rfl, ?_⟩
      have hdeg' := degLe_spec M _ _ h1
      rw [hR] at hdeg'
      have hud : (Th233.dl Np Mp (w - GPoly.toPoly M W0)).natDegree ≤ ν + 0 := by
        rw [hu, add_zero]
        exact (natDegree_sub_le _ _).trans (max_le hdeg' hMr)
      have hle := Th233.natDegree_le_of_dl Np Mp ν P η hM hN hMν hP hPd hhom _ 0 hud
      have h3 := congrArg (Th233.dl Np Mp) (eq_C_of_natDegree_le_zero hle)
      rw [Th233.dl_C, hu] at h3
      have h0 := (GPoly.isZero_iff M _).mp h2
      rw [GPoly.toPoly_sub, hR, GPoly.toPoly_mul, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero,
        add_zero] at h0
      refine ⟨(w - GPoly.toPoly M W0).coeff 0, ?_⟩
      have h4 : Mp * C (M.sem (O.mul ((GPoly.sub O MFp (L223.dl O Gd Gn W0)).getD ν O.zero) mi)) =
          Mp * C (((w - GPoly.toPoly M W0).coeff 0)′ + rr) := by
        rw [C_add, mul_add]
        linear_combination h3 - h0
      exact C_injective (mul_left_cancel₀ hMp0 h4)
    · exfalso
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      have hdeg' := degLe_spec M _ _ h1
      rw [hR] at hdeg'
      have hud : (Th233.dl Np Mp (w - GPoly.toPoly M W0)).natDegree ≤ ν + 0 := by
        rw [hu, add_zero]
        exact (natDegree_sub_le _ _).trans (max_le hdeg' hMr)
      have hle := Th233.natDegree_le_of_dl Np Mp ν P η hM hN hMν hP hPd hhom _ 0 hud
      have h3 := congrArg (Th233.dl Np Mp) (eq_C_of_natDegree_le_zero hle)
      rw [Th233.dl_C, hu] at h3
      -- the remainder is `Gd (b₀′ + r)`, so the check holds
      apply h2
      rw [GPoly.isZero_iff M, GPoly.toPoly_sub, hR, GPoly.toPoly_mul, GPoly.toPoly_cons,
        GPoly.toPoly_nil, mul_zero, add_zero, M.sem_mul, hmi, ← coeffG, hR]
      have h5 : GPoly.toPoly M MFp - Th233.dl Np Mp (GPoly.toPoly M W0) =
          Mp * C (((w - GPoly.toPoly M W0).coeff 0)′ + rr) := by
        rw [C_add, mul_add]
        linear_combination h3
      rw [h5, coeff_mul_C]
      have h6 : Mp.coeff ν * (((w - GPoly.toPoly M W0).coeff 0)′ + rr) * (Mp.coeff ν)⁻¹ =
          ((w - GPoly.toPoly M W0).coeff 0)′ + rr := by field_simp
      rw [h6]
      exact sub_self _

end SemK

section Sem

variable {α : Type} {O : COps α} {K L : Type*} [Field K] [Field L] [Algebra K L]
  [Differential K] [Differential L] [CharZero K]
  (hcomm : ∀ z : K, (algebraMap K L z)′ = algebraMap K L z′) (M : CField α K O) (θ t : L)

/-- What the gate establishes. -/
structure GS (wl A0 A1 : GPoly α) (ND : L223.Fr α) (D : TD α) : Prop where
  H : L223.Hyp M θ t A0 A1 D.Gd D.Gn
  tr : Transcendental K θ
  cop : IsCoprime (GPoly.toPoly M D.Gn) (GPoly.toPoly M D.Gd)
  dM : (GPoly.toPoly M D.Gd).natDegree ≤ D.ν
  cM : (GPoly.toPoly M D.Gd).coeff D.ν ≠ 0
  dN : (GPoly.toPoly M D.Gn).natDegree ≤ D.ν + 1
  dP : 1 ≤ (GPoly.toPoly M D.Pc).natDegree
  nP : (GPoly.toPoly M D.Pc).natDegree = D.n
  eP : L223.ε M θ D.Pc = t
  dt : t′ = algebraMap K L (M.sem (wl.getD 1 O.zero)) * t
  eF : L223.V M θ ND = L223.ε M θ D.Fp
  mi : M.sem D.mi = ((GPoly.toPoly M D.Gd).coeff D.ν)⁻¹

include hcomm in
/-- **The gate is sound.** -/
theorem gate_spec (htr : Transcendental K t) (wl A0 A1 : GPoly α)
    (ht : t′ = L223.τ M t wl) (hrel : L223.ε M θ A0 + L223.ε M θ A1 * t = 0)
    (ND : L223.Fr α) (D : TD α) (hg : thGate O wl A0 A1 ND = some D) :
    GS M θ t wl A0 A1 ND D := by
  obtain ⟨c1, rfl⟩ : ∃ c1, A1 = [c1] := by
    match A1, hg with
    | [c1], _ => exact ⟨c1, rfl⟩
    | [], hg => simp [thGate] at hg
    | _ :: _ :: _, hg => simp [thGate] at hg
  unfold thGate at hg
  · simp only at hg
    split_ifs at hg with hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwl, hw0⟩, hc1⟩, hgd⟩, hc⟩, hbez⟩, hdM⟩, hcM⟩, hdN⟩, hn1⟩, hcP⟩, hdP⟩, hdD⟩, hd0⟩ :=
      hchk
    rw [Option.some.injEq] at hg
    subst hg
    try simp only
    have hc1' : M.sem c1 ≠ 0 := fun h0 ↦ by
      rw [(M.isZero_iff c1).mpr h0] at hc1; cases hc1
    have hbz : GPoly.isZero O (GPoly.sub O (GPoly.add O (GPoly.mul O [] A0)
        (GPoly.mul O [O.one] [c1])) [c1]) = true := by
      rw [GPoly.isZero_iff M]
      simp [M.sem_one]
    have H := L223.hyp_of_chk hcomm M θ t htr wl A0 [c1] ht hrel hwl [] [O.one] c1 hc1 hbz hgd
    have hA1 : L223.ε M θ [c1] = algebraMap K L (M.sem c1) := by simp
    have hc1L : algebraMap K L (M.sem c1) ≠ 0 := (_root_.map_ne_zero _).mpr hc1'
    have heP : L223.ε M θ (GPoly.mul O [O.neg (O.inv c1)] A0) = t := by
      rw [L223.ε_mul, L223.ε_cons, L223.ε_nil, mul_zero, add_zero, M.sem_neg, M.sem_inv, map_neg,
        map_inv₀]
      rw [hA1] at hrel
      field_simp
      linear_combination -hrel
    have hθtr : Transcendental K θ := by
      intro halg
      have hA : Algebra.IsAlgebraic K K⟮θ⟯ := isAlgebraic_adjoin_simple halg.isIntegral
      have htm : t ∈ K⟮θ⟯ := by
        rw [← heP, L223.ε, aeval_eq_sum_range]
        exact sum_mem fun i _ ↦
          (K⟮θ⟯).toSubalgebra.smul_mem (pow_mem (mem_adjoin_simple_self K θ) i) _
      have h1 : IsAlgebraic K (⟨t, htm⟩ : K⟮θ⟯) := Algebra.IsAlgebraic.isAlgebraic _
      exact htr ((isAlgebraic_algebraMap_iff (algebraMap K⟮θ⟯ L).injective).mpr h1)
    have hc' : M.sem ((GPoly.trim O (GPoly.egcd O (L223.gd O A0 [c1])
        (L223.gn O wl A0 [c1])).1).getD 0 O.zero) ≠ 0 := fun h0 ↦ by
      rw [(M.isZero_iff _).mpr h0] at hc; cases hc
    have hb := (GPoly.isZero_iff M _).mp hbez
    rw [GPoly.toPoly_sub, GPoly.toPoly_add, GPoly.toPoly_mul, GPoly.toPoly_mul, GPoly.toPoly_cons,
      GPoly.toPoly_nil, mul_zero, add_zero] at hb
    have hcM' : M.sem ((L223.gd O A0 [c1]).getD ((GPoly.trim O (L223.gd O A0 [c1])).length - 1)
        O.zero) ≠ 0 := fun h0 ↦ by
      rw [(M.isZero_iff _).mpr h0] at hcM; cases hcM
    have hcP' : M.sem ((GPoly.mul O [O.neg (O.inv c1)] A0).getD
        ((GPoly.trim O (GPoly.mul O [O.neg (O.inv c1)] A0)).length - 1) O.zero) ≠ 0 := fun h0 ↦ by
      rw [(M.isZero_iff _).mpr h0] at hcP; cases hcP
    have hd0' : M.sem (ND.2.getD 0 O.zero) ≠ 0 := fun h0 ↦ by
      rw [(M.isZero_iff _).mpr h0] at hd0; cases hd0
    have hND2 : GPoly.toPoly M ND.2 = C (M.sem (ND.2.getD 0 O.zero)) := by
      rw [eq_C_of_natDegree_le_zero (degLe_spec M _ _ hdD), coeffG]
    have hnP : (GPoly.toPoly M (GPoly.mul O [O.neg (O.inv c1)] A0)).natDegree =
        (GPoly.trim O (GPoly.mul O [O.neg (O.inv c1)] A0)).length - 1 :=
      le_antisymm (degLe_spec M _ _ hdP) (le_natDegree_of_ne_zero (by rw [coeffG]; exact hcP'))
    refine ⟨H, hθtr, ?_, degLe_spec M _ _ hdM, by rw [coeffG]; exact hcM',
      degLe_spec M _ _ hdN, ?_, hnP, heP, ?_, ?_, ?_⟩
    · -- coprime
      have key : ∀ (a b G1 G2 : K[X]) (c : K), c ≠ 0 → a * G1 + b * G2 = C c → IsCoprime G2 G1 :=
        fun a b G1 G2 c hc h ↦ ⟨C c⁻¹ * b, C c⁻¹ * a, by
          rw [mul_assoc, mul_assoc, ← mul_add, add_comm, h, ← C_mul, inv_mul_cancel₀ hc, C_1]⟩
      exact key _ _ _ _ _ hc' (sub_eq_zero.mp hb)
    · rw [hnP]; exact hn1
    · rw [ht, L223.τ_two M t wl hwl, (M.isZero_iff _).mp hw0, map_zero, zero_add]
    · rw [L223.V, L223.ε_mul, L223.ε_cons, L223.ε_nil, mul_zero, add_zero, M.sem_inv, map_inv₀]
      have : L223.ε M θ ND.2 = algebraMap K L (M.sem (ND.2.getD 0 O.zero)) := by
        rw [L223.ε, hND2, aeval_C]
      rw [this]
      field_simp
    · rw [M.sem_inv, coeffG]

variable (slv : TD α → ℕ → α → Option α)

omit [Field L] [Algebra K L] [Differential L] in
lemma thRun_gate (wl A0 A1 : GPoly α) (ND : L223.Fr α) (x : GPoly α × Option α)
    (h : thRun O slv wl A0 A1 ND = some x) : ∃ D, thGate O wl A0 A1 ND = some D := by
  unfold thRun at h
  cases hg : thGate O wl A0 A1 ND with
  | none => rw [hg] at h; simp at h
  | some D => exact ⟨D, rfl⟩

omit [Field L] [Algebra K L] [Differential L] in
lemma thGate_Pc (wl A0 : GPoly α) (c1 : α) (ND : L223.Fr α) (D : TD α)
    (hg : thGate O wl A0 [c1] ND = some D) :
    D.Pc = GPoly.mul O [O.neg (O.inv c1)] A0 ∧ D.n = (GPoly.trim O D.Pc).length - 1 := by
  unfold thGate at hg
  simp only at hg
  split_ifs at hg
  rw [Option.some.injEq] at hg
  subst hg
  exact ⟨rfl, rfl⟩

include hcomm in
/-- **The answer `some r` is an identity**: `Nu(θ)/De(θ) = (W(θ))′ + r`. -/
theorem th_E (htr : Transcendental K t) (wl A0 A1 : GPoly α)
    (ht : t′ = L223.τ M t wl) (hrel : L223.ε M θ A0 + L223.ε M θ A1 * t = 0)
    (ND : L223.Fr α) (W : GPoly α) (r : α)
    (h : thRun O slv wl A0 A1 ND = some (W, some r)) :
    L223.V M θ ND = (L223.ε M θ W)′ + algebraMap K L (M.sem r) := by
  unfold thRun at h
  cases hg : thGate O wl A0 A1 ND with
  | none => rw [hg] at h; simp at h
  | some D =>
    rw [hg] at h
    simp only at h
    have G := gate_spec hcomm M θ t htr wl A0 A1 ht hrel ND D hg
    have h1 := thFin_E M _ _ _ _ _ _ _ _ W r h
    have h2 := congrArg (aeval θ) h1
    have hdlθ : aeval θ (Th233.dl (GPoly.toPoly M D.Gn) (GPoly.toPoly M D.Gd) (GPoly.toPoly M W)) =
        L223.ε M θ D.Gd * (L223.ε M θ W)′ := by
      rw [← toPoly_dl, ← L223.ε, L223.ε_dl hcomm M θ t G.H]; ring
    rw [map_sub, hdlθ, GPoly.toPoly_mul, map_mul, map_mul, aeval_C] at h2
    rw [G.eF]
    apply mul_left_cancel₀ G.H.gd
    simp only [L223.ε] at h2 ⊢
    linear_combination h2

include hcomm in
/-- **Completeness.** If `P` is monic and irreducible over `K` and `Nu(θ)/De(θ)` has a Liouville
form over `K(θ)` with constant coefficients in `K`, the decision answers `some r` and
`r = b₀′ + ∑ cᵢ eᵢ′/eᵢ + γ η`. -/
theorem th_form (htr : Transcendental K t) (wl A0 A1 : GPoly α)
    (ht : t′ = L223.τ M t wl) (hrel : L223.ε M θ A0 + L223.ε M θ A1 * t = 0)
    (ND : L223.Fr α)
    (hirr : ∀ D, thGate O wl A0 A1 ND = some D →
      ∃ (κ : K) (q : K[X]), κ ≠ 0 ∧ κ′ = 0 ∧ GPoly.toPoly M D.Pc = C κ * q ∧
        Irreducible q ∧ q.Monic)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : K, y′ = (j : K) * M.sem (wl.getD 1 O.zero) * y → y = 0)
    (hslv : ∀ D, thGate O wl A0 A1 ND = some D → ∀ i g, slv D i g = none → ∀ y : K, y′ +
      ((i : K) * ((M.sem (wl.getD 1 O.zero) - logDeriv (M.sem (D.Pc.getD D.n O.zero))) /
        (D.n : K))) * y ≠ M.sem g)
    {ι : Type*} (s : Finset ι) (c : ι → K) (hc : ∀ i ∈ s, (c i)′ = 0) (u : ι → L)
    (hu : ∀ i ∈ s, u i ≠ 0 ∧ u i ∈ K⟮θ⟯) (v : L) (hv : v ∈ K⟮θ⟯)
    (hL : L223.V M θ ND = ∑ i ∈ s, algebraMap K L (c i) * logDeriv (u i) + v′)
    (W : GPoly α) (o : Option α) (h : thRun O slv wl A0 A1 ND = some (W, o)) :
    ∃ r, o = some r ∧ ∃ (b₀ : K) (e : ι → K) (γ : K), (∀ i ∈ s, e i ≠ 0) ∧ γ′ = 0 ∧
      M.sem r = b₀′ + (∑ i ∈ s, c i * logDeriv (e i) + γ * M.sem (wl.getD 1 O.zero)) := by
  unfold thRun at h
  cases hg : thGate O wl A0 A1 ND with
  | none => rw [hg] at h; simp at h
  | some D =>
    rw [hg] at h
    simp only at h
    have G := gate_spec hcomm M θ t htr wl A0 A1 ht hrel ND D hg
    obtain ⟨κ, q, hκ0, hκd, hPq, hPi, hPm⟩ := hirr D hg
    have : DifferentialAlgebra K L := ⟨hcomm⟩
    set η := M.sem (wl.getD 1 O.zero) with hη
    set Mp := GPoly.toPoly M D.Gd with hMp
    set Np := GPoly.toPoly M D.Gn with hNp
    set P := GPoly.toPoly M D.Pc with hPdef
    have hinj : Function.Injective (aeval θ : K[X] → L) := transcendental_iff_injective.mp G.tr
    have hθ' : θ′ * aeval θ Mp = aeval θ Np := G.H.dθ
    have htP : (aeval θ P)′ = algebraMap K L η * aeval θ P := by
      have : aeval θ P = t := G.eP
      rw [this]; exact G.dt
    have hdlθ : ∀ g : K[X], aeval θ (Th233.dl Np Mp g) = aeval θ Mp * (aeval θ g)′ := fun g ↦ by
      rw [Th233.dl_apply, map_add, map_mul, map_mul, deriv_aeval_eq, ← hθ']; ring
    have hP : Th233.dl Np Mp P = C η * Mp * P := by
      apply hinj
      rw [hdlθ, htP, map_mul, map_mul, aeval_C]; ring
    have hF : aeval θ (GPoly.toPoly M D.Fp) =
        ∑ i ∈ s, algebraMap K L (c i) * logDeriv (u i) + v′ := by
      rw [← hL, G.eF]; rfl
    obtain ⟨w, e, γ, he, hγ, hform⟩ := theta_liouville θ G.tr Np Mp P q η κ 1 G.cop hθ' htP hhom
      (by rw [hPq, pow_one]) hκ0 one_ne_zero hPi hPm s c hc u hu v hv _ hF
    rw [logDeriv, hκd, zero_div, sub_zero, Nat.cast_one, div_one] at hform
    obtain ⟨r, hr, b₀, hb₀⟩ := thFin_form M (slv D) D.Gd D.Gn (GPoly.mul O D.Gd D.Fp) D.ν D.mi P η
      G.dM G.dN G.cM G.mi hP G.dP hhom (by
        have := hslv D hg
        rwa [← coeffG, ← G.nP, ← Th233.top_ratio Np Mp D.ν P η G.dM G.dN G.cM hP G.dP]
          at this) w _
      (by rw [GPoly.toPoly_mul]; exact hform) _ _ W o h
    exact ⟨r, hr, b₀, e, γ, he, hγ, hb₀⟩

end Sem

end T233

end Curves.MT
