import RischTragerBronstein.Mixed.KEEven
import RischTragerBronstein.Mixed.PellRank1
import RischTragerBronstein.Mixed.FrontSqrt

/-!
# Square roots of even degree over an exponential level, without poles: a Pell unit

`θ² = A(t)`, `t` an exponential level of a certified tower, `A ∈ Fₘ[t]` squarefree of even
degree `≥ 4` with `A(0) ≠ 0`, the integrand `B(t) θ / (tᵏ Aˡ)`. `keDecideEv0` asks two Manin
certificates: for `A` at the point `0` (no function with finite divisor `μ (P₊ − P₋)`) and for
the reversed polynomial (no Pell unit). When a Pell unit exists the second cannot pass
(`1/√((e²ˣ + 1)² + x)`: `U = θ + t² + 1`, of norm `x`).

Here a unit `U = p₀ + q₀ θ` (`p₀² − A q₀² ∈ Fₘ` non-zero, `q₀ ≠ 0`) is **given** and checked.
With the first certificate, a function `z` without zero or pole at a finite `t ≠ 0` has equal
orders `s` at `P±`, so `z t⁻ˢ` is a unit `V`, and the units have rank one over `U`
(`PellRank.unit_rank_one`: `Vⁿ = c Uᵏ`, by the signed degree, polynomial arithmetic only):
`z′/z ∈ Fₘ + ℚ · U′/U` (`logsIn_unit`). So the integral is elementary iff the parametric Risch
equation `y′ + ½ (A′/A) y = c₀ B/(tᵏ Aˡ) + c₁ col(U)` has a solution with `c₀ ≠ 0`.

* `SuperData.logsIn_unit`;
* `unitOK`, `keDecideEvU`, **`keDecideEvU_correct`** (any proposed unit);
* `sqrtPart`, `pellCF`, `pellUnitFind` (untrusted: the continued fraction of `√A`, a unit when a
  complete quotient has a constant denominator), `keDecideEvUF`, **`keDecideEvUF_correct`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace SuperData

open PellManin Classical

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable [Field K] [CharZero K] [Algebra C K] [Differential K] [IsAlgClosed K]
variable (S : SuperData C L)

/-- **`LogsIn` with the logarithm of a Pell unit**: with the Manin certificate at the point `0`
(equal orders at the two points above `x = 0`) and a unit `U = p₀ + q₀ y`, `q₀ ≠ 0`. -/
theorem logsIn_unit (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (hn2 : S.n = 2) (g : ℕ) (hg : S.p.natDegree ≤ 2 * g + 1) (β₀ : K)
    (hp0 : β₀ ^ 2 = algebraMap C K (S.p.eval 0)) (hβ₀ : β₀ ≠ 0) (η : C)
    (hx : S.x′ = aeval S.x (Polynomial.C η * X))
    (hcert : CertD S.p g [0] 0)
    (p₀ q₀ : C[X]) (κ₀ : C) (hκ₀ : κ₀ ≠ 0) (hq₀ : q₀ ≠ 0)
    (hU : p₀ * p₀ - S.p * (q₀ * q₀) = Polynomial.C κ₀)
    (W : Fin 2 → L) (hW0 : W 0 = aeval S.x p₀ + aeval S.x q₀ * S.y) (hW1 : W 1 = 1) :
    S.LogsIn K W := by
  intro z hz hgen
  set r := S.ordAt K z 0 β₀ with hr
  set s := S.ordAt K z 0 (-β₀) with hs
  set y1 := z * S.xE ^ (-s) with hy1
  have hy10 : y1 ≠ 0 := mul_ne_zero hz (zpow_ne_zero _ S.xE_ne)
  have hord := fun (α β : K) hv ↦ S.ordAt_shift hn2 β₀ hp0 hβ₀ z hz (-s) hgen α β hv
  simp only [← hr, ← hs] at hord
  have hvz : β₀ ^ 2 = (S.p.map (algebraMap C K)).eval (algebraMap C K 0) := by
    rw [hp0, eval_map, eval₂_at_apply]
  have hrs : r = s := by
    by_contra hne
    set f := y1 ^ 2 * S.xE ^ (-(r - s)) with hf
    have hf0 : f ≠ 0 := mul_ne_zero (pow_ne_zero 2 hy10) (zpow_ne_zero _ S.xE_ne)
    have hfo : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
        S.ordAt K f α β' = if α = 0 then (if β' = β₀ then r - s else -(r - s)) else 0 := by
      intro α β' hv
      rw [hf, S.ordAt_mul hv (pow_ne_zero 2 hy10) (zpow_ne_zero _ S.xE_ne), S.ordAt_pow hv,
        S.ordAt_zpow hv, S.ordAt_xE α β' hv, hord α β' hv]
      by_cases hα : α = 0
      · subst hα
        rcases over_zero hn2 hp0 hv with rfl | rfl
        · simp [hβ₀]; ring
        · simp [neg_ne_self hβ₀, hβ₀]
      · simp [hα]
    have hfin : ∀ (N : ℕ) (σ : ℤ), (N : ℤ) = σ * (r - s) → (σ = 1 ∨ σ = -1) →
        ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
        σ * (if α = 0 then (if β' = β₀ then r - s else -(r - s)) else 0) =
        ∑ j : Fin 1, (((fun _ : Fin 1 ↦ N) j : ℕ) : ℤ) *
          (if (α, β') = (algebraMap C K ((fun _ : Fin 1 ↦ (0 : C)) j), (fun _ : Fin 1 ↦ β₀) j)
            then 1 else if (α, β') = (algebraMap C K ((fun _ : Fin 1 ↦ (0 : C)) j),
              -(fun _ : Fin 1 ↦ β₀) j) then -1 else 0) := by
      intro N σ hN hσ α β' hv
      rw [Fin.sum_univ_one, map_zero, hN]
      by_cases hα : α = 0
      · subst hα
        rcases over_zero hn2 hp0 hv with rfl | rfl
        · simp
        · simp [neg_ne_self hβ₀] <;> ring
      · have h2 : ∀ b : K, (α, β') ≠ ((0 : K), b) := fun b h ↦ hα (congrArg Prod.fst h)
        simp [hα, h2]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine S.no_div_multi_gen (K := K) hK hn2 g hg (fun _ : Fin 1 ↦ (0 : C)) (fun _ ↦ β₀)
        (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ ⟨hβ₀, hvz⟩) (fun _ ↦ (s - r).toNat) 0
        (by show 0 < (s - r).toNat; omega) (by simpa using hcert) f⁻¹ (inv_ne_zero hf0)
        (fun α β' hv ↦ ?_)
      rw [S.ordAt_inv hv, hfo α β' hv, ← hfin (s - r).toNat (-1) (by omega) (Or.inr rfl) α β' hv]
      ring
    · refine S.no_div_multi_gen (K := K) hK hn2 g hg (fun _ : Fin 1 ↦ (0 : C)) (fun _ ↦ β₀)
        (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ ⟨hβ₀, hvz⟩) (fun _ ↦ (r - s).toNat) 0
        (by show 0 < (r - s).toNat; omega) (by simpa using hcert) f hf0
        (fun α β' hv ↦ ?_)
      rw [hfo α β' hv, ← hfin (r - s).toNat 1 (by omega) (Or.inl rfl) α β' hv]
      ring
  have h0 : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K y1 α β' = 0 := by
    intro α β' hv
    rw [hord α β' hv]
    split_ifs <;> omega
  obtain ⟨p, q, κ, hκ, hUe, hpell, -⟩ := S.pell_of_div_eq (K := K) hn2
    (fun j : Fin 0 ↦ j.elim0) (fun j ↦ j.elim0) (fun a ↦ a.elim0) (fun j ↦ j.elim0)
    (fun j ↦ j.elim0) y1 hy10 (fun α β' hv ↦ by rw [h0 α β' hv]; simp)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hpell
  -- the norm of `y1` over `C`
  set φ := algebraMap C K with hφ
  set R : C[X] := p * p - S.p * (q * q) with hR
  have hRm : R.map φ = Polynomial.C κ := by
    rw [← hpell, hR, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul]
  have hκ' : φ (R.coeff 0) = κ := by
    rw [← coeff_map, hRm, coeff_C_zero]
  have hRC : R = Polynomial.C (R.coeff 0) := by
    apply Polynomial.map_injective φ φ.injective
    rw [hRm, Polynomial.map_C, hκ']
  have hκ0' : R.coeff 0 ≠ 0 := fun h0 ↦ hκ (by rw [← hκ', h0, map_zero])
  have hy1L : ((y1 : C⟮S.x⟯⟮S.y⟯) : L) = aeval S.x p + aeval S.x q * S.y := by
    rw [hUe, IntermediateField.coe_add, IntermediateField.coe_mul, S.polyX_coe, S.polyX_coe,
      AdjoinSimple.coe_gen]
  have hyy : S.y * S.y = aeval S.x S.p := by rw [← pow_two, ← hn2]; exact S.hy
  obtain ⟨n, k, c, hn, hc, hU0, hpow⟩ := PellRank.unit_rank_one (C := C) (L := L) (A := S.p)
    (x := S.x) (y := S.y) two_ne_zero S.hp hyy (p₀, q₀) (p, q) ⟨κ₀, hκ₀, hU⟩ hq₀
    ⟨R.coeff 0, hκ0', hRC⟩
  simp only [PellRank.ev] at hpow hU0
  rw [← hy1L] at hpow
  have hzL0 : (z : L) ≠ 0 := fun h ↦ hz (Subtype.ext h)
  have e1 : ((y1 : C⟮S.x⟯⟮S.y⟯) : L) = (z : L) * S.x ^ (-s) := by
    rw [hy1, IntermediateField.coe_mul, S.xE_zpow_coe]
  rw [e1] at hpow
  have hl := congrArg logDeriv hpow
  have hcL : algebraMap C L c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [logDeriv_pow, logDeriv_mul (a := (z : L)) (b := S.x ^ (-s)) hzL0
      (zpow_ne_zero _ S.x_ne_zero),
    logDeriv_mul (a := algebraMap C L c) (b := (aeval S.x p₀ + aeval S.x q₀ * S.y) ^ k) hcL
      (zpow_ne_zero _ hU0),
    (logDeriv_algebraMap c : logDeriv (algebraMap C L c) = _), logDeriv_zpow' _ S.x_ne_zero,
    logDeriv_zpow' _ hU0, S.logDeriv_x' η hx] at hl
  have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨logDeriv c / n + s * η, ![(k : ℚ) / n, 0], ?_⟩
  rw [Fin.sum_univ_two, hW0, hW1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_div₀, map_add, map_mul, map_intCast,
    map_natCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_zero, zero_mul,
    add_zero]
  push_cast at hl ⊢
  field_simp
  linear_combination hl

end SuperData

end Differential

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX PellManin

universe u

section Search

variable {α : Type*} (O : COps α) (nf : α → α)

/-- The coefficients `p_n, p_{n−1}, …` (from the top) of the polynomial part of `√A`,
`deg A = 2n`, `i2s = 1/(2 p_n)`. Untrusted. -/
def sqrtPartAux (At : GPoly α) (n : ℕ) (i2s : α) : ℕ → List α → List α
  | 0, ps => ps
  | f + 1, ps =>
    let j := ps.length
    if n < j then ps else
    let sm := (List.range (j - 1)).foldl (fun acc a ↦
      O.add acc (O.mul (ps.getD (a + 1) O.zero) (ps.getD (j - (a + 1)) O.zero))) O.zero
    sqrtPartAux At n i2s f
      (ps ++ [nf (O.mul (O.add (At.getD (2 * n - j) O.zero) (O.neg sm)) i2s)])

/-- The polynomial part of `√A` for the square root `s` of the leading coefficient. Untrusted. -/
def sqrtPart (two s : α) (A : GPoly α) : GPoly α :=
  let At := GPoly.trim O A
  let n := (At.length - 1) / 2
  (sqrtPartAux O nf At n (O.inv (O.mul two s)) (n + 1) [s]).reverse

/-- Trimmed, coefficients normalized. -/
def nfP (p : GPoly α) : GPoly α := (GPoly.trim O p).map nf

/-- **The continued fraction of `√A`**: the state `(Pᵢ, Qᵢ, aᵢ, hᵢ, hᵢ₋₁, kᵢ, kᵢ₋₁)`; when
`Qᵢ₊₁` is a non-zero constant, `hᵢ² − A kᵢ² = ± Qᵢ₊₁` and `(hᵢ, kᵢ)` is returned. Untrusted. -/
def pellCF (A R : GPoly α) : ℕ → GPoly α → GPoly α → GPoly α → GPoly α → GPoly α → GPoly α →
    GPoly α → Option (GPoly α × GPoly α)
  | 0, _, _, _, _, _, _, _ => none
  | f + 1, P, Q, a, h1, h0, k1, k0 =>
    let P' := nfP O nf (GPoly.sub O (GPoly.mul O a Q) P)
    let Q' := nfP O nf (GPoly.divMod O (GPoly.sub O A (GPoly.mul O P' P')) Q).1
    if Q'.length = 0 then none
    else if Q'.length = 1 then some (h1, k1)
    else
      let a' := nfP O nf (GPoly.divMod O (GPoly.add O R P') Q').1
      pellCF A R f P' Q' a' (nfP O nf (GPoly.add O (GPoly.mul O a' h1) h0)) h1
        (nfP O nf (GPoly.add O (GPoly.mul O a' k1) k0)) k1

end Search

section Check

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- The checks on a proposed Pell unit `p₀ + q₀ θ`: the norm `p₀² − A q₀²` is a non-zero
element of `Fₘ` and `q₀ ≠ 0`. -/
def unitOK (m : ℕ) (A p₀ q₀ : GPoly (LC m)) : Bool :=
  decide (degG (MO Fc ks m) (GPoly.sub (MO Fc ks m) (GPoly.mul (MO Fc ks m) p₀ p₀)
    (GPoly.mul (MO Fc ks m) A (GPoly.mul (MO Fc ks m) q₀ q₀))) = 0) &&
  !GPoly.isZero (MO Fc ks m) (GPoly.sub (MO Fc ks m) (GPoly.mul (MO Fc ks m) p₀ p₀)
    (GPoly.mul (MO Fc ks m) A (GPoly.mul (MO Fc ks m) q₀ q₀))) &&
  !GPoly.isZero (MO Fc ks m) q₀

/-- **The decision without poles with a given Pell unit**: `A(0) ≠ 0`, the certificate at `0`
for `A`, the unit checked; then the parametric Risch equation with the column of the unit. -/
def keDecideEvU (m : ℕ) (A B : GPoly (LC m)) (k l : ℕ) (U : GPoly (LC m) × GPoly (LC m)) :
    Option Bool :=
  if (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false ∧
      kePellChkG Fc ks m A (degG (MO Fc ks m) A / 2) = true ∧
      unitOK Fc ks m A U.1 U.2 = true
  then
    some ((prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A)
      [((B, denC Fc ks m k l A) : LC (m + 1)),
        normC Fc (m + 1) (logCol Fc ks m A U.1 U.2 (MO Fc ks m).one),
        normC Fc (m + 1) (logCol Fc ks m A [(MO Fc ks m).one] [] (MO Fc ks m).one)]).any
      fun r ↦ decide (r.1.getD 0 0 ≠ 0))
  else none

/-- A Pell unit of `θ² = A(t)` by the continued fraction of `√A` (untrusted): the square root
of the leading coefficient by `conSide`, at most `3` steps (the coefficients of the complete
quotients grow fast over `ℚ(x)`; `A = P² + κ` is found at the first step, `A = P² + κ L` with
`L ∣ 2P` at the second). -/
def pellUnitFind (m : ℕ) (A : GPoly (LC m)) : Option (GPoly (LC m) × GPoly (LC m)) :=
  let At := GPoly.trim (MO Fc ks m) A
  if At.length % 2 = 0 ∨ At.length < 5 then none else
  match conSide Fc ks lv m (At.getLastD (MO Fc ks m).zero) with
  | some (some s) =>
    let R := sqrtPart (MO Fc ks m) (normC Fc m) (mcst Fc ks m 2) s At
    pellCF (MO Fc ks m) (normC Fc m) At R 3 [] [(MO Fc ks m).one] R R
      [(MO Fc ks m).one] [(MO Fc ks m).one] []
  | _ => none

/-- **The decision without poles on a curve of even degree with a Pell unit**, the unit by
`pellUnitFind`. -/
def keDecideEvUF (m : ℕ) (A B : GPoly (LC m)) (k l : ℕ) : Option Bool :=
  (pellUnitFind Fc ks lv m A).bind fun U ↦ keDecideEvU Fc ks lv m A B k l U

end Check

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

variable [Fact (Irreducible (toPoly (fKc Fc)))]

/-- What `unitOK` certifies in a realization. -/
lemma unitOK_spec (m : ℕ) (hTm : T.Tr m) (A p₀ q₀ : GPoly (LC m))
    (h : unitOK Fc ks m A p₀ q₀ = true) :
    ∃ κ₀ : T.F m, κ₀ ≠ 0 ∧ GPoly.toPoly (T.MP m hTm) q₀ ≠ 0 ∧
      GPoly.toPoly (T.MP m hTm) p₀ * GPoly.toPoly (T.MP m hTm) p₀ -
        GPoly.toPoly (T.MP m hTm) A *
          (GPoly.toPoly (T.MP m hTm) q₀ * GPoly.toPoly (T.MP m hTm) q₀) = Polynomial.C κ₀ := by
  simp only [unitOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hd, hz⟩, hq⟩ := h
  obtain ⟨hC, hne⟩ := Curves.MT.Front.toPoly_const (MO Fc ks m) (T.MP m hTm) _ hd hz
  rw [GPoly.toPoly_sub, GPoly.toPoly_mul, GPoly.toPoly_mul, GPoly.toPoly_mul] at hC
  refine ⟨_, hne, fun h0 ↦ ?_, hC⟩
  have := (GPoly.isZero_iff (T.MP m hTm) q₀).mpr h0
  rw [hq] at this; cases this

open Classical in
/-- **`keDecideEvU` is correct**: whenever it answers `some b`, the integral of
`B(t) θ / (tᵏ Aˡ)` (`θ² = A(t)`, `t` an exponential level) is elementary exactly when
`b = true`. -/
theorem keDecideEvU_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (U : GPoly (LC m) × GPoly (LC m)) (b : Bool)
    (hdec : keDecideEvU Fc ks lv m A B k l U = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) ↔ b = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hA0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
  have hspecA := MS.rde _ (T.kpFr_ok m hTr 1 2 A)
  unfold keDecideEvU at hdec
  split_ifs at hdec with hok
  obtain ⟨ha0, hchk, hunit⟩ := hok
  obtain rfl := Option.some.inj hdec
  unfold kePellChkG at hchk
  split at hchk
  · cases hchk
  rename_i pc hpc
  constructor
  · intro hf
    obtain ⟨E, _, _, _, TE, θE, -, ι, sI, c, u, v, hTEn, hθE, -, -, hcd, hu, hv, heq⟩ :=
      T.ke_lift hmon hdeg m hn hc A θ hθ hgen B k l hf 1 one_ne_zero
    have MSE := TE.mspecs hmon hdeg lv (m + 1) (by omega) hc
    have hTrE : TE.Tr (m + 1) := MSE.hyp.tr
    have hTmE : TE.Tr m := hTrE.of_succ
    have hcert := pellDChk_sound (TE.MP m hTmE) A _ _ _ pc.1 pc.2 hchk
    rw [List.map_cons, List.map_nil, (TE.MP m hTmE).sem_zero] at hcert
    have hsq := GPoly.squarefreeCheck_sound (TE.MP m hTmE) hsqc
    have hdeg1 : (GPoly.toPoly (TE.MP m hTmE) A).natDegree = degG (MO Fc ks m) A :=
      (degG_eq (TE.MP m hTmE) A).symm
    have hdegA : 0 < (GPoly.toPoly (TE.MP m hTmE) A).natDegree := by rw [hdeg1]; exact hdegpos
    set S := TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero with hS
    have hSp : S.p = GPoly.toPoly (TE.MP m hTmE) A := TE.keS1_p m hTrE A hsq hdegA θE hθE
    have hp0v : S.p.eval 0 = (TE.MP m hTmE).sem (A.getD 0 (MO Fc ks m).zero) := by
      rw [hSp, TE.toPoly_eval_zero m hTmE]
    have ha0v : (TE.MP m hTmE).sem (A.getD 0 (MO Fc ks m).zero) ≠ 0 := fun h0 ↦ by
      rw [← (TE.MP m hTmE).isZero_iff] at h0; rw [h0] at ha0; exact Bool.noConfusion ha0
    obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap (TE.F m) (AlgebraicClosure (TE.F m)) (S.p.eval 0)) two_pos
    have hβ0 : β₀ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hβ₀
      have := (map_eq_zero_iff (algebraMap (TE.F m) (AlgebraicClosure (TE.F m)))
        (algebraMap (TE.F m) (AlgebraicClosure (TE.F m))).injective).mp hβ₀.symm
      rw [hp0v] at this
      exact ha0v this
    have hgS : S.p.natDegree ≤ 2 * (degG (MO Fc ks m) A / 2) + 1 := by
      rw [hSp, hdeg1]; omega
    obtain ⟨κ₀, hκ₀, hq₀, hUn⟩ := TE.unitOK_spec m hTmE A U.1 U.2 hunit
    have hev : ∀ P : GPoly (LC m), TE.evP m P = aeval S.x (GPoly.toPoly (TE.MP m hTmE) P) :=
      fun P ↦ (TE.aeval_toPoly (TE.MP m hTmE) (TE.sem_MP m hTmE) P).symm
    have hW1 : TE.evP m [(MO Fc ks m).one] = 1 := by
      simp [evP, evPL, TE.ev_one_code m hTmE]
    have hWn : TE.evP m ([] : GPoly (LC m)) = 0 := by simp [evP, evPL]
    have hPA : TE.evP m A = aeval S.x S.p := (TE.keS1_P m hTrE A hsq hdegA θE hθE).symm
    have hlogs := S.logsIn_unit (K := AlgebraicClosure (TE.F m)) (fun c ↦ deriv_algebraMap c)
      rfl _ hgS β₀ (by rw [hβ₀]) hβ0 ((TE.val m g)′)
      (TE.keS_hx m hTrE A hsq hdegA θE hθE 1 one_ne_zero (by omega) hk)
      (by rw [hSp]; exact hcert) (GPoly.toPoly (TE.MP m hTmE) U.1)
      (GPoly.toPoly (TE.MP m hTmE) U.2) κ₀ hκ₀ hq₀ (by rw [hSp]; exact hUn)
      (fun j : Fin 2 ↦ TE.evP m ((![U.1, [(MO Fc ks m).one]] : Fin 2 → GPoly (LC m)) j) +
        TE.evP m ((![U.2, []] : Fin 2 → GPoly (LC m)) j) * S.y)
      (by
        change TE.evP m U.1 + TE.evP m U.2 * S.y = _
        rw [hev, hev])
      (by
        change TE.evP m [(MO Fc ks m).one] + TE.evP m ([] : GPoly (LC m)) * S.y = 1
        rw [hW1, hWn]; ring)
    have hNa : TE.evP m U.1 ^ 2 - TE.evP m U.2 ^ 2 * TE.evP m A ≠ 0 := by
      have h := congrArg (aeval S.x) hUn
      rw [← hSp] at h
      simp only [map_sub, map_mul, aeval_C, ← hev, ← hPA] at h
      have e : TE.evP m U.1 ^ 2 - TE.evP m U.2 ^ 2 * TE.evP m A =
          algebraMap (TE.F m) E κ₀ := by linear_combination h
      rw [e]
      exact (_root_.map_ne_zero _).mpr hκ₀
    have hNb : TE.evP m [(MO Fc ks m).one] ^ 2 -
        TE.evP m ([] : GPoly (LC m)) ^ 2 * TE.evP m A ≠ 0 := by
      rw [hW1, hWn]; norm_num
    exact TE.ke_forward_two hmon hdeg m hTEn hc hk A hTrE hsq hdegA θE hθE _ _ _ _ hNa hNb hlogs
      B k l sI c u hcd hu v hv heq
  · intro h
    exact (T.ke_backward_two m hTr A B k l θ hθ hA0 _ _ _ _ hspecA h).hasElementaryIntegral

/-- **`keDecideEvUF` is correct.** -/
theorem keDecideEvUF_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (b : Bool)
    (hdec : keDecideEvUF Fc ks lv m A B k l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) ↔ b = true := by
  obtain ⟨U, -, hU⟩ := Option.bind_eq_some_iff.mp hdec
  exact T.keDecideEvU_correct hmon hdeg m hn hc hk A hsqc hdegpos θ hθ hgen B k l U b hU

end MTower

end Curves.MT
