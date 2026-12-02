import RischTragerBronstein.Mixed.KEEven

/-!
# Square roots over an exponential level, a branch point above `t = 0`

`θ² = A(t)`, `t` an exponential level of a certified tower, `A ∈ Fₘ[t]` squarefree of **odd**
degree with **`A(0) = 0`**: the place above `t = 0` and the place at infinity are both branch
points (`√(eˣ + e⁻ˣ + x) = √(t (t² + x t + 1))/t`, `√(e³ˣ + x eˣ)`). The integrand is
`B(t) θ / (tᵏ Aˡ)`, without pole at a finite `t ≠ 0`.

The logarithms of a Liouville form have no zero and no pole at a finite place with `t ≠ 0`
(`ke_liouville_logs`, which asks nothing of `A(0)`). There is one point `P₀` above `t = 0` and
`t` has the order `2` there; so for such a function `z` of order `r` at `P₀`, `z² t⁻ʳ` has no
finite zero or pole: it is `p + q θ` with `p² − A q² = κ` (`pell_of_div_eq`), and `q = 0` since
the degree of `A` is odd. Hence `z² = γ tʳ`: **no logarithm, with no certificate**
(`logsIn_branch`), and the integral is elementary iff `y′ + ½ (A′/A) y = B/(tᵏ Aˡ)` has a
solution in `Fₘ(t)`.

* `SuperData.logsIn_branch`;
* `keDecideBr`, `ke_forward_br`, **`keDecideBr_correct`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace SuperData

open Classical

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable [Field K] [CharZero K] [Algebra C K] [Differential K] [IsAlgClosed K]
variable (S : SuperData C L)

/-- **`LogsIn` with no logarithm at a branch point above `x = 0`**: `y² = p(x)`, `p(0) = 0`,
`p` of odd degree. A function without zeros and poles over `x ≠ 0` has its square a constant
times a power of `x`. -/
theorem logsIn_branch (hn2 : S.n = 2) (hp0 : S.p.eval 0 = 0) (hodd : Odd S.p.natDegree) (η : C)
    (hx : S.x′ = aeval S.x (Polynomial.C η * X)) (W : Fin 0 → L) : S.LogsIn K W := by
  intro z hz hgen
  set r := S.ordAt K z 0 0 with hr
  set y1 := z ^ 2 * S.xE ^ (-r) with hy1
  have hy10 : y1 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hz) (zpow_ne_zero _ S.xE_ne)
  have h0 : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K y1 α β' = 0 := by
    intro α β' hv
    rw [hy1, S.ordAt_mul hv (pow_ne_zero 2 hz) (zpow_ne_zero _ S.xE_ne), S.ordAt_pow hv,
      S.ordAt_zpow hv, S.ordAt_xE α β' hv]
    by_cases hα : α = 0
    · subst hα
      have hβ : β' = 0 := by
        rw [eval_zero_map, hp0, map_zero, hn2] at hv
        exact pow_eq_zero_iff (two_ne_zero) |>.mp hv
      subst hβ
      rw [hn2]
      simp only [if_true]
      push_cast
      ring
    · rw [hgen α β' hv hα]; simp [hα]
  obtain ⟨p, q, κ, hκ, hUe, hpell, -⟩ := S.pell_of_div_eq (K := K) hn2
    (fun j : Fin 0 ↦ j.elim0) (fun j ↦ j.elim0) (fun a ↦ a.elim0) (fun j ↦ j.elim0)
    (fun j ↦ j.elim0) y1 hy10 (fun α β' hv ↦ by rw [h0 α β' hv]; simp)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hpell
  set φ := algebraMap C K with hφ
  have hq : q = 0 := by
    by_contra hq
    have hqK : q.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hq
    have hAd : (S.p.map φ).natDegree = S.p.natDegree := natDegree_map φ
    have hSp0 : S.p ≠ 0 := fun h ↦ by
      rw [h, natDegree_zero] at hodd
      exact (by decide : ¬ Odd 0) hodd
    have hA0 : S.p.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hSp0
    have hqq : q.map φ * q.map φ ≠ 0 := mul_ne_zero hqK hqK
    have hAqq : (S.p.map φ * (q.map φ * q.map φ)).natDegree =
        S.p.natDegree + ((q.map φ).natDegree + (q.map φ).natDegree) := by
      rw [natDegree_mul hA0 hqq, natDegree_mul hqK hqK, hAd]
    have hpp : p.map φ * p.map φ = S.p.map φ * (q.map φ * q.map φ) + Polynomial.C κ := by
      linear_combination hpell
    obtain ⟨k, hk⟩ := hodd
    by_cases hp : p.map φ = 0
    · rw [hp, mul_zero] at hpp
      have := congrArg natDegree hpp
      rw [natDegree_zero, natDegree_add_C, hAqq] at this
      omega
    · have := congrArg natDegree hpp
      rw [natDegree_mul hp hp, natDegree_add_C, hAqq] at this
      omega
  subst hq
  rw [Polynomial.map_zero, mul_zero, mul_zero, sub_zero, ← Polynomial.map_mul] at hpell
  have hdeg : p.natDegree = 0 := by
    have := congrArg natDegree hpell
    rw [natDegree_C, natDegree_map] at this
    by_cases hp : p = 0
    · rw [hp]; rfl
    · rw [natDegree_mul hp hp] at this; omega
  obtain ⟨γ, rfl⟩ := natDegree_eq_zero.mp hdeg
  have hγ0 : γ ≠ 0 := fun h0 ↦ hκ (by
    rw [h0, map_zero, zero_mul, Polynomial.map_zero] at hpell
    exact (Polynomial.C_eq_zero.mp hpell.symm))
  have hγ : algebraMap C L γ = ((y1 : C⟮S.x⟯⟮S.y⟯) : L) := by
    rw [hUe, IntermediateField.coe_add, IntermediateField.coe_mul, S.polyX_coe, S.polyX_coe,
      aeval_C, map_zero, zero_mul, add_zero]
  have hzL0 : (z : L) ≠ 0 := fun h ↦ hz (Subtype.ext h)
  have hzL : (z : L) ^ 2 = algebraMap C L γ * S.x ^ r := by
    have e1 : ((y1 : C⟮S.x⟯⟮S.y⟯) : L) = (z : L) ^ 2 * S.x ^ (-r) := by
      rw [hy1, IntermediateField.coe_mul, S.xE_zpow_coe, IntermediateField.coe_pow]
    rw [hγ, e1, mul_assoc, ← zpow_add₀ S.x_ne_zero, neg_add_cancel, zpow_zero, mul_one]
  have hl := congrArg logDeriv hzL
  rw [logDeriv_pow, logDeriv_mul (a := algebraMap C L γ) (b := S.x ^ r)
    ((_root_.map_ne_zero _).mpr hγ0) (zpow_ne_zero _ S.x_ne_zero),
    (logDeriv_algebraMap γ : logDeriv (algebraMap C L γ) = _), logDeriv_zpow' _ S.x_ne_zero,
    S.logDeriv_x' η hx] at hl
  refine ⟨(logDeriv γ + r * η) / 2, fun _ ↦ 0, ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, map_div₀, map_add, map_mul,
    map_intCast, map_ofNat]
  push_cast at hl ⊢
  linear_combination (1 / 2 : L) * hl

end SuperData

end Differential

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

section Check

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- **The decision without poles at a branch point above `t = 0`**: `A(0) = 0`, `A` of odd
degree; the solvability of `y′ + ½ (A′/A) y = B/(tᵏ Aˡ)`. -/
def keDecideBr (m : ℕ) (A B : GPoly (LC m)) (k l : ℕ) : Option Bool :=
  if (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = true ∧ degG (MO Fc ks m) A % 2 = 1
  then
    some (rdeOKFr Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A) ((B, denC Fc ks m k l A) : LC (m + 1)))
  else none

end Check

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

open Classical in
/-- **Forward at a branch point**: a Liouville form gives a solution of the Risch equation. -/
theorem ke_forward_br (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = true)
    (hodd : degG (MO Fc ks m) A % 2 = 1)
    (θ : L) (hθ : θ ^ 2 = T.evP m A) (B : GPoly (LC m)) (k l : ℕ) {ι : Type} (sI : Finset ι)
    (c u : ι → L) (hcd : ∀ i ∈ sI, (c i)′ = 0)
    (hu : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (v : L) (hv : v ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (heq : T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ = v′ + ∑ i ∈ sI, c i * logDeriv (u i)) :
    rdeOKFr Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A)
      ((B, denC Fc ks m k l A) : LC (m + 1)) = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hsq := GPoly.squarefreeCheck_sound (T.MP m hTm) hsqc
  have hdeg1 : (GPoly.toPoly (T.MP m hTm) A).natDegree = degG (MO Fc ks m) A :=
    (degG_eq (T.MP m hTm) A).symm
  have hdegA : 0 < (GPoly.toPoly (T.MP m hTm) A).natDegree := by rw [hdeg1]; exact hdegpos
  set S := T.keS m hTr A hsq hdegA θ hθ 1 one_ne_zero with hS
  have hSp : S.p = GPoly.toPoly (T.MP m hTm) A := T.keS1_p m hTr A hsq hdegA θ hθ
  have hp0 : S.p.eval 0 = 0 := by
    rw [hSp, T.toPoly_eval_zero m hTm]
    exact ((T.MP m hTm).isZero_iff _).mp ha0
  have hoddS : Odd S.p.natDegree := by
    rw [hSp, hdeg1]; exact Nat.odd_iff.mpr hodd
  have hlogs := S.logsIn_branch (K := AlgebraicClosure (T.F m)) rfl hp0 hoddS ((T.val m g)′)
    (T.keS_hx m hTr A hsq hdegA θ hθ 1 one_ne_zero (by omega) hk)
    (fun j : Fin 0 ↦ T.evP m ((fun j : Fin 0 ↦ ([] : GPoly (LC m))) j) +
      T.evP m ((fun j : Fin 0 ↦ ([] : GPoly (LC m))) j) * S.y)
  obtain ⟨aa, haa, e, -, hae⟩ := T.ke_core_logs m hTr A hsq hdegA θ hθ MS.hyp (by omega) hk
    (fun _ : Fin 0 ↦ []) (fun _ : Fin 0 ↦ []) (fun j ↦ j.elim0) hlogs B k l sI c u hcd hu v hv
    heq
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hae
  have hspec := MS.rde _ (T.kpFr_ok m hTr 1 2 A)
  refine (T.rdeOKFr_iff (m + 1) hTr _ hspec _).mp ⟨⟨aa, haa⟩, Subtype.ext ?_⟩
  rw [IntermediateField.coe_add, IntermediateField.coe_mul, MTower.coe_deriv, T.sem_kpFr m hTr,
    T.sem_frac_code m hTr, T.evP_denC m hTm, ← hae]
  push_cast
  ring

variable [Fact (Irreducible (toPoly (fKc Fc)))]

open Classical in
/-- **`keDecideBr` is correct**: whenever it answers `some b`, the integral of
`B(t) θ / (tᵏ Aˡ)` (`θ² = A(t)`, `t` an exponential level, `A(0) = 0`, odd degree) is
elementary exactly when `b = true`. -/
theorem keDecideBr_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (b : Bool)
    (hdec : keDecideBr Fc ks lv m A B k l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) ↔ b = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hA0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
  have hspecA := MS.rde _ (T.kpFr_ok m hTr 1 2 A)
  unfold keDecideBr at hdec
  split_ifs at hdec with hok
  obtain ⟨ha0, hodd⟩ := hok
  obtain rfl := Option.some.inj hdec
  constructor
  · intro hf
    obtain ⟨E, _, _, _, TE, θE, -, ι, sI, c, u, v, hTEn, hθE, -, -, hcd, hu, hv, heq⟩ :=
      T.ke_lift hmon hdeg m hn hc A θ hθ hgen B k l hf 1 one_ne_zero
    exact TE.ke_forward_br hmon hdeg m hTEn hc hk A hsqc hdegpos ha0 hodd θE hθE B k l sI c u
      hcd hu v hv heq
  · intro h
    exact (T.ke_backward_plain m hTr A B k l θ hθ hA0 hspecA h).hasElementaryIntegral

end MTower

end Curves.MT
