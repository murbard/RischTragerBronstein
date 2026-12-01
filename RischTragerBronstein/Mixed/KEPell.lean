import RischTragerBronstein.Mixed.KEMain
import RischTragerBronstein.Mixed.KXPellDDecide
import RischTragerBronstein.Mixed.PellEvenLink

/-!
# Square roots over an exponential level without poles: the Manin certificate at `t = 0`

`θ² = A(t)` over `t = exp(…)`, `A` squarefree of odd degree `2g + 1`, `A(0) ≠ 0`, and the
integrand `B(t) θ / (tᵏ Aˡ)`: no pole at a finite place with `t ≠ 0`. In a Liouville form the
logarithms then have divisors supported above `t = 0` and at infinity (`ke_core_nontors`), i.e.
multiples of `P₊ − ∞`, `P₊ = (0, √A(0))`. `keDecide` asks a torsion oracle for the order of that
class when `A(0)` is a constant times a square; in genus `≥ 2` over a transcendental base the
oracle does not answer (`1/√(e⁵ˣ − e³ˣ + x²)`).

* `SuperData.nontors_of_certD`: a certificate `PellManin.CertD p g [0] 0` (the Manin certificate
  with `diff` steps, the one point `0`, reading that point) proves that no multiple of `P₊ − ∞`
  is principal: from `w` with divisor `N (P₊ − ∞)`, `w² x^{−N}` has the finite divisor
  `N (P₊ − P₋)`, which `no_div_multi_gen` excludes.
* `MTower.ke_forward_pell`: then a Liouville form gives a solution of the Risch equation
  `y′ + ½ (A′/A) y = B/(tᵏ Aˡ)` in `Fₘ₊₁` (the integral is `y θ`).
* `keDecidePell`: when the certificate is found (`pellDFind`, untrusted) and checked
  (`pellDChk`), the answer is the solvability of that Risch equation (`rdeOKFr`);
  `keDecidePell_correct`. No torsion oracle, no bound.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace SuperData

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable [Field K] [CharZero K] [Algebra C K] [Differential K] [IsAlgClosed K]
variable (S : SuperData C L)

open Classical in
/-- **`P₊ − ∞` is not torsion, by the Manin certificate at the point `0`.** -/
theorem nontors_of_certD (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (hn2 : S.n = 2) (g : ℕ) (hg : S.p.natDegree ≤ 2 * g + 1) (β₀ : K)
    (hp0 : β₀ ^ 2 = algebraMap C K (S.p.eval 0)) (hβ₀ : β₀ ≠ 0)
    (hcert : PellManin.CertD S.p g [0] 0) :
    ∀ N : ℕ, 0 < N → ¬ S.IsPrincipalS K (gammaP β₀) N := by
  rintro N hN ⟨w, hw0, -, hord⟩
  have hvz : β₀ ^ 2 = (S.p.map (algebraMap C K)).eval (algebraMap C K 0) := by
    rw [hp0, eval_map, eval₂_at_apply]
  have hne : β₀ ≠ -β₀ := fun h ↦ hβ₀ (by
    have h2 : (2 : K) * β₀ = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hx0 : (S.xE ^ N)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero N S.xE_ne)
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
  refine S.no_div_multi_gen (K := K) hK hn2 g hg (fun _ : Fin 1 ↦ (0 : C)) (fun _ ↦ β₀)
    (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ ⟨hβ₀, hvz⟩) (fun _ ↦ N) 0 hN
    (by simpa using hcert) (w ^ 2 * (S.xE ^ N)⁻¹) (mul_ne_zero hw2 hx0) (fun α β' hv ↦ ?_)
  rw [S.ordAt_mul hv hw2 hx0, S.ordAt_pow hv, S.ordAt_inv hv, S.ordAt_pow hv,
    S.ordAt_xE α β' hv, hord (α, β') hv, Fin.sum_univ_one, map_zero]
  by_cases hα : α = 0
  · subst hα
    have hsq : β' ^ 2 = β₀ ^ 2 := by
      rw [hp0, ← hn2, hv, eval_map, ← map_zero (algebraMap C K), eval₂_at_apply]
    have hb0 : β' ≠ 0 := fun h0 ↦ hβ₀ (by
      rw [h0, zero_pow two_ne_zero] at hsq
      exact pow_eq_zero_iff two_ne_zero |>.mp hsq.symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
    · simp [gammaP, hb0]
      ring
    · simp [gammaP, hb0, hne.symm]
  · have h2 : ∀ b : K, (α, β') ≠ ((0 : K), b) := fun b h ↦ hα (congrArg Prod.fst h)
    simp [gammaP, hα, h2]

end SuperData

end Differential

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX PellManin

universe u

section Check

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- The Manin certificate for the one point above `t = 0`, reading it: its search `pellDFind`
(untrusted) and its check `pellDChk`. -/
def kePellChk (m : ℕ) (A : GPoly (LC m)) : Bool :=
  match pellDFind Fc ks m A (degG (MO Fc ks m) A / 2) [(MO Fc ks m).zero] (MO Fc ks m).zero with
  | none => false
  | some p => pellDChk (MO Fc ks m) A (degG (MO Fc ks m) A / 2) [(MO Fc ks m).zero]
      (MO Fc ks m).zero p.1 p.2

/-- **The decision without poles, by the Manin certificate at `t = 0`**: when `A(0) ≠ 0` and the
certificate passes, the solvability of the Risch equation `y′ + ½ (A′/A) y = B/(tᵏ Aˡ)`; no
answer otherwise. It does not depend on any bound. -/
def keDecidePell (m : ℕ) (A B : GPoly (LC m)) (k l : ℕ) : Option Bool :=
  if (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false ∧ kePellChk Fc ks m A = true then
    some (rdeOKFr Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A) ((B, denC Fc ks m k l A) : LC (m + 1)))
  else none

end Check

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

open Classical in
/-- **Forward, by the Manin certificate at `t = 0`**: the Risch equation has a solution. -/
theorem ke_forward_pell (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime 2 (degG (MO Fc ks m) A))
    (ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false)
    (gg : ℕ) (hgg : degG (MO Fc ks m) A ≤ 2 * gg + 1) (hTm : T.Tr m)
    (hcert : PellManin.CertD (GPoly.toPoly (T.MP m hTm) A) gg [0] 0)
    (θ : L) (hθ : θ ^ 2 = T.evP m A) (B : GPoly (LC m)) (k l : ℕ) {ι : Type} (sI : Finset ι)
    (c u : ι → L) (hcd : ∀ i ∈ sI, (c i)′ = 0)
    (hu : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (v : L) (hv : v ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (heq : T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ = v′ + ∑ i ∈ sI, c i * logDeriv (u i)) :
    rdeOKFr Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A)
      ((B, denC Fc ks m k l A) : LC (m + 1)) = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hsq := GPoly.squarefreeCheck_sound (T.MP m hTm) hsqc
  have hdeg1 : (GPoly.toPoly (T.MP m hTm) A).natDegree = degG (MO Fc ks m) A :=
    (degG_eq (T.MP m hTm) A).symm
  have hdegA : 0 < (GPoly.toPoly (T.MP m hTm) A).natDegree := by rw [hdeg1]; exact hdegpos
  have hcopA : Nat.Coprime 2 (GPoly.toPoly (T.MP m hTm) A).natDegree := by rw [hdeg1]; exact hcop
  set a0 := A.getD 0 (MO Fc ks m).zero with ha0def
  set S := T.keS m hTr A hsq hdegA θ hθ 1 one_ne_zero with hS
  have hp0v : S.p.eval 0 = (T.MP m hTm).sem a0 := by
    change (Polynomial.C ((1 : T.F m) ^ 2) * _).eval 0 = _
    rw [eval_mul, eval_C, one_pow, one_mul, T.toPoly_eval_zero m hTm]
  have ha0v : (T.MP m hTm).sem a0 ≠ 0 := fun h0 ↦ by
    rw [← (T.MP m hTm).isZero_iff] at h0; rw [h0] at ha0; exact Bool.noConfusion ha0
  obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap (T.F m) (AlgebraicClosure (T.F m)) (S.p.eval 0)) two_pos
  have hβ0 : β₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hβ₀
    have := (map_eq_zero_iff (algebraMap (T.F m) (AlgebraicClosure (T.F m)))
      (algebraMap (T.F m) (AlgebraicClosure (T.F m))).injective).mp hβ₀.symm
    rw [hp0v] at this
    exact ha0v this
  have hSp : S.p = GPoly.toPoly (T.MP m hTm) A := by
    change Polynomial.C ((1 : T.F m) ^ 2) * GPoly.toPoly (T.MP m hTm) A = _
    rw [one_pow, map_one, one_mul]
  have hgS : S.p.natDegree ≤ 2 * gg + 1 := by rw [hSp, hdeg1]; exact hgg
  have hnt := S.nontors_of_certD (K := AlgebraicClosure (T.F m)) (fun c ↦ deriv_algebraMap c)
    rfl gg hgS β₀ (by rw [hβ₀]) hβ0 (by rw [hSp]; exact hcert)
  obtain ⟨aa, haa, hae⟩ := T.ke_core_nontors m hTr A hsq hdegA θ hθ 1 one_ne_zero MS.hyp
    (by omega) hk hcopA β₀ (by rw [hβ₀]) hβ0 hnt B k l sI c u hcd hu v hv heq
  have hspec := MS.rde _ (T.kpFr_ok m hTr 1 2 A)
  refine (T.rdeOKFr_iff (m + 1) hTr _ hspec _).mp ⟨⟨aa, haa⟩, Subtype.ext ?_⟩
  rw [IntermediateField.coe_add, IntermediateField.coe_mul, MTower.coe_deriv, T.sem_kpFr m hTr,
    T.sem_frac_code m hTr, T.evP_denC m hTm, ← hae]
  push_cast
  ring

variable [Fact (Irreducible (toPoly (fKc Fc)))]

open Classical in
/-- **`keDecidePell` is correct**: whenever it answers `some b`, the integral of
`B(t) θ / (tᵏ Aˡ)` (`θ² = A(t)`, `t` an exponential level) is elementary exactly when
`b = true`. -/
theorem keDecidePell_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime 2 (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (b : Bool)
    (hdec : keDecidePell Fc ks lv m A B k l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) ↔ b = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hA0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
  have hspecA := MS.rde _ (T.kpFr_ok m hTr 1 2 A)
  unfold keDecidePell at hdec
  split_ifs at hdec with hok
  obtain ⟨ha0, hchk⟩ := hok
  obtain rfl := Option.some.inj hdec
  unfold kePellChk at hchk
  split at hchk
  · cases hchk
  rename_i p hp
  constructor
  · intro hf
    obtain ⟨E, _, _, _, TE, θE, -, ι, sI, c, u, v, hTEn, hθE, -, -, hcd, hu, hv, heq⟩ :=
      T.ke_lift hmon hdeg m hn hc A θ hθ hgen B k l hf 1 one_ne_zero
    have MSE := TE.mspecs hmon hdeg lv (m + 1) (by omega) hc
    have hTmE : TE.Tr m := MSE.hyp.tr.of_succ
    have hcert := pellDChk_sound (TE.MP m hTmE) A _ _ _ p.1 p.2 hchk
    rw [List.map_cons, List.map_nil, (TE.MP m hTmE).sem_zero] at hcert
    exact TE.ke_forward_pell hmon hdeg m hTEn hc hk A hsqc hdegpos hcop ha0 _ (by omega) hTmE
      hcert θE hθE B k l sI c u hcd hu v hv heq
  · intro h
    exact (T.ke_backward_plain m hTr A B k l θ hθ hA0 hspecA h).hasElementaryIntegral

end MTower

end Curves.MT
