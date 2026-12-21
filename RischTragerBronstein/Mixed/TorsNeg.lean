import RischTragerBronstein.Mixed.TorsChain
import RischTragerBronstein.Mixed.SupPrinCongr
import RischTragerBronstein.Algebraic.SupBranchR

/-!
# Non-torsion certificates by the group law modulo primes (a192)

`torsDecideCh` (`Mixed/TorsChain.lean`) proves from two chain certificates that a torsion class
`Γ` has order dividing `t = gcd(N_p p^e, N_q q^e)`, and then tests `t Γ` over the field
(`prinTestKK`): a linear system with `t · deg Γ` unknowns over the number field. When the residue
divisor has degree in the thousands (`x y/(y + x)` on `y³ = −x³ + 2x² + 3x + 1`: degree 2314 on
eight points of a curve of genus 1) the columns of that system cannot even be written down.

Here the last test is made modulo a prime as well:

* **`chainNegOK_sound`**: on one family `V` of points of the curve over a field, if the divisors
  `R_k` are principal (checked relations of small degree), `∑ z_k R_k + D = N m` pointwise on `V`
  and `D` is *not* principal (the exact test, on the small divisor `D`), then `N · (m)` is not
  principal (`PrincipalMulN.congrSum` backwards).
* **`not_principal_of_chainNeg`**: at a checked prime of good reduction, such a certificate for the
  reduced divisor proves that `N Γ` is not principal over the field (`NegRed.principal_reduce`: a
  principal divisor with integral points reduces to a principal divisor).
* `torsDecideNT`, **`torsDecideNT_spec`**: chains of multiples `N_p`, `N_q` at two primes `p ≠ q`
  and a negative certificate for `t = gcd(N_p p^e, N_q q^e)` at a prime `ℓ` (which may be `p` or
  `q`) prove that no multiple of `Γ` is principal. The answer is `some none` or `none`.
* `torsOracleNT`, **`torsOracleNT_spec`**: `TorsSpecN`, whatever the proposal.

On a curve of genus 1 the certificates are the steps of the group law (`Mixed/TorsNegProp.lean`,
untrusted): no linear system of size above `4` is solved anywhere, whatever the degree of `Γ`.
-/

open Polynomial CPoly CPoly.Kron

namespace Sup

section Scale

variable {R : Type*} [CommRing R]

/-- `N · (m)` and `1 · (N m)`. -/
lemma principalMulN_scaleN (f : R[X]) (n d : ℕ) {r : ℕ} (α β : Fin r → R) (mq : Fin r → ℕ)
    (N : ℕ) :
    PrincipalMulN f n d α β mq N ↔ PrincipalMulN f n d α β (fun q ↦ N * mq q) 1 := by
  unfold PrincipalMulN
  simp only [one_mul, Finset.mul_sum]

end Scale

/-! ### A principal divisor reduces to a principal divisor

`Sup.MR.principal_reduce` (`Mixed/MumRed.lean`, a109) with its two lemmas, word for word:
`MumRed.lean` is downstream of the front ends of `Algebraic/SupMobFront.lean`, which use the
oracle of this file. -/

namespace NegRed

section Reduce

variable {p : ℕ} [hp : Fact p.Prime]

local notation "ιp" => algebraMap ℤ_[p] ℚ_[p]
local notation "ρp" => IsLocalRing.residue ℤ_[p]

/-- A bivariate polynomial over `ℚ_p` with integral coefficients is the image of one over
`ℤ_p`. -/
lemma exists_lift_bivar (W : ℚ_[p][X][X]) (h : ∀ j a, ‖(W.coeff j).coeff a‖ ≤ 1) :
    ∃ W' : ℤ_[p][X][X], W'.map (mapRingHom ιp) = W := by
  have hW : W ∈ (mapRingHom (mapRingHom ιp)).range := by
    rw [mem_map_range]
    intro j
    rw [mem_map_range]
    intro a
    exact ⟨⟨_, h j a⟩, rfl⟩
  obtain ⟨W', hW'⟩ := hW
  exact ⟨W', hW'⟩

/-- Divided by its coefficient of largest norm, a non-zero bivariate polynomial over `ℚ_p` has
integral coefficients and a coefficient `1`. -/
lemma exists_normalize (W : ℚ_[p][X][X]) (hW : W ≠ 0) :
    ∃ c : ℚ_[p], c ≠ 0 ∧ (∀ j a, ‖((C (C c) * W).coeff j).coeff a‖ ≤ 1) ∧
      ∃ j a, ((C (C c) * W).coeff j).coeff a = 1 := by
  classical
  set s : Finset (Σ _ : ℕ, ℕ) := W.support.sigma fun j ↦ (W.coeff j).support with hs
  have hne : s.Nonempty := by
    obtain ⟨j, hj⟩ : ∃ j, W.coeff j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hW (Polynomial.ext fun j ↦ by rw [h j, coeff_zero])
    obtain ⟨a, ha⟩ : ∃ a, (W.coeff j).coeff a ≠ 0 := by
      by_contra h
      push_neg at h
      exact hj (Polynomial.ext fun a ↦ by rw [h a, coeff_zero])
    exact ⟨⟨j, a⟩, Finset.mem_sigma.mpr ⟨mem_support_iff.mpr hj, mem_support_iff.mpr ha⟩⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s (fun x ↦ ‖(W.coeff x.1).coeff x.2‖) hne
  have hx0 : (W.coeff x.1).coeff x.2 ≠ 0 := mem_support_iff.mp (Finset.mem_sigma.mp hx).2
  set c0 := (W.coeff x.1).coeff x.2 with hc0
  have hco : ∀ j a, ((C (C c0⁻¹) * W).coeff j).coeff a = c0⁻¹ * (W.coeff j).coeff a := by
    intro j a
    rw [coeff_C_mul, coeff_C_mul]
  refine ⟨c0⁻¹, inv_ne_zero hx0, fun j a ↦ ?_, x.1, x.2, by rw [hco, ← hc0, inv_mul_cancel₀ hx0]⟩
  rw [hco, norm_mul, norm_inv]
  by_cases h0 : (W.coeff j).coeff a = 0
  · rw [h0, norm_zero, mul_zero]
    exact zero_le_one
  · have hmem : (⟨j, a⟩ : Σ _ : ℕ, ℕ) ∈ s :=
      Finset.mem_sigma.mpr ⟨mem_support_iff.mpr (fun h ↦ h0 (by rw [h, coeff_zero])),
        mem_support_iff.mpr h0⟩
    have := hmax _ hmem
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hx0), mul_one]
    exact this

set_option maxHeartbeats 800000 in
/-- **A principal multiple over `ℚ_p` reduces to a principal multiple modulo `p`** (integral
points with unit ordinates, `n` a unit). -/
theorem principal_reduce (f : ℤ_[p][X]) {n : ℕ} (hn : 0 < n) (hnu : IsUnit (n : ℤ_[p]))
    {d r : ℕ} (α β : Fin r → ℤ_[p]) (mq : Fin r → ℕ) (hβu : ∀ q, IsUnit (β q))
    (hβf : ∀ q, β q ^ n = f.eval (α q)) {s : ℕ}
    (h : PrincipalMulN (f.map ιp) n d (fun q ↦ ιp (α q)) (fun q ↦ ιp (β q)) mq s) :
    PrincipalMulN (f.map ρp) n d (fun q ↦ ρp (α q)) (fun q ↦ ρp (β q)) mq s := by
  classical
  obtain ⟨W, hW0, hWs, hWv⟩ := h
  obtain ⟨c, hc0, hcle, j₀, a₀, hc1⟩ := exists_normalize W hW0
  obtain ⟨W', hW'⟩ := exists_lift_bivar _ hcle
  have hιi : Function.Injective ιp := IsFractionRing.injective ℤ_[p] ℚ_[p]
  have hcoef : ∀ j a, ιp ((W'.coeff j).coeff a) = ((C (C c) * W).coeff j).coeff a := by
    intro j a
    rw [← hW', coeff_map, coe_mapRingHom, coeff_map]
  refine ⟨W'.map (mapRingHom ρp), ?_, ?_, fun q ↦ ?_⟩
  · intro h0
    have h1 : ((W'.map (mapRingHom ρp)).coeff j₀).coeff a₀ = 0 := by rw [h0]; simp
    have h2 : (W'.coeff j₀).coeff a₀ = 1 := hιi (by rw [hcoef, hc1, map_one])
    rw [coeff_map, coe_mapRingHom, coeff_map, h2, map_one] at h1
    exact one_ne_zero h1
  · intro j a hja
    apply hWs j a
    intro h0
    apply hja
    have h3 : (W'.coeff j).coeff a = 0 :=
      hιi (by rw [hcoef, coeff_C_mul, coeff_C_mul, h0, mul_zero, map_zero])
    rw [coeff_map, coe_mapRingHom, coeff_map, h3, map_zero]
  · have hv1 := (hWv q).C_mul c
    rw [← hW'] at hv1
    have hu : IsUnit ((n : ℤ_[p]) * β q ^ (n - 1)) := hnu.mul ((hβu q).pow _)
    have hV : ∃ V, IsBranchN f n (α q) (β q) (s * mq q) V := by
      rcases Nat.eq_zero_or_pos (s * mq q) with h0 | h0
      · refine ⟨C (β q), by rw [coeff_C_zero], ?_⟩
        rw [h0, pow_zero]
        exact one_dvd _
      · obtain ⟨V, hV⟩ := exists_branchN f hn hu (hβf q) (s * mq q - 1)
        exact ⟨V, by rwa [Nat.sub_add_cancel h0] at hV⟩
    obtain ⟨V, hV⟩ := hV
    have hu' : IsUnit ((n : ℚ_[p]) * ιp (β q) ^ (n - 1)) := by
      have := hu.map ιp
      rwa [map_mul, map_pow, map_natCast] at this
    have hv2 := vanishAtN_of_map ιp hιi hn hV hu' hv1
    exact hv2.mapR ρp

end Reduce

end NegRed

/-! ### The check of a negative chain -/

section Check

variable {F : Type*} [Field F] [DecidableEq F]

/-- **The check of a negative chain**: `V` distinct points of the curve with labels, `m` the given
divisor `l`, every `R_k` principal by its relation, `∑ z_k R_k + D = N m` at every point, and `D`
not principal (the exact test). -/
def chainNegOK (f : CPoly F) (n : ℕ) (l V : List (F × F × ℕ)) (m D : List ℕ)
    (rels : List (List ℕ × ℤ × List F)) (N : ℕ) : Bool :=
  decide (f.getD (f.length - 1) 0 ≠ 0) && decide (0 < f.length - 1) &&
  decide ((V.map fun v ↦ (v.1, v.2.1)).Nodup) &&
  V.all (fun v ↦ decide (v.2.1 ≠ 0 ∧ v.2.1 ^ n = evalC f v.1)) &&
  decide (chNZ (chDiv V m) = chNZ l) &&
  rels.all (fun e ↦ chRel f n V e.1 e.2.2) &&
  V.all (fun v ↦ decide ((rels.map fun e ↦ e.2.1 * (e.1.getD v.2.2 0 : ℤ)).sum +
    (D.getD v.2.2 0 : ℤ) = (N : ℤ) * (m.getD v.2.2 0 : ℤ))) &&
  (supPrincipalC f n (f.length - 1)
    (gammaL (fun i : Fin V.length ↦ (V.get i).1) (fun i ↦ (V.get i).2.1)
      (fun i ↦ D.getD (V.get i).2.2 0) 1)
    (1 * ∑ i : Fin V.length, D.getD (V.get i).2.2 0)).isNone

/-- **An accepted negative chain proves `N Γ` not principal.** -/
theorem chainNegOK_sound [PerfectField F] (f : CPoly F) {n : ℕ} (hn : 0 < n) (hnF : (n : F) ≠ 0)
    (hsq : Squarefree (toPoly f)) (hcop : Nat.Coprime n (f.length - 1))
    {l V : List (F × F × ℕ)} {m D : List ℕ} {rels : List (List ℕ × ℤ × List F)} {N : ℕ}
    (hok : chainNegOK f n l V m D rels N = true) {r : ℕ} (α β : Fin r → F) (mq : Fin r → ℕ)
    (hl : gammaL α β mq 1 = l) : ¬ PrincipalMulN (toPoly f) n (f.length - 1) α β mq N := by
  simp only [chainNegOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hlc, hpd⟩, hnd⟩, hval⟩, hfil⟩, hrel⟩, hz⟩, hD⟩ := hok
  intro hP
  have hdeg : (toPoly f).natDegree = f.length - 1 := natDegree_of_last hlc
  have hVnd : V.Nodup := List.Nodup.of_map _ hnd
  have hvalV : ∀ v ∈ V, v.2.1 ≠ 0 ∧ v.2.1 ^ n = (toPoly f).eval v.1 := fun v hvV ↦ by
    have := hval v hvV
    rw [evalC_eq] at this
    exact this
  have hinjV : Function.Injective fun i : Fin V.length ↦ ((V.get i).1, (V.get i).2.1) := by
    intro i j hij
    have := List.inj_on_of_nodup_map hnd (List.get_mem V i) (List.get_mem V j) hij
    exact (List.Nodup.get_inj_iff hVnd).mp this
  have hpd' : 0 < (toPoly f).natDegree := hdeg ▸ hpd
  have hR : ∀ e ∈ rels, PrincipalMulN (toPoly f) n (toPoly f).natDegree
      (fun i : Fin V.length ↦ (V.get i).1) (fun i ↦ (V.get i).2.1)
      (fun i ↦ e.1.getD (V.get i).2.2 0) 1 := by
    intro e he
    have h := hrel e he
    unfold chRel at h
    have hΓ : ∀ q ∈ chNZ (chDiv V e.1),
        (n : F) * q.2.1 ^ (n - 1) ≠ 0 ∧ q.2.1 ^ n = (toPoly f).eval q.1 := by
      intro q hq
      obtain ⟨v, hvV, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
      exact ⟨mul_ne_zero hnF (pow_ne_zero _ (hvalV v hvV).1), (hvalV v hvV).2⟩
    have h1 := prinL_of_relOK f hn _ _ hΓ h
    rw [hdeg]
    exact (prinL_map_iff (toPoly f) n (f.length - 1) V (fun k ↦ e.1.getD k 0) 1).mp
      ((prinL_filter _ _ _ _ _).mp h1)
  -- the hypothesis, on the family `V`
  rw [principalMulN_iff_gammaL, hl, ← prinL_filter] at hP
  have hfil' : (l.filter fun q ↦ decide (q.2.2 ≠ 0)) = chNZ (chDiv V m) := hfil.symm
  rw [hfil'] at hP
  have hPV := (prinL_map_iff (toPoly f) n (f.length - 1) V (fun k ↦ m.getD k 0) N).mp
    ((prinL_filter _ _ _ _ _).mp hP)
  rw [principalMulN_scaleN, ← hdeg] at hPV
  -- along the relations, to `D`
  have hPD := PrincipalMulN.congrSum (toPoly f) hn hsq hpd' (by rw [hdeg]; exact hcop) hnF
    (fun i : Fin V.length ↦ (V.get i).1) (fun i ↦ (V.get i).2.1) hinjV
    (fun i ↦ (hvalV _ (List.get_mem V i)).1) (fun i ↦ (hvalV _ (List.get_mem V i)).2)
    (fun (k : Fin rels.length) (i : Fin V.length) ↦ (rels.get k).1.getD (V.get i).2.2 0)
    (fun k ↦ -(rels.get k).2.1)
    (fun i ↦ N * m.getD (V.get i).2.2 0) (fun i ↦ D.getD (V.get i).2.2 0)
    (fun k ↦ hR _ (List.get_mem rels k))
    (fun i ↦ by
      have h1 := hz _ (List.get_mem V i)
      have h2 : (rels.map fun e ↦ e.2.1 * (e.1.getD (V.get i).2.2 0 : ℤ)).sum =
          ∑ k : Fin rels.length, (rels.get k).2.1 * ((rels.get k).1.getD (V.get i).2.2 0 : ℤ) := by
        rw [← List.sum_ofFn]
        congr 1
        exact List.ext_get (by simp) fun k h1 h2 ↦ by simp
      rw [h2] at h1
      simp only [neg_mul, Finset.sum_neg_distrib]
      push_cast
      linarith) hPV
  rw [hdeg] at hPD
  have htest := (principalMulN_iff_test f hn (f.length - 1) _ _ _
    (fun i : Fin V.length ↦ ⟨mul_ne_zero hnF (pow_ne_zero _ (hvalV _ (List.get_mem V i)).1),
      (hvalV _ (List.get_mem V i)).2⟩) 1).mp hPD
  rw [Option.isNone_iff_eq_none] at hD
  rw [hD] at htest
  cases htest

end Check

/-! ### The check modulo `p` -/

section Decide

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [DecidableEq K]

/-- **The check "`N Γ̄` is not principal modulo `p`" by a negative chain** (the certificate `c`
with the divisor `D`). -/
def chainNegR (R : RedFns p K) (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K)
    (mu : Fin r → ℕ) (c : ChainCert) (D : List ℕ) : Bool :=
  chainNegOK (fK.map R.red) n (gammaL (fun q ↦ R.red (α q)) (fun q ↦ R.red (β q)) mu 1)
    (c.V.map fun v ↦ ((v.1 : ZMod p), (v.2.1 : ZMod p), v.2.2)) c.m D
    (c.rels.map fun e ↦ (e.1, e.2.1, e.2.2.map fun a ↦ (a : ZMod p))) c.N

/-- Principality over the residue field of `ℤ_p`, read in `ZMod p`. -/
lemma principal_zmod_of_res (R : RedFns p K) (φ : K →+* ℚ_[p]) {fK : CPoly K} {n : ℕ} {r : ℕ}
    {α β : Fin r → K} (D : SupGoodData p φ (CPoly.toPoly fK) n α β)
    (hDf : D.f.map PadicInt.toZMod = CPoly.toPoly (fK.map R.red))
    (hDα : ∀ q, PadicInt.toZMod (D.α q) = R.red (α q))
    (hDβ : ∀ q, PadicInt.toZMod (D.β q) = R.red (β q)) (mq : Fin r → ℕ) {d m : ℕ}
    (h : PrincipalMulN (D.f.map (IsLocalRing.residue ℤ_[p])) n d
      (fun i ↦ IsLocalRing.residue ℤ_[p] (D.α i)) (fun i ↦ IsLocalRing.residue ℤ_[p] (D.β i))
      mq m) :
    PrincipalMulN (CPoly.toPoly (fK.map R.red)) n d (fun q ↦ R.red (α q))
      (fun q ↦ R.red (β q)) mq m := by
  have hP' := h.map (PadicInt.residueField (p := p)).toRingHom
  have e0 : ∀ z : ℤ_[p], (PadicInt.residueField (p := p)).toRingHom
      (IsLocalRing.residue ℤ_[p] z) = PadicInt.toZMod z := fun z ↦ by
    rw [PadicInt.toZMod_eq_residueField_comp_residue]
    rfl
  have e1 : (D.f.map (IsLocalRing.residue ℤ_[p])).map
      (PadicInt.residueField (p := p)).toRingHom = CPoly.toPoly (fK.map R.red) := by
    rw [← hDf, Polynomial.map_map]
    congr 1
  rw [e1] at hP'
  simp only [e0, hDα, hDβ] at hP'
  exact hP'

/-- **An accepted negative chain modulo a checked prime of good reduction: `N Γ` is not principal
over the field.** -/
theorem not_principal_of_chainNeg (R : RedFns p K) (φ : K →+* ℚ_[p]) (hR : RedValid p R φ)
    {fK : CPoly K} {n g r : ℕ} {α β : Fin r → K} (mu : Fin r → ℕ) {xs ys : List (ZMod p)}
    {ζ0 : ZMod p} {lam : List (List (ZMod p))} (hg : supCheckR p R fK n g α β xs ys ζ0 lam)
    (hcop : Nat.Coprime n (fK.length - 1)) {c : ChainCert} {D : List ℕ}
    (h : chainNegR R fK n α β mu c D = true) :
    ¬ PrincipalMulN (CPoly.toPoly fK) n (fK.length - 1) α β mu c.N := by
  intro hPK
  obtain ⟨hdeg, hsq, hnk, hαk, hβk, hβf⟩ := zmod_factsR R φ hR hg
  obtain ⟨Dg, hDf, hDα, hDβ⟩ := supCheckR_spec R φ hR hg
  have hn2 : 2 ≤ n := hg.1
  have hn : 0 < n := by omega
  have hlen : (fK.map R.red).length - 1 = fK.length - 1 := by rw [List.length_map]
  -- the reduction of the principal divisor
  have hred := hPK.map φ
  have e1 : (fun q ↦ φ (α q)) = fun q ↦ algebraMap ℤ_[p] ℚ_[p] (Dg.α q) := funext Dg.hαmap
  have e2 : (fun q ↦ φ (β q)) = fun q ↦ algebraMap ℤ_[p] ℚ_[p] (Dg.β q) := funext Dg.hβmap
  rw [Dg.hfmap, e1, e2] at hred
  have hres := NegRed.principal_reduce Dg.f hn Dg.hnu Dg.α Dg.β mu Dg.hβu Dg.hβf hred
  have hz := principal_zmod_of_res R φ Dg hDf hDα hDβ mu hres
  have hneg := chainNegOK_sound (fK.map R.red) hn hnk hsq (by rw [hlen]; exact hcop) h
    (fun q ↦ R.red (α q)) (fun q ↦ R.red (β q)) mu rfl
  rw [hlen] at hneg
  exact hneg hz

/-- **The non-torsion decision at three reductions**: chains of multiples of the orders modulo
`p` and `q`, and a negative chain modulo `ℓ` for the multiple `t` that a torsion class would
have. The answer is `some none` (not torsion) or `none`. -/
def torsDecideNT {q ℓ : ℕ} [Fact q.Prime] [Fact ℓ.Prime] (Rp : RedFns p K) (Rq : RedFns q K)
    (Rl : RedFns ℓ K) (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K) (mu : Fin r → ℕ)
    (cp cq cn : ChainCert) (D : List ℕ) : Option (Option ℕ) :=
  if 1 ≤ cp.N ∧ 1 ≤ cq.N ∧ chainTestR Rp fK n α β mu cp = true ∧
      chainTestR Rq fK n α β mu cq = true ∧
      cn.N = Nat.gcd (cp.N * p ^ (cp.N + cq.N)) (cq.N * q ^ (cp.N + cq.N)) ∧
      chainNegR Rl fK n α β mu cn D = true then
    some none
  else none

/-- **Correctness of the non-torsion decision.** -/
theorem torsDecideNT_spec [CharZero K] {q ℓ : ℕ} [hq : Fact q.Prime] [hl : Fact ℓ.Prime]
    (hpq : p ≠ q)
    (Rp : RedFns p K) (φp : K →+* ℚ_[p]) (hRp : RedValid p Rp φp)
    (Rq : RedFns q K) (φq : K →+* ℚ_[q]) (hRq : RedValid q Rq φq)
    (Rl : RedFns ℓ K) (φl : K →+* ℚ_[ℓ]) (hRl : RedValid ℓ Rl φl)
    {fK : CPoly K} {n : ℕ} (hsqK : Squarefree (CPoly.toPoly fK))
    (hcop : Nat.Coprime n (fK.length - 1)) {r : ℕ} {α β : Fin r → K} (mu : Fin r → ℕ)
    (hP : Function.Injective fun i ↦ (α i, β i))
    (hv : ∀ i, β i ≠ 0 ∧ β i ^ n = (CPoly.toPoly fK).eval (α i)) (cp cq cn : ChainCert)
    (D : List ℕ)
    {gp : ℕ} {xsp ysp : List (ZMod p)} {ζp : ZMod p} {lamp : List (List (ZMod p))}
    (hgp : supCheckR p Rp fK n gp α β xsp ysp ζp lamp)
    {gq : ℕ} {xsq ysq : List (ZMod q)} {ζq : ZMod q} {lamq : List (List (ZMod q))}
    (hgq : supCheckR q Rq fK n gq α β xsq ysq ζq lamq)
    {gl : ℕ} {xsl ysl : List (ZMod ℓ)} {ζl : ZMod ℓ} {laml : List (List (ZMod ℓ))}
    (hgl : supCheckR ℓ Rl fK n gl α β xsl ysl ζl laml) :
    (∀ N, torsDecideNT Rp Rq Rl fK n α β mu cp cq cn D = some (some N) →
      1 ≤ N ∧ PrincipalMulN (CPoly.toPoly fK) n (fK.length - 1) α β mu N) ∧
    (torsDecideNT Rp Rq Rl fK n α β mu cp cq cn D = some none →
      ∀ N, 1 ≤ N → ¬ PrincipalMulN (CPoly.toPoly fK) n (fK.length - 1) α β mu N) := by
  unfold torsDecideNT
  split_ifs with hh
  · refine ⟨fun N hN ↦ (by cases hN), fun _ N hN1 hPN ↦ ?_⟩
    obtain ⟨hp1, hq1, hcp, hcq, ht, hneg⟩ := hh
    have hspec := torsDecideH_spec hpq Rp φp hRp Rq φq hRq hsqK hcop mu hP hv cp.N cq.N hgp hgq
    have htp := prinTestR_of_chain Rp φp hRp mu hgp hcop hcp
    have htq := prinTestR_of_chain Rq φq hRq mu hgq hcop hcq
    have hnot := not_principal_of_chainNeg Rl φl hRl mu hgl hcop hneg
    rw [ht] at hnot
    unfold torsDecideH at hspec
    rw [if_pos ⟨hp1, hq1, htp, htq⟩] at hspec
    dsimp only at hspec
    split_ifs at hspec with htest
    · exact hnot (hspec.1 _ rfl).2
    · exact hspec.2 rfl N hN1 hPN
  · exact ⟨fun N hN ↦ (by cases hN), fun h ↦ (by cases h)⟩

end Decide

/-! ### The oracle -/

section Oracle

variable {K : Type*} [Field K] [DecidableEq K] (redAt : (p : ℕ) → Option (RedFns p K))
variable (cp : CertProv K)

/-- The decision at three given primes. -/
def torsWithNT (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K) (mu : Fin r → ℕ) (p q ℓ : ℕ)
    (c₁ c₂ c₃ : ChainCert) (D : List ℕ) : Option (Option ℕ) :=
  if hp : p.Prime then
    if hq : q.Prime then
      if hl : ℓ.Prime then
        haveI : Fact p.Prime := ⟨hp⟩
        haveI : Fact q.Prime := ⟨hq⟩
        haveI : Fact ℓ.Prime := ⟨hl⟩
        match redAt p, redAt q, redAt ℓ with
        | some Rp, some Rq, some Rl => torsDecideNT Rp Rq Rl fK n α β mu c₁ c₂ c₃ D
        | _, _, _ => none
      else none
    else none
  else none

/-- **The non-torsion oracle**: `hint l = (p, q, ℓ, c_p, c_q, c_ℓ, D)`, the primes checked of good
reduction (`goodPrime`), the certificates checked by `torsDecideNT`. -/
def torsOracleNT
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ℕ × ChainCert × ChainCert × ChainCert × List ℕ))
    (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) : Option (Option ℕ) :=
  let α : Fin l.length → K := fun q ↦ (l.get q).1
  let β : Fin l.length → K := fun q ↦ (l.get q).2.1
  let mu : Fin l.length → ℕ := fun q ↦ (l.get q).2.2
  match hint l with
  | none => none
  | some (p, q, ℓ, c₁, c₂, c₃, D) =>
    if q ≠ p ∧ goodPrime redAt cp fK n α β p = true ∧ goodPrime redAt cp fK n α β q = true ∧
        goodPrime redAt cp fK n α β ℓ = true then
      torsWithNT redAt fK n α β mu p q ℓ c₁ c₂ c₃ D
    else none

set_option maxHeartbeats 1600000 in
-- as `torsOracleCh_spec`
/-- **The non-torsion oracle is correct**, whatever the proposal. -/
theorem torsOracleNT_spec [CharZero K]
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ℕ × ChainCert × ChainCert × ChainCert × List ℕ))
    {fK : CPoly K} {n : ℕ}
    (hsq : Squarefree (CPoly.toPoly fK)) (hcop : Nat.Coprime n (fK.length - 1)) :
    TorsSpecN fK n (torsOracleNT redAt cp hint fK n) := by
  intro r α β mq hv hinj
  set l := gammaL α β mq 1 with hl
  have hlen : l.length = r := by simp [hl, gammaL]
  set e : Fin l.length ≃ Fin r := finCongr hlen with he
  have hget : ∀ q : Fin l.length, l.get q = (α (e q), β (e q), 1 * mq (e q)) := by
    intro q
    simp [hl, gammaL, he]
    exact ⟨rfl, rfl, rfl⟩
  set α' : Fin l.length → K := fun q ↦ (l.get q).1 with hα'
  set β' : Fin l.length → K := fun q ↦ (l.get q).2.1 with hβ'
  set mu' : Fin l.length → ℕ := fun q ↦ (l.get q).2.2 with hmu'
  have eα : α' = fun q ↦ α (e q) := funext fun q ↦ by simp only [hα', hget]
  have eβ : β' = fun q ↦ β (e q) := funext fun q ↦ by simp only [hβ', hget]
  have eμ : mu' = fun q ↦ mq (e q) := funext fun q ↦ by simp only [hmu', hget, one_mul]
  have hiff : ∀ N, PrincipalMulN (CPoly.toPoly fK) n (fK.length - 1) α' β' mu' N ↔
      PrincipalMulN (CPoly.toPoly fK) n (fK.length - 1) α β mq N := fun N ↦ by
    rw [eα, eβ, eμ]; exact principalMulN_reindex _ _ _ e α β mq N
  have hv' : ∀ i, β' i ≠ 0 ∧ β' i ^ n = (CPoly.toPoly fK).eval (α' i) := fun i ↦ by
    rw [eα, eβ]; exact hv (e i)
  have hinj' : Function.Injective fun i ↦ (α' i, β' i) := by
    intro i j h
    rw [eα, eβ] at h
    exact e.injective (hinj h)
  show (∀ N, torsOracleNT redAt cp hint fK n l = some (some N) → _) ∧
    (torsOracleNT redAt cp hint fK n l = some none → _)
  unfold torsOracleNT
  simp only []
  rcases hint l with _ | ⟨p, q, ℓ, c₁, c₂, c₃, D⟩
  · exact ⟨fun N hN ↦ (by cases hN), fun h ↦ (by cases h)⟩
  simp only []
  split_ifs with hc
  · obtain ⟨hqp, hgp, hgq, hgl⟩ := hc
    obtain ⟨hpr, Rp, hRp, gp, xsp, ysp, ζp, lamp, hcp⟩ := goodPrime_spec redAt cp hgp
    obtain ⟨hqr, Rq, hRq, gq, xsq, ysq, ζq, lamq, hcq⟩ := goodPrime_spec redAt cp hgq
    obtain ⟨hlr, Rl, hRl, gl, xsl, ysl, ζl, laml, hcl⟩ := goodPrime_spec redAt cp hgl
    haveI : Fact p.Prime := ⟨hpr⟩
    haveI : Fact q.Prime := ⟨hqr⟩
    haveI : Fact ℓ.Prime := ⟨hlr⟩
    obtain ⟨φp, hφp⟩ := hred p Rp hRp
    obtain ⟨φq, hφq⟩ := hred q Rq hRq
    obtain ⟨φl, hφl⟩ := hred ℓ Rl hRl
    have hspec := torsDecideNT_spec (Ne.symm hqp) Rp φp hφp Rq φq hφq Rl φl hφl hsq hcop mu'
      hinj' hv' c₁ c₂ c₃ D hcp hcq hcl
    unfold torsWithNT
    rw [dif_pos hpr, dif_pos hqr, dif_pos hlr]
    simp only [hRp, hRq, hRl]
    refine ⟨fun N hN ↦ ?_, fun h N hN hP ↦ hspec.2 h N hN ((hiff N).mpr hP)⟩
    obtain ⟨h1, h2⟩ := hspec.1 N hN
    exact ⟨h1, (hiff N).mp h2⟩
  · exact ⟨fun N hN ↦ (by cases hN), fun h ↦ (by cases h)⟩

end Oracle

end Sup
