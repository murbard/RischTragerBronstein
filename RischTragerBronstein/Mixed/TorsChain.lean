import RischTragerBronstein.Mixed.TorsReduce
import RischTragerBronstein.Mixed.SupOrdHint

/-!
# Order certificates in `Jac(𝔽_p)` in any genus: chains of small principal divisors (a185)

`torsDecideH_spec` (`Mixed/TorsHint.lean`) uses of the orders `m_p`, `m_q` of the reduced class
only that `m_p Γ̄` and `m_q Γ̄` are principal modulo `p`, `q`; `prinTestR` proves that by linear
algebra of size `m_p · deg Γ`. On a curve of genus `g ≥ 2` the order is of the size of
`#Jac(𝔽_p) ≈ p^g` (thousands for `g = 3`, `p = 19`), and that test does not end.

Here the principality of `N Γ̄` is proved from a *chain*: a family `V` of rational points of the
reduced curve containing the points of `Γ̄`, a list of effective divisors `R_k` on `V`, each
principal by one checked relation of size `deg R_k` (`≤ 3g` in the proposals), and integers `z_k`
with `∑ z_k R_k = N Γ̄` as divisors on `V`.

* **`PrincipalMulN.zcomb`**: on one family of points, if the divisors of `R_k` are principal and
  `∑ z_k R_k = N m` (`z_k ∈ ℤ`), then `N · (m)` is principal (the function `∏ W_k^{z_k}`; the
  divisor calculus of `PrincipalMulN.lincomb`).
* `chainOK` (the check: distinct valid points, `m` is the given divisor, each `R_k` principal by
  a checked relation on `colsNH`, the integer identity), **`chainOK_sound`**.
* `ChainCert` (a certificate with natural-number entries), `chainTestR` (the check modulo `p`),
  **`prinTestR_of_chain`**: an accepted chain implies `prinTestR … N = true`.
* `torsDecideCh`, **`torsDecideCh_spec`** (the statement of `torsDecideH_spec`), `torsOracleCh`,
  **`torsOracleCh_spec`**: `TorsSpecN`, whatever the proposal.
* `torsOracleKC` (the chain proposal first, then `torsOracleKH`), **`torsOracleKC_spec`**.
-/

open Polynomial CPoly CPoly.Kron IntermediateField Differential Differential.SuperData

namespace Sup

section ZComb

variable {F : Type*} [Field F] [PerfectField F]

lemma zsum_swap {r : ℕ} (L : List ((Fin r → ℕ) × ℤ)) :
    (L.map fun e ↦ e.2 * -((∑ q, e.1 q : ℕ) : ℤ)).sum =
      -∑ q, (L.map fun e ↦ e.2 * (e.1 q : ℤ)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
    push_cast
    rw [mul_neg, Finset.mul_sum]
    ring

/-- **Integer combinations of principal divisors on one family of points.** -/
theorem PrincipalMulN.zcomb (f : F[X]) {n : ℕ} (hn : 0 < n) (hsq : Squarefree f)
    (hd : 0 < f.natDegree) (hcop : Nat.Coprime n f.natDegree) (hnF : (n : F) ≠ 0)
    {r : ℕ} (α β : Fin r → F) (hP : Function.Injective fun q ↦ (α q, β q)) (hβ : ∀ q, β q ≠ 0)
    (hβf : ∀ q, β q ^ n = f.eval (α q)) (L : List ((Fin r → ℕ) × ℤ))
    (hL : ∀ e ∈ L, PrincipalMulN f n f.natDegree α β e.1 1) (m : Fin r → ℕ) (N : ℕ)
    (hsum : ∀ q, (L.map fun e ↦ e.2 * (e.1 q : ℤ)).sum = (N : ℤ) * m q) :
    PrincipalMulN f n f.natDegree α β m N := by
  classical
  set S := stdSuper F f n hn hsq hd hnF with hS
  set Kb := AlgebraicClosure F
  set ι := algebraMap F Kb with hι_def
  have hιi : Function.Injective ι := ι.injective
  have hcopS : Nat.Coprime S.n S.p.natDegree := hcop
  have hpt : ∀ c d : F, d ^ n = f.eval c → (ι d) ^ S.n = (S.p.map ι).eval (ι c) :=
    fun c d h ↦ by
      show (ι d) ^ n = (f.map ι).eval (ι c)
      rw [← map_pow, h, eval_map, eval₂_hom]
  obtain ⟨φ, hφ⟩ := S.ordInf_hom (K := Kb) hcopS
  have hdiv : ∀ (μ : Fin r → ℕ), PrincipalMulN f n f.natDegree α β μ 1 →
      ∃ W : F[X][X], S.elemW W ≠ 0 ∧
      (∀ q, S.ordAt Kb (S.elemW W) (ι (α q)) (ι (β q)) = μ q) ∧
      (∀ a b : Kb, b ^ S.n = (S.p.map ι).eval a → (∀ q, (a, b) ≠ (ι (α q), ι (β q))) →
        S.ordAt Kb (S.elemW W) a b = 0) ∧
      S.ordInf Kb (S.elemW W) = -((∑ q, μ q : ℕ) : ℤ) := by
    intro μ ⟨W, hW0, hWs, hWv⟩
    obtain ⟨h1, -, h3, h4, h5⟩ := S.divisor_of_vanish (K := Kb) hcopS α β (fun q ↦ 1 * μ q) hP
      hβ hβf W hW0 (by rw [← Finset.mul_sum]; exact hWs) hWv
    refine ⟨W, h1, fun q ↦ by rw [h3 q]; push_cast; ring, h4, ?_⟩
    rw [h5, ← Finset.mul_sum, one_mul]
  have key : ∀ L : List ((Fin r → ℕ) × ℤ),
      (∀ e ∈ L, PrincipalMulN f n f.natDegree α β e.1 1) →
      ∃ G, G ≠ 0 ∧
      (∀ q, S.ordAt Kb G (ι (α q)) (ι (β q)) = (L.map fun e ↦ e.2 * (e.1 q : ℤ)).sum) ∧
      (∀ a b : Kb, b ^ S.n = (S.p.map ι).eval a → (∀ q, (a, b) ≠ (ι (α q), ι (β q))) →
        S.ordAt Kb G a b = 0) ∧
      (φ G).order = (L.map fun e ↦ e.2 * -((∑ q, e.1 q : ℕ) : ℤ)).sum := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨1, one_ne_zero, fun q ↦ ?_, fun a b hv _ ↦ ?_, ?_⟩
      · have := S.ordAt_zpow (hpt _ _ (hβf q)) 1 (0 : ℤ)
        simpa using this
      · have := S.ordAt_zpow hv 1 (0 : ℤ)
        simpa using this
      · simp
    | cons e L ih =>
      intro hL
      obtain ⟨G', hG0, hGq, hGz, hGinf⟩ := ih fun e' he' ↦ hL e' (List.mem_cons_of_mem _ he')
      obtain ⟨W, hW0, hWq, hWz, hWinf⟩ := hdiv e.1 (hL e List.mem_cons_self)
      refine ⟨S.elemW W ^ e.2 * G', mul_ne_zero (zpow_ne_zero _ hW0) hG0, fun q ↦ ?_,
        fun a b hv hne ↦ ?_, ?_⟩
      · rw [S.ordAt_mul (hpt _ _ (hβf q)) (zpow_ne_zero _ hW0) hG0,
          S.ordAt_zpow (hpt _ _ (hβf q)), hWq, hGq]
        simp
      · rw [S.ordAt_mul hv (zpow_ne_zero _ hW0) hG0, S.ordAt_zpow hv, hWz a b hv hne,
          hGz a b hv hne]
        simp
      · rw [order_hom_mul φ (zpow_ne_zero _ hW0) hG0, order_hom_zpow, ← hφ, hWinf, hGinf]
        simp
  obtain ⟨G, hG0, hGq', hGz, hGinf'⟩ := key L hL
  have hGq : ∀ q, S.ordAt Kb G (ι (α q)) (ι (β q)) = N * m q := fun q ↦ by rw [hGq', hsum]
  have hGint : S.IsIntegralS Kb G := by
    intro a' b' hv
    by_cases hA : ∃ q, (a', b') = (ι (α q), ι (β q))
    · obtain ⟨q, hq⟩ := hA
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hq
      rw [hGq]; positivity
    · push_neg at hA
      rw [hGz _ _ hv hA]
  have hGinf : -((N * ∑ q, m q : ℕ) : ℤ) ≤ S.ordInf Kb G := by
    rw [hφ, hGinf', zsum_swap]
    refine le_of_eq ?_
    simp only [hsum]
    push_cast
    rw [Finset.mul_sum]
  obtain ⟨W, hWG, hW0, hWs⟩ := S.elem_repr (K := Kb) hcopS G hG0 hGint _ hGinf
  have hWW : ∀ i, S.n ≤ i → W.coeff i = 0 := by
    intro i hi
    by_contra h0
    obtain ⟨a', ha'⟩ : ∃ a', (W.coeff i).coeff a' ≠ 0 := by
      by_contra h1; push_neg at h1; exact h0 (Polynomial.ext h1)
    have := (hWs i a' ha').1
    omega
  refine ⟨W, hW0, hWs, fun q ↦ ?_⟩
  have hβK : ι (β q) ≠ 0 := (map_ne_zero_iff _ hιi).mpr (hβ q)
  have h1 := (S.le_ordAt_iff_vanish W hWW (by rw [hWG]; exact hG0) _ _ hβK (hpt _ _ (hβf q))
    (N * m q)).mp (by rw [hWG, hGq]; push_cast; rfl)
  obtain ⟨V, hV⟩ := exists_branchN f hn (IsUnit.mk0 _ (mul_ne_zero hnF (pow_ne_zero _ (hβ q))))
    (hβf q) (N * m q)
  exact vanishAtN_of_map ι hιi hn (hV.mono (Nat.le_succ _)) (S.unit_branch _ hβK) h1

end ZComb

/-! ### The check of a chain -/

section Check

variable {F : Type*} [Field F] [DecidableEq F]

/-- The divisor on the labelled points `V` with the multiplicities read in `g` at the labels. -/
def chDiv (V : List (F × F × ℕ)) (g : List ℕ) : List (F × F × ℕ) :=
  V.map fun v ↦ (v.1, v.2.1, g.getD v.2.2 0)

/-- The points of non-zero multiplicity. -/
def chNZ (Γ : List (F × F × ℕ)) : List (F × F × ℕ) := Γ.filter fun q ↦ decide (q.2.2 ≠ 0)

/-- The divisor of `R` on `V` is principal, by the checked relation `cs`. -/
def chRel (f : CPoly F) (n : ℕ) (V : List (F × F × ℕ)) (R : List ℕ) (cs : List F) : Bool :=
  relOK (colsNH f n (f.length - 1) (chNZ (chDiv V R))
    ((chNZ (chDiv V R)).map fun q ↦ q.2.2).sum) cs

/-- **The check of a chain**: `V` distinct points of the curve with labels, `m` the given
divisor `l`, every `R_k` principal by its relation, and `∑ z_k R_k = N m` at every point. -/
def chainOK (f : CPoly F) (n : ℕ) (l V : List (F × F × ℕ)) (m : List ℕ)
    (rels : List (List ℕ × ℤ × List F)) (N : ℕ) : Bool :=
  decide (f.getD (f.length - 1) 0 ≠ 0) && decide (0 < f.length - 1) &&
  decide ((V.map fun v ↦ (v.1, v.2.1)).Nodup) &&
  V.all (fun v ↦ decide (v.2.1 ≠ 0 ∧ v.2.1 ^ n = evalC f v.1)) &&
  decide (chNZ (chDiv V m) = chNZ l) &&
  rels.all (fun e ↦ chRel f n V e.1 e.2.2) &&
  V.all (fun v ↦ decide ((rels.map fun e ↦ e.2.1 * (e.1.getD v.2.2 0 : ℤ)).sum =
    (N : ℤ) * (m.getD v.2.2 0 : ℤ)))

/-- **An accepted chain proves `N Γ` principal.** -/
theorem chainOK_sound [PerfectField F] (f : CPoly F) {n : ℕ} (hn : 0 < n) (hnF : (n : F) ≠ 0)
    (hsq : Squarefree (toPoly f)) (hcop : Nat.Coprime n (f.length - 1))
    {l V : List (F × F × ℕ)} {m : List ℕ} {rels : List (List ℕ × ℤ × List F)} {N : ℕ}
    (hok : chainOK f n l V m rels N = true) {r : ℕ} (α β : Fin r → F) (mq : Fin r → ℕ)
    (hl : gammaL α β mq 1 = l) : PrincipalMulN (toPoly f) n (f.length - 1) α β mq N := by
  simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hlc, hpd⟩, hnd⟩, hval⟩, hfil⟩, hrel⟩, hz⟩ := hok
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
  have hmain := PrincipalMulN.zcomb (toPoly f) hn hsq hpd' (by rw [hdeg]; exact hcop) hnF
    (fun i : Fin V.length ↦ (V.get i).1) (fun i ↦ (V.get i).2.1) hinjV
    (fun i ↦ (hvalV _ (List.get_mem V i)).1) (fun i ↦ (hvalV _ (List.get_mem V i)).2)
    (rels.map fun e ↦ (fun i : Fin V.length ↦ e.1.getD (V.get i).2.2 0, e.2.1))
    (by
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact hR e' he')
    (fun i ↦ m.getD (V.get i).2.2 0) N
    (by
      intro q
      have := hz _ (List.get_mem V q)
      rw [List.map_map]
      exact this)
  rw [hdeg] at hmain
  rw [principalMulN_iff_gammaL, hl, ← prinL_filter]
  have hfil' : (l.filter fun q ↦ decide (q.2.2 ≠ 0)) = chNZ (chDiv V m) := hfil.symm
  rw [hfil']
  exact (prinL_filter _ _ _ _ _).mpr
    ((prinL_map_iff (toPoly f) n (f.length - 1) V (fun k ↦ m.getD k 0) N).mpr hmain)

end Check

/-! ### The check modulo `p` and the decision at two primes -/

/-- **A chain certificate** (entries reduced modulo the prime as natural numbers): the labelled
points, the multiplicities of the given divisor, the relations `(R_k, z_k, cs_k)`, and `N`. -/
structure ChainCert where
  V : List (ℕ × ℕ × ℕ)
  m : List ℕ
  rels : List (List ℕ × ℤ × List ℕ)
  N : ℕ

section Decide

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [DecidableEq K]

/-- **The check "`N Γ̄` is principal modulo `p`" by a chain.** -/
def chainTestR (R : RedFns p K) (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K)
    (mu : Fin r → ℕ) (c : ChainCert) : Bool :=
  chainOK (fK.map R.red) n (gammaL (fun q ↦ R.red (α q)) (fun q ↦ R.red (β q)) mu 1)
    (c.V.map fun v ↦ ((v.1 : ZMod p), (v.2.1 : ZMod p), v.2.2)) c.m
    (c.rels.map fun e ↦ (e.1, e.2.1, e.2.2.map fun a ↦ (a : ZMod p))) c.N

/-- **An accepted chain implies the exact test of `prinTestR`.** -/
lemma prinTestR_of_chain (R : RedFns p K) (φ : K →+* ℚ_[p]) (hR : RedValid p R φ) {fK : CPoly K}
    {n g r : ℕ} {α β : Fin r → K} (mu : Fin r → ℕ) {xs ys : List (ZMod p)} {ζ0 : ZMod p}
    {lam : List (List (ZMod p))} (hg : supCheckR p R fK n g α β xs ys ζ0 lam)
    (hcop : Nat.Coprime n (fK.length - 1)) {c : ChainCert}
    (h : chainTestR R fK n α β mu c = true) : prinTestR R fK n α β mu c.N = true := by
  obtain ⟨hdeg, hsq, hnk, hαk, hβk, hβf⟩ := zmod_factsR R φ hR hg
  have hn2 : 2 ≤ n := hg.1
  have hn : 0 < n := by omega
  have hlen : (fK.map R.red).length - 1 = fK.length - 1 := by rw [List.length_map]
  have hP := chainOK_sound (fK.map R.red) hn hnk hsq (by rw [hlen]; exact hcop) h
    (fun q ↦ R.red (α q)) (fun q ↦ R.red (β q)) mu rfl
  rw [hlen] at hP
  exact (principalMulN_iff_test (fK.map R.red) hn _ _ _ mu
    (fun q ↦ ⟨mul_ne_zero hnk (pow_ne_zero _ (hβk q)), hβf q⟩) c.N).mp hP

/-- **The torsion decision at two primes with chain certificates.** -/
def torsDecideCh (ker : List (CPoly K) → Option (List K)) {q : ℕ} [Fact q.Prime]
    (Rp : RedFns p K) (Rq : RedFns q K) (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K)
    (mu : Fin r → ℕ) (cp cq : ChainCert) : Option (Option ℕ) :=
  if 1 ≤ cp.N ∧ 1 ≤ cq.N ∧ chainTestR Rp fK n α β mu cp = true ∧
      chainTestR Rq fK n α β mu cq = true then
    let t := Nat.gcd (cp.N * p ^ (cp.N + cq.N)) (cq.N * q ^ (cp.N + cq.N))
    if prinTestKK ker Rp Rq fK n (fK.length - 1) (gammaL α β mu t) (t * ∑ i, mu i) then
      some (some t) else some none
  else none

/-- **Correctness of the decision with chain certificates** (the statement of
`torsDecideH_spec`). -/
theorem torsDecideCh_spec [CharZero K] (ker : List (CPoly K) → Option (List K)) {q : ℕ}
    [hq : Fact q.Prime] (hpq : p ≠ q)
    (Rp : RedFns p K) (φp : K →+* ℚ_[p]) (hRp : RedValid p Rp φp)
    (Rq : RedFns q K) (φq : K →+* ℚ_[q]) (hRq : RedValid q Rq φq)
    {fK : CPoly K} {n : ℕ} (hsqK : Squarefree (CPoly.toPoly fK))
    (hcop : Nat.Coprime n (fK.length - 1)) {r : ℕ} {α β : Fin r → K} (mu : Fin r → ℕ)
    (hP : Function.Injective fun i ↦ (α i, β i))
    (hv : ∀ i, β i ≠ 0 ∧ β i ^ n = (CPoly.toPoly fK).eval (α i)) (cp cq : ChainCert)
    {gp : ℕ} {xsp ysp : List (ZMod p)} {ζp : ZMod p} {lamp : List (List (ZMod p))}
    (hgp : supCheckR p Rp fK n gp α β xsp ysp ζp lamp)
    {gq : ℕ} {xsq ysq : List (ZMod q)} {ζq : ZMod q} {lamq : List (List (ZMod q))}
    (hgq : supCheckR q Rq fK n gq α β xsq ysq ζq lamq) :
    (∀ N, torsDecideCh ker Rp Rq fK n α β mu cp cq = some (some N) →
      1 ≤ N ∧ PrincipalMulN (CPoly.toPoly fK) n (fK.length - 1) α β mu N) ∧
    (torsDecideCh ker Rp Rq fK n α β mu cp cq = some none →
      ∀ N, 1 ≤ N → ¬ PrincipalMulN (CPoly.toPoly fK) n (fK.length - 1) α β mu N) := by
  have hspec := torsDecideH_spec hpq Rp φp hRp Rq φq hRq hsqK hcop mu hP hv cp.N cq.N hgp hgq
  by_cases hh : 1 ≤ cp.N ∧ 1 ≤ cq.N ∧ chainTestR Rp fK n α β mu cp = true ∧
      chainTestR Rq fK n α β mu cq = true
  · have e : torsDecideCh ker Rp Rq fK n α β mu cp cq =
        torsDecideH Rp Rq fK n α β mu cp.N cq.N := by
      have h2 : 1 ≤ cp.N ∧ 1 ≤ cq.N ∧ prinTestRH Rp fK n α β mu cp.N = true ∧
          prinTestRH Rq fK n α β mu cq.N = true :=
        ⟨hh.1, hh.2.1,
          by rw [prinTestRH_eq]; exact prinTestR_of_chain Rp φp hRp mu hgp hcop hh.2.2.1,
          by rw [prinTestRH_eq]; exact prinTestR_of_chain Rq φq hRq mu hgq hcop hh.2.2.2⟩
      rw [← torsDecideHK_eq ker]
      unfold torsDecideCh torsDecideHK
      rw [if_pos hh, if_pos h2]
    rw [e]
    exact hspec
  · unfold torsDecideCh
    rw [if_neg hh]
    exact ⟨fun N hN ↦ (by cases hN), fun h ↦ (by cases h)⟩

end Decide

/-! ### The oracle -/

section Oracle

variable {K : Type*} [Field K] [DecidableEq K] (redAt : (p : ℕ) → Option (RedFns p K))
variable (cp : CertProv K)

/-- The decision at two given primes with chain certificates. -/
def torsWithCh (ker : List (CPoly K) → Option (List K)) (fK : CPoly K) (n : ℕ) {r : ℕ}
    (α β : Fin r → K) (mu : Fin r → ℕ) (p q : ℕ) (c₁ c₂ : ChainCert) : Option (Option ℕ) :=
  if hp : p.Prime then
    if hq : q.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      haveI : Fact q.Prime := ⟨hq⟩
      match redAt p, redAt q with
      | some Rp, some Rq => torsDecideCh ker Rp Rq fK n α β mu c₁ c₂
      | _, _ => none
    else none
  else none

/-- **The torsion oracle with chain certificates**: `hint l = (p, q, c_p, c_q)`, the primes
checked of good reduction (`goodPrime`), the chains checked by `torsDecideCh`. -/
def torsOracleCh (ker : List (CPoly K) → Option (List K))
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ChainCert × ChainCert)) (fK : CPoly K) (n : ℕ)
    (l : List (K × K × ℕ)) : Option (Option ℕ) :=
  let α : Fin l.length → K := fun q ↦ (l.get q).1
  let β : Fin l.length → K := fun q ↦ (l.get q).2.1
  let mu : Fin l.length → ℕ := fun q ↦ (l.get q).2.2
  match hint l with
  | none => none
  | some (p, q, c₁, c₂) =>
    if q ≠ p ∧ goodPrime redAt cp fK n α β p = true ∧ goodPrime redAt cp fK n α β q = true then
      torsWithCh redAt ker fK n α β mu p q c₁ c₂
    else none

set_option maxHeartbeats 1600000 in
-- as `torsOracleH_spec`
/-- **The torsion oracle with chain certificates is correct**, whatever the proposal. -/
theorem torsOracleCh_spec [CharZero K]
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (ker : List (CPoly K) → Option (List K))
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ChainCert × ChainCert)) {fK : CPoly K} {n : ℕ}
    (hsq : Squarefree (CPoly.toPoly fK)) (hcop : Nat.Coprime n (fK.length - 1)) :
    TorsSpecN fK n (torsOracleCh redAt cp ker hint fK n) := by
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
  show (∀ N, torsOracleCh redAt cp ker hint fK n l = some (some N) → _) ∧
    (torsOracleCh redAt cp ker hint fK n l = some none → _)
  unfold torsOracleCh
  simp only []
  rcases hint l with _ | ⟨p, q, c₁, c₂⟩
  · exact ⟨fun N hN ↦ (by cases hN), fun h ↦ (by cases h)⟩
  simp only []
  split_ifs with hc
  · obtain ⟨hqp, hgp, hgq⟩ := hc
    obtain ⟨hpr, Rp, hRp, gp, xsp, ysp, ζp, lamp, hcp⟩ := goodPrime_spec redAt cp hgp
    obtain ⟨hqr, Rq, hRq, gq, xsq, ysq, ζq, lamq, hcq⟩ := goodPrime_spec redAt cp hgq
    haveI : Fact p.Prime := ⟨hpr⟩
    haveI : Fact q.Prime := ⟨hqr⟩
    obtain ⟨φp, hφp⟩ := hred p Rp hRp
    obtain ⟨φq, hφq⟩ := hred q Rq hRq
    have hspec := torsDecideCh_spec ker (Ne.symm hqp) Rp φp hφp Rq φq hφq hsq hcop mu' hinj' hv'
      c₁ c₂ hcp hcq
    unfold torsWithCh
    rw [dif_pos hpr, dif_pos hqr]
    simp only [hRp, hRq]
    refine ⟨fun N hN ↦ ?_, fun h N hN hP ↦ hspec.2 h N hN ((hiff N).mpr hP)⟩
    obtain ⟨h1, h2⟩ := hspec.1 N hN
    exact ⟨h1, (hiff N).mp h2⟩
  · exact ⟨fun N hN ↦ (by cases hN), fun h ↦ (by cases h)⟩

end Oracle

/-! ### The oracle of the front ends: the chain proposal first -/

section Front

variable {K : Type*} [Field K] [DecidableEq K] (redAt : (p : ℕ) → Option (RedFns p K))
  (ker : List (CPoly K) → Option (List K))

/-- **The torsion oracle of the front ends with a chain proposal**: `torsOracleCh` on the proposal
`hint`, then `torsOracleKH` (the orders from the point count in genus 1, the order search). -/
def torsOracleKC (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ChainCert × ChainCert))
    (ps : List ℕ) (bound : ℕ) (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) :
    Option (Option ℕ) :=
  match torsOracleCh redAt (searchCert fK n) ker hint fK n l with
  | some r => some r
  | none => torsOracleKH redAt ker ps bound fK n l

/-- **`torsOracleKC` is correct, whatever the proposal** (the statement of
`torsOracleKH_spec`). -/
theorem torsOracleKC_spec [CharZero K]
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ChainCert × ChainCert))
    (ps : List ℕ) (bound : ℕ) {fK : CPoly K} {n : ℕ} (hsq : Squarefree (CPoly.toPoly fK))
    (hcop : Nat.Coprime n (fK.length - 1)) :
    TorsSpecN fK n (torsOracleKC redAt ker hint ps bound fK n) := by
  intro r α β mq hv hinj
  obtain ⟨a₁, b₁⟩ := torsOracleCh_spec redAt (searchCert fK n) hred ker hint hsq hcop r α β mq
    hv hinj
  obtain ⟨a₂, b₂⟩ := torsOracleKH_spec redAt ker hred ps bound hsq hcop r α β mq hv hinj
  unfold torsOracleKC
  rcases h : torsOracleCh redAt (searchCert fK n) ker hint fK n (gammaL α β mq 1) with _ | o
  · exact ⟨a₂, b₂⟩
  · rw [h] at a₁ b₁
    exact ⟨a₁, b₁⟩

end Front

end Sup
