import RischTragerBronstein.Mixed.ConstMumRoute
import RischTragerBronstein.Mixed.KumTwist191
import RischTragerBronstein.Mixed.TorsNeg
import RischTragerBronstein.Mixed.TorsChainFast
import RischTragerBronstein.Mixed.KumPolesO

/-!
# Non-torsion in genus `≥ 2` by Cantor chains modulo three primes, over a number field (a200)

a192's `torsDecideNT` (`Mixed/TorsNeg.lean`) proves that a residue divisor `Γ` over a field `K`
is not torsion from three reductions: multiples `N_p`, `N_q` of the orders of `Γ̄` modulo two
primes `p ≠ q` bound the order of a torsion class by `t = gcd(N_p p^e, N_q q^e)`, and `t Γ̄ ≠ 0`
modulo a third prime `ℓ` excludes it. Its certificates are chains of relations among rational
points of the reduced curve, found by the group law in genus `1` only. Here, on `y² = f`
(`deg f` odd), the three facts modulo the primes are **Cantor chains** (a111's checker,
`Mixed/MumChainCheck.lean`): `O(log N)` checked steps, each a function `A + B y` of degree about
`deg Γ + 2g`, whatever the order. So the cost of the oracle does not grow with the order bound.

* `chainAt`: the reduced points of the family, the base pair `U₀ = ∏ (x − ᾱ)^{μ}`, `V₀` (checked:
  `U₀ ∣ V₀² − f̄`, `V₀(ᾱ) = β̄`, the `ᾱ` distinct), the end of the chain;
* **`prinTestR_of_cantor`**: a chain ending in a constant: `N Γ̄` principal modulo `p` (the exact
  test `prinTestR` of `torsDecideH`, never run);
* **`not_principal_of_cantor`**: a chain ending in a pair of degree in `[1, deg f)` for `t`:
  `t Γ` is not principal over `K` (a principal divisor reduces to a principal divisor,
  `NegRed.principal_reduce`);
* `decideMC`, **`decideMC_spec`**: two positive chains at `p ≠ q`, a negative one at `ℓ` for
  `t = tFast p q N_p N_q`: no multiple of `Γ` is principal (`torsDecideH_spec`, `tFast_eq`);
* `torsOracleMC`, **`torsOracleMC_spec`**: `TorsSpecN`, whatever the proposal (the points of
  multiplicity `0` dropped, `prinL_filter`);
* `hintMC` (untrusted): baby-step giant-step orders in `Jac(𝔽_p)` and a111's `chainFor`;
* `supPtsFrontMC` (the cyclotomic front end over `ℚ[θ]/(M)` with this oracle only),
  **`supPtsFrontMC_specI`**, `kumSupPtsCC`, **`kumSupPtsCC_spec`**, `certRNMC` (the field of the
  poles and ordinates by `KS.cycField`, untrusted), **`rawSoundN_certMC`**, `Uni.uDecideMC`,
  **`Uni.uDecideMC_spec`**, `Uni.uDecideMC_ok`.
-/

open Polynomial CPoly CPoly.Kron

namespace Sup

namespace TC

/-! ### The base pair -/

section U0

variable {k : Type*} [Field k] [DecidableEq k]

/-- `∏ (x − a)^e` over a list. -/
def u0Of (l : List (k × ℕ)) : CPoly k := l.foldr (fun x acc ↦ mul (MO.linPow x.1 x.2) acc) [1]

lemma toPoly_u0Of (l : List (k × ℕ)) :
    toPoly (u0Of l) = (l.map fun x ↦ (X - Polynomial.C x.1) ^ x.2).prod := by
  induction l with
  | nil => simp [u0Of, toPoly_cons, toPoly_nil]
  | cons x l ih =>
    simp only [u0Of, List.foldr_cons, toPoly_mul, MO.toPoly_linPow, List.map_cons,
      List.prod_cons]
    rw [← ih]
    rfl

end U0

/-- **A certificate at one prime**: the prime, the branch `V₀` and the steps of the chain
(polynomials modulo `p` as lists of naturals). -/
structure CCert where
  p : ℕ
  V0 : List ℕ
  steps : List MO.CStepN
  deriving Inhabited

section Check

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [DecidableEq K]

/-- **The end of a chain modulo `p`** for the family `(α, β, μ)`: the reduced abscissae distinct,
`(U₀, V₀)` a valid pair with `V₀(ᾱ) = β̄`, then a111's chain from the base `(1, U₀, V₀)`. -/
def chainAt (R : RedFns p K) (fK : CPoly K) {r : ℕ} (α β : Fin r → K) (mu : Fin r → ℕ)
    (V0 : List ℕ) (steps : List MO.CStepN) : Option (MC.Ent (ZMod p)) :=
  let fr := fK.map R.red
  let U0 := u0Of (List.ofFn fun q ↦ (R.red (α q), mu q))
  let V0' := MO.castN p V0
  if MC.validC fr U0 V0' && decide (List.ofFn fun q ↦ R.red (α q)).Nodup &&
      decide (∀ q, evalC V0' (R.red (α q)) = R.red (β q)) then
    MC.chainEnd fr U0 V0' (steps.map (MO.CStepN.cast p))
  else none

/-- The data of a checked chain. -/
lemma chainAt_data (R : RedFns p K) {fK : CPoly K} {r : ℕ} {α β : Fin r → K} {mu : Fin r → ℕ}
    {V0 : List ℕ} {steps : List MO.CStepN} {e : MC.Ent (ZMod p)}
    (he : chainAt R fK α β mu V0 steps = some e) :
    MC.validC (fK.map R.red) (u0Of (List.ofFn fun q ↦ (R.red (α q), mu q))) (MO.castN p V0) =
      true ∧
    Function.Injective (fun q ↦ R.red (α q)) ∧
    (∀ q, (toPoly (MO.castN p V0)).eval (R.red (α q)) = R.red (β q)) ∧
    toPoly (u0Of (List.ofFn fun q ↦ (R.red (α q), mu q))) =
      ∏ q, (X - Polynomial.C (R.red (α q))) ^ (mu q) ∧
    MC.chainEnd (fK.map R.red) (u0Of (List.ofFn fun q ↦ (R.red (α q), mu q))) (MO.castN p V0)
      (steps.map (MO.CStepN.cast p)) = some e := by
  unfold chainAt at he
  simp only at he
  split_ifs at he with hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hval, hnd⟩, hV0⟩ := hc
  refine ⟨hval, List.nodup_ofFn.mp hnd, fun q ↦ by rw [← evalC_eq]; exact hV0 q, ?_, he⟩
  rw [toPoly_u0Of, List.map_ofFn, List.prod_ofFn]
  rfl

/-- The curve modulo `p`, from the facts of `supCheckR`. -/
noncomputable def curveR (R : RedFns p K) (fK : CPoly K)
    (hsq : Squarefree (toPoly (fK.map R.red))) (hd : 0 < (toPoly (fK.map R.red)).natDegree)
    (hnk : ((2 : ℕ) : ZMod p) ≠ 0) :
    Differential.SuperData (ZMod p) (AlgebraicClosure (RatFunc (ZMod p))) :=
  Differential.SuperData.stdSuper (ZMod p) (toPoly (fK.map R.red)) 2 two_pos hsq hd hnk

lemma deg_pos_of_cop {d : ℕ} (hcop : Nat.Coprime 2 d) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · rw [h] at hcop; norm_num at hcop
  · exact h

/-- **A chain ending in a constant: `N Γ̄` principal modulo `p`**, in the form of the exact test
`prinTestR`. -/
lemma prinTestR_of_cantor (R : RedFns p K) (φ : K →+* ℚ_[p]) (hR : RedValid p R φ)
    {fK : CPoly K} {g r : ℕ} {α β : Fin r → K} (mu : Fin r → ℕ) {xs ys : List (ZMod p)}
    {ζ0 : ZMod p} {lam : List (List (ZMod p))} (hg : supCheckR p R fK 2 g α β xs ys ζ0 lam)
    (hcop : Nat.Coprime 2 (fK.length - 1)) {V0 : List ℕ} {steps : List MO.CStepN}
    {e : MC.Ent (ZMod p)} (he : chainAt R fK α β mu V0 steps = some e)
    (hpos : MC.endPos e = true) : prinTestR R fK 2 α β mu e.1 = true := by
  obtain ⟨hdeg, hsq, hnk, -, hβk, hβf⟩ := zmod_factsR R φ hR hg
  obtain ⟨hval, hinj, hV0, hU0, hend⟩ := chainAt_data R he
  have hd0 : 0 < (toPoly (fK.map R.red)).natDegree := by rw [hdeg]; exact deg_pos_of_cop hcop
  set S := curveR R fK hsq hd0 hnk with hS
  have hcopS : Nat.Coprime S.n S.p.natDegree := by
    show Nat.Coprime 2 (toPoly (fK.map R.red)).natDegree
    rw [hdeg]; exact hcop
  have hP := MC.chain_pos (S := S) rfl hcopS rfl hval hend hpos (fun q ↦ R.red (α q))
    (fun q ↦ R.red (β q)) mu hinj hβk hβf hU0 hV0
  have hP' : PrincipalMulN (toPoly (fK.map R.red)) 2 (fK.length - 1) (fun q ↦ R.red (α q))
      (fun q ↦ R.red (β q)) mu e.1 := by
    rw [← hdeg]; exact hP
  exact (principalMulN_iff_test (fK.map R.red) two_pos _ _ _ mu
    (fun q ↦ ⟨mul_ne_zero hnk (pow_ne_zero _ (hβk q)), hβf q⟩) e.1).mp hP'

/-- **A chain ending in a pair of degree in `[1, deg f)` for `t`: `t Γ` is not principal over
`K`.** -/
lemma not_principal_of_cantor (R : RedFns p K) (φ : K →+* ℚ_[p]) (hR : RedValid p R φ)
    {fK : CPoly K} {g r : ℕ} {α β : Fin r → K} (mu : Fin r → ℕ) {xs ys : List (ZMod p)}
    {ζ0 : ZMod p} {lam : List (List (ZMod p))} (hg : supCheckR p R fK 2 g α β xs ys ζ0 lam)
    (hcop : Nat.Coprime 2 (fK.length - 1)) {V0 : List ℕ} {steps : List MO.CStepN}
    {e : MC.Ent (ZMod p)} (he : chainAt R fK α β mu V0 steps = some e) {t : ℕ}
    (hneg : MC.endNeg (fK.map R.red) t e = true) :
    ¬ PrincipalMulN (CPoly.toPoly fK) 2 (fK.length - 1) α β mu t := by
  intro hPK
  obtain ⟨hdeg, hsq, hnk, -, hβk, hβf⟩ := zmod_factsR R φ hR hg
  obtain ⟨hval, hinj, hV0, hU0, hend⟩ := chainAt_data R he
  obtain ⟨Dg, hDf, hDα, hDβ⟩ := supCheckR_spec R φ hR hg
  -- the reduction of the principal divisor
  have hred := hPK.map φ
  have e1 : (fun q ↦ φ (α q)) = fun q ↦ algebraMap ℤ_[p] ℚ_[p] (Dg.α q) := funext Dg.hαmap
  have e2 : (fun q ↦ φ (β q)) = fun q ↦ algebraMap ℤ_[p] ℚ_[p] (Dg.β q) := funext Dg.hβmap
  rw [Dg.hfmap, e1, e2] at hred
  have hres := NegRed.principal_reduce Dg.f two_pos Dg.hnu Dg.α Dg.β mu Dg.hβu Dg.hβf hred
  have hz := principal_zmod_of_res R φ Dg hDf hDα hDβ mu hres
  -- the chain forbids it
  have hd0 : 0 < (toPoly (fK.map R.red)).natDegree := by rw [hdeg]; exact deg_pos_of_cop hcop
  set S := curveR R fK hsq hd0 hnk with hS
  have hcopS : Nat.Coprime S.n S.p.natDegree := by
    show Nat.Coprime 2 (toPoly (fK.map R.red)).natDegree
    rw [hdeg]; exact hcop
  have hN := MC.chain_neg (S := S) rfl hcopS rfl hval hend hneg (fun q ↦ R.red (α q))
    (fun q ↦ R.red (β q)) mu hinj hβk hβf hU0 hV0
  have hN' : ¬ PrincipalMulN (toPoly (fK.map R.red)) 2 (fK.length - 1) (fun q ↦ R.red (α q))
      (fun q ↦ R.red (β q)) mu t := by
    rw [← hdeg]; exact hN
  exact hN' hz

/-- **The non-torsion decision at three reductions by Cantor chains**: positive chains at `p`
and `q`, a negative chain at `ℓ` for `t = tFast p q N_p N_q`. -/
def decideMC {q ℓ : ℕ} [Fact q.Prime] [Fact ℓ.Prime] (Rp : RedFns p K) (Rq : RedFns q K)
    (Rl : RedFns ℓ K) (fK : CPoly K) {r : ℕ} (α β : Fin r → K) (mu : Fin r → ℕ)
    (cp cq cl : CCert) : Bool :=
  match chainAt Rp fK α β mu cp.V0 cp.steps, chainAt Rq fK α β mu cq.V0 cq.steps,
      chainAt Rl fK α β mu cl.V0 cl.steps with
  | some ep, some eq, some el =>
    MC.endPos ep && MC.endPos eq && MC.endNeg (fK.map Rl.red) (tFast p q ep.1 eq.1) el
  | _, _, _ => false

set_option maxHeartbeats 1600000 in
/-- **Correctness of the decision**: no multiple of `Γ` is principal. -/
theorem decideMC_spec [CharZero K] {q ℓ : ℕ} [hq : Fact q.Prime] [hl : Fact ℓ.Prime]
    (hpq : p ≠ q)
    (Rp : RedFns p K) (φp : K →+* ℚ_[p]) (hRp : RedValid p Rp φp)
    (Rq : RedFns q K) (φq : K →+* ℚ_[q]) (hRq : RedValid q Rq φq)
    (Rl : RedFns ℓ K) (φl : K →+* ℚ_[ℓ]) (hRl : RedValid ℓ Rl φl)
    {fK : CPoly K} (hsqK : Squarefree (CPoly.toPoly fK))
    (hcop : Nat.Coprime 2 (fK.length - 1)) {r : ℕ} {α β : Fin r → K} (mu : Fin r → ℕ)
    (hP : Function.Injective fun i ↦ (α i, β i))
    (hv : ∀ i, β i ≠ 0 ∧ β i ^ 2 = (CPoly.toPoly fK).eval (α i)) (cp cq cl : CCert)
    {gp : ℕ} {xsp ysp : List (ZMod p)} {ζp : ZMod p} {lamp : List (List (ZMod p))}
    (hgp : supCheckR p Rp fK 2 gp α β xsp ysp ζp lamp)
    {gq : ℕ} {xsq ysq : List (ZMod q)} {ζq : ZMod q} {lamq : List (List (ZMod q))}
    (hgq : supCheckR q Rq fK 2 gq α β xsq ysq ζq lamq)
    {gl : ℕ} {xsl ysl : List (ZMod ℓ)} {ζl : ZMod ℓ} {laml : List (List (ZMod ℓ))}
    (hgl : supCheckR ℓ Rl fK 2 gl α β xsl ysl ζl laml)
    (h : decideMC Rp Rq Rl fK α β mu cp cq cl = true) :
    ∀ N, 1 ≤ N → ¬ PrincipalMulN (CPoly.toPoly fK) 2 (fK.length - 1) α β mu N := by
  intro N hN hPN
  unfold decideMC at h
  split at h
  · rename_i ep eq el hep heq hel
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hpp, hqq⟩, hneg⟩ := h
    have htp := prinTestR_of_cantor Rp φp hRp mu hgp hcop hep hpp
    have htq := prinTestR_of_cantor Rq φq hRq mu hgq hcop heq hqq
    have hp1 : 1 ≤ ep.1 := by
      simp only [MC.endPos, Bool.and_eq_true, decide_eq_true_eq] at hpp; exact hpp.1
    have hq1 : 1 ≤ eq.1 := by
      simp only [MC.endPos, Bool.and_eq_true, decide_eq_true_eq] at hqq; exact hqq.1
    have hnot := not_principal_of_cantor Rl φl hRl mu hgl hcop hel hneg
    rw [tFast_eq hp.out hq.out hpq hp1 hq1] at hnot
    have hspec := torsDecideH_spec hpq Rp φp hRp Rq φq hRq hsqK hcop mu hP hv ep.1 eq.1 hgp hgq
    unfold torsDecideH at hspec
    rw [if_pos ⟨hp1, hq1, htp, htq⟩] at hspec
    dsimp only at hspec
    split_ifs at hspec with htest
    · exact hnot (hspec.1 _ rfl).2
    · exact hspec.2 rfl N hN hPN
  · cases h

end Check

/-! ### The oracle -/

section Oracle

variable {K : Type*} [Field K] [DecidableEq K] (redAt : (p : ℕ) → Option (RedFns p K))
variable (cpv : CertProv K)

/-- The decision at the three primes of the certificates. -/
def withMC (fK : CPoly K) {r : ℕ} (α β : Fin r → K) (mu : Fin r → ℕ) (cp cq cl : CCert) :
    Bool :=
  if hp : cp.p.Prime then
    if hq : cq.p.Prime then
      if hl : cl.p.Prime then
        haveI : Fact cp.p.Prime := ⟨hp⟩
        haveI : Fact cq.p.Prime := ⟨hq⟩
        haveI : Fact cl.p.Prime := ⟨hl⟩
        match redAt cp.p, redAt cq.p, redAt cl.p with
        | some Rp, some Rq, some Rl => decideMC Rp Rq Rl fK α β mu cp cq cl
        | _, _, _ => false
      else false
    else false
  else false

/-- The points of non-zero multiplicity. -/
def nzPts (l : List (K × K × ℕ)) : List (K × K × ℕ) := l.filter fun v ↦ decide (v.2.2 ≠ 0)

/-- **The non-torsion oracle by Cantor chains** on `y² = f`: the points of multiplicity `0`
dropped, the curve and the points checked, the proposal `hint` checked at three primes of
checked good reduction (`goodPrime`). The answer is `some none` or `none`. -/
def torsOracleMC (hint : List (K × K × ℕ) → Option (CCert × CCert × CCert)) (fK : CPoly K)
    (n : ℕ) (l : List (K × K × ℕ)) : Option (Option ℕ) :=
  let V := nzPts l
  let α : Fin V.length → K := fun i ↦ (V.get i).1
  let β : Fin V.length → K := fun i ↦ (V.get i).2.1
  let mu : Fin V.length → ℕ := fun i ↦ (V.get i).2.2
  if n = 2 ∧ (V.map fun v ↦ (v.1, v.2.1)).Nodup ∧
      (∀ i, β i ≠ 0 ∧ β i ^ 2 = evalC fK (α i)) then
    match hint V with
    | none => none
    | some (cp, cq, cl) =>
      if cp.p ≠ cq.p ∧ goodPrime redAt cpv fK 2 α β cp.p = true ∧
          goodPrime redAt cpv fK 2 α β cq.p = true ∧ goodPrime redAt cpv fK 2 α β cl.p = true ∧
          withMC redAt fK α β mu cp cq cl = true then
        some none
      else none
  else none

/-- The oracle never gives an order. -/
lemma torsOracleMC_ne (hint : List (K × K × ℕ) → Option (CCert × CCert × CCert))
    (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) (N : ℕ) :
    torsOracleMC redAt cpv hint fK n l ≠ some (some N) := by
  unfold torsOracleMC
  simp only
  split_ifs
  · split
    · simp
    · split_ifs <;> simp
  · simp

set_option maxHeartbeats 1600000 in
/-- **The oracle is correct**, whatever the proposal. -/
theorem torsOracleMC_spec [CharZero K]
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (hint : List (K × K × ℕ) → Option (CCert × CCert × CCert)) {fK : CPoly K} {n : ℕ}
    (hsq : Squarefree (CPoly.toPoly fK)) (hcop : Nat.Coprime n (fK.length - 1)) :
    TorsSpecN fK n (torsOracleMC redAt cpv hint fK n) := by
  intro r α₀ β₀ mq _ _
  set l := gammaL α₀ β₀ mq 1 with hl
  set V := nzPts l with hV
  refine ⟨fun N hN ↦ absurd hN (torsOracleMC_ne redAt cpv hint fK n l N), fun h N hN hPN ↦ ?_⟩
  unfold torsOracleMC at h
  simp only at h
  split_ifs at h with hc
  obtain ⟨rfl, hnd, hvV⟩ := hc
  split at h
  · cases h
  · rename_i cp cq cl _
    split_ifs at h with hc2
    obtain ⟨hpq, hgp, hgq, hgl, hw⟩ := hc2
    set α : Fin V.length → K := fun i ↦ (V.get i).1 with hα
    set β : Fin V.length → K := fun i ↦ (V.get i).2.1 with hβ
    set mu : Fin V.length → ℕ := fun i ↦ (V.get i).2.2 with hmu
    obtain ⟨hpr, Rp, hRp, gp, xsp, ysp, ζp, lamp, hcp⟩ := goodPrime_spec redAt cpv hgp
    obtain ⟨hqr, Rq, hRq, gq, xsq, ysq, ζq, lamq, hcq⟩ := goodPrime_spec redAt cpv hgq
    obtain ⟨hlr, Rl, hRl, gl, xsl, ysl, ζl, laml, hcl⟩ := goodPrime_spec redAt cpv hgl
    haveI : Fact cp.p.Prime := ⟨hpr⟩
    haveI : Fact cq.p.Prime := ⟨hqr⟩
    haveI : Fact cl.p.Prime := ⟨hlr⟩
    obtain ⟨φp, hφp⟩ := hred cp.p Rp hRp
    obtain ⟨φq, hφq⟩ := hred cq.p Rq hRq
    obtain ⟨φl, hφl⟩ := hred cl.p Rl hRl
    unfold withMC at hw
    rw [dif_pos hpr, dif_pos hqr, dif_pos hlr] at hw
    simp only [hRp, hRq, hRl] at hw
    have hVnd : V.Nodup := List.Nodup.of_map _ hnd
    have hinjV : Function.Injective fun i : Fin V.length ↦ (α i, β i) := by
      intro i j hij
      have := List.inj_on_of_nodup_map hnd (List.get_mem V i) (List.get_mem V j) hij
      exact (List.Nodup.get_inj_iff hVnd).mp this
    have hv : ∀ i, β i ≠ 0 ∧ β i ^ 2 = (CPoly.toPoly fK).eval (α i) := fun i ↦ by
      rw [← evalC_eq]; exact hvV i
    have hdec := decideMC_spec hpq Rp φp hφp Rq φq hφq Rl φl hφl hsq hcop mu hinjV hv
      cp cq cl hcp hcq hcl hw
    apply hdec N hN
    -- the divisor of the family is that of its points of non-zero multiplicity
    have h1 := (principalMulN_iff_gammaL _ _ _ α₀ β₀ mq N).mp hPN
    rw [← prinL_filter] at h1
    have e : (V.map fun v ↦ (v.1, v.2.1, id v.2.2)) = V := by simp
    have h2 : PrinL (CPoly.toPoly fK) 2 (fK.length - 1)
        (V.map fun v ↦ (v.1, v.2.1, id v.2.2)) N := by
      rw [e]; exact h1
    exact (prinL_map_iff (CPoly.toPoly fK) 2 (fK.length - 1) V id N).mp h2

end Oracle

/-! ### The proposal (untrusted) -/

section Proposal

open Sup.Cantor

/-- A candidate prime: the curve modulo `p` (`MP`), its genus, the reduced class, the branch
`V₀` and a multiple of the order of the class (baby-step giant-step, a111's `MCP.orderOf`). -/
structure Cand where
  p : ℕ
  fm : MP
  g : ℕ
  G0 : MCP.Div
  V0 : MP
  ord : ℕ

variable {K : Type*} [Field K] [DecidableEq K] (redAt : (p : ℕ) → Option (RedFns p K))
variable (cpv : CertProv K)

/-- The candidate at `p`, if the width of the Hasse–Weil interval is at most `cap`. -/
def candAt (fK : CPoly K) (V : List (K × K × ℕ)) (cap p : ℕ) : Option Cand :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    match redAt p with
    | none => none
    | some R =>
      let fm : MP := Cantor.trim ((fK.map R.red).toArray.map fun c ↦ c.val)
      let g := (fm.size - 2) / 2
      let sq := Nat.sqrt p
      if cap < (sq + 2) ^ (2 * g) - (sq - 1) ^ (2 * g) then none
      else
        let pts := V.map fun v ↦ ((R.red v.1).val, (R.red v.2.1).val, v.2.2)
        let U0 := MP.prodPowsN p (pts.map fun x ↦ (x.1, x.2.2))
        let Ub := MP.prodPowsN p (pts.map fun x ↦ (x.1, max x.2.2 1))
        let maxe := pts.foldl (fun a x ↦ max a x.2.2) 1
        let V0 := MP.newton p fm Ub (MP.interp p (pts.map fun x ↦ (x.1, x.2.1)))
          (MP.log2up maxe + 1)
        let G0 : MCP.Div := (U0, (Cantor.divMod p V0 U0).2)
        (MCP.orderOf p g fm (MCP.reduce p g fm G0)).map fun ord ↦ ⟨p, fm, g, G0, V0, ord⟩
  else none

/-- The certificate of a candidate for the multiple `m`. -/
def certOf (c : Cand) (m : ℕ) : Option CCert :=
  (MCP.chainFor c.p c.g c.fm c.G0 m).map fun steps ↦ ⟨c.p, c.V0.toList, steps⟩

/-- The certificates for the pair `(P, Q)`, the negative chain at `P`. -/
def tryPair (P Q : Cand) : Option (CCert × CCert × CCert) := do
  let t := tFast P.p Q.p P.ord Q.ord
  if t % P.ord == 0 then none
  let cp ← certOf P P.ord
  let cq ← certOf Q Q.ord
  let cl ← certOf P t
  pure (cp, cq, cl)

/-- **The proposal**: the primes of `ps` of checked good reduction, at most `np` candidates,
each new one paired with the earlier ones (the pairs run through the checker); only the primes
below the first whose Hasse–Weil interval is wider than `cap`. -/
def hintMC (ps : List ℕ) (np cap : ℕ) (fK : CPoly K) (V : List (K × K × ℕ)) :
    Option (CCert × CCert × CCert) :=
  let α : Fin V.length → K := fun i ↦ (V.get i).1
  let β : Fin V.length → K := fun i ↦ (V.get i).2.1
  let mu : Fin V.length → ℕ := fun i ↦ (V.get i).2.2
  -- the certificates are run through the checker here (a chain step the checker does not take,
  -- such as a composition with a common factor modulo a small prime, discards the pair)
  let ok : CCert × CCert × CCert → Bool := fun c ↦ withMC redAt fK α β mu c.1 c.2.1 c.2.2
  let g := (fK.length - 2) / 2
  -- the primes within the width `cap`; first those modulo which `f` has no root (the checker
  -- takes only reduced divisors prime to `f`, and a root of `f` modulo `p` makes a chain through
  -- a Weierstrass point likely)
  let ps0 := ps.takeWhile fun p ↦ (Nat.sqrt p + 2) ^ (2 * g) - (Nat.sqrt p - 1) ^ (2 * g) ≤ cap
  let rootless : ℕ → Bool := fun p ↦
    if hp : p.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      match redAt p with
      | some R => (List.range p).all fun x ↦ evalC (fK.map R.red) (x : ZMod p) != 0
      | none => false
    else false
  let ps1 := ps0.filter rootless ++ ps0.filter fun p ↦ !rootless p
  let rec go : List ℕ → ℕ → List Cand → Option (CCert × CCert × CCert)
    | [], _, _ => none
    | _, 0, _ => none
    | p :: ps, k + 1, seen =>
      if goodPrime redAt cpv fK 2 α β p then
        match candAt redAt fK V cap p with
        | none => go ps (k + 1) seen
        | some Q =>
          match seen.findSome? (fun P ↦ ((tryPair P Q).filter ok).orElse fun _ ↦
              (tryPair Q P).filter ok) with
          | some c => some c
          | none => go ps k (seen ++ [Q])
      else go ps (k + 1) seen
  go ps1 np []

end Proposal

/-- The primes of the proposal. -/
def mcPs : List ℕ := (List.range 400).filter fun p ↦ decide p.Prime && decide (3 ≤ p)

/-- The width of the Hasse–Weil interval searched at one prime. -/
def mcCap : ℕ := 1100000000

/-- The number of candidate primes. -/
def mcNp : ℕ := 8

end TC

/-! ### The front end over `ℚ[θ]/(M)` with this oracle -/

open EllAlgo EllQuad Jac NFC

/-- The oracle over a number field. -/
def torsMCNF (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] (fK : CPoly (NFC.NF M)) (n : ℕ) :
    List (NFC.NF M × NFC.NF M × ℕ) → Option (Option ℕ) :=
  TC.torsOracleMC (nfRedAt (M := M) (M.map Rat.num)) (searchCert fK n)
    (TC.hintMC (nfRedAt (M := M) (M.map Rat.num)) (searchCert fK n) TC.mcPs TC.mcNp TC.mcCap fK)
    fK n

/-- **`yⁿ = f(x)`, `gcd(n, deg f) = 1`, with poles, over `ℚ[θ]/(M)`: the Cantor oracle only.**
(`supPtsFrontO` with `torsMCNF` in place of the order search: an answer only when every residue
divisor that needs the oracle is proved of infinite order.) -/
def supPtsFrontMC (M f : CPoly ℚ) (n : ℕ) (A : List (CPoly ℚ)) (D : CPoly ℚ) : Option Bool :=
  if hM : Kron.irredQ M = true then
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    let TU := (adaptBasis (Kron.degC M) (ptsResidues M f n A D)).getD ([], [])
    letI : EllQuad.QCoords (NFC.NF M) := coordsOf M TU.1 TU.2
    match nfZeta M n with
    | some ζ =>
      if 0 < n ∧ isPrimRoot M n ζ = true then
        superFrontPtsK2 (Sup.KerNF.kerNF M) (liftK (K := NFC.NF M) f) n ζ
          (torsMCNF M (liftK (K := NFC.NF M) f) n)
          (nfRoots M) (nfNth M n) (A.map (liftK (K := NFC.NF M))) (liftK (K := NFC.NF M) D)
      else none
    | none => none
  else none

section Spec

open Differential IntermediateField

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Correctness of `supPtsFrontMC`**: every answer is correct. -/
theorem supPtsFrontMC_specI (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (M f : CPoly ℚ) (n : ℕ) (hy : y ^ n = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (ι0 : ∀ [Fact (Irreducible (toPoly M))], NFC.NF M →+* Kc) (ans : Bool)
    (h : supPtsFrontMC M f n A D = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  unfold supPtsFrontMC at h
  split_ifs at h with hM
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  simp only at h
  letI : EllQuad.QCoords (NFC.NF M) := coordsOf M
    ((adaptBasis (Kron.degC M) (ptsResidues M f n A D)).getD ([], [])).1
    ((adaptBasis (Kron.degC M) (ptsResidues M f n A D)).getD ([], [])).2
  split at h
  swap
  · cases h
  split_ifs at h with hz
  obtain ⟨hn, hζ⟩ := hz
  let ι : NFC.NF M →+* Kc := ι0
  have hyK : y ^ n = aeval x ((toPoly (liftK (K := NFC.NF M) f)).map ι) := by
    rw [map_liftK_comp]; exact hy
  have hmZ : toPoly M = (toPoly (M.map Rat.num)).map (Int.castRingHom ℚ) :=
    (Kron.polyZ_map M (int_of_irredQ hM)).symm
  have hspec := superFrontPtsK2_spec (Sup.KerNF.kerNF M) hC x y hx ι (liftK (K := NFC.NF M) f) hn
    hyK hgen (isPrimRoot_spec hn hζ) _
    (fun hsq hcop ↦ TC.torsOracleMC_spec (nfRedAt (M := M) (M.map Rat.num))
      (searchCert (liftK (K := NFC.NF M) f) n) (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR)
      _ hsq hcop) _ _ _ _ ans h
  rw [hspec]
  have hA : ∀ j, (toPoly ((A.map (liftK (K := NFC.NF M))).getD j [])).map ι =
      (toPoly (A.getD j [])).map (algebraMap ℚ Kc) := fun j ↦ by
    rw [show ([] : CPoly (NFC.NF M)) = liftK (K := NFC.NF M) [] from rfl, List.getD_map,
      map_liftK_comp]
  simp only [hA, map_liftK_comp]

end Spec

end Sup

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC

open Polynomial Differential IntermediateField

universe u

/-- The front end `supPtsFrontMC` on the expression tree. -/
def kumSupPtsCC (M p : CPoly ℚ) (n : ℕ) (e : EE) : Option Bool :=
  (kumData n p e).bind fun AD ↦ supPtsFrontMC M p n AD.1 AD.2

theorem kumSupPtsCC_spec {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
    [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (M p : CPoly ℚ) (n : ℕ) (e : EE) (ans : Bool)
    (h : kumSupPtsCC M p n e = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  have hM : Irreducible (toPoly M) := by unfold supPtsFrontMC at hf; exact irred_of_dite hf
  exact kum_transfer n p e A D hd M hM ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      supPtsFrontMC_specI hC x y hx M p n hy hg A D (@ι0) ans hf) T hn hgen

/-- The field of the poles and their ordinates (untrusted; the front end re-checks the
irreducibility), as `KS.frontStages` builds it for `supPts`; `none` without poles outside the
branch points (the front end would decide without the oracle, as the other routes do), and
unless those poles are rational (the field is then that of their ordinates; with irrational
poles the search for the field can take minutes). -/
def fieldMC (p : CPoly ℚ) (t : EE) : Option (CPoly ℚ) :=
  (kumData 2 p t).bind fun AD ↦
    let D := AD.2
    -- only with poles outside the branch points
    let rD := CPoly.div (trim D) (CPoly.gcd (trim D) (CPoly.deriv (trim D)))
    let need := (trim rD).length - (CPoly.gcd rD (trim p)).length
    -- the poles outside the branch points, all rational (found among `KS.ptCands`)
    let nb := (KS.ptCands.filter fun c ↦ Kron.evalC rD c = 0 ∧ Kron.evalC p c ≠ 0).dedup.length
    if need = 0 ∨ nb ≠ need then none
    else
      let vals0 := ((KS.ptCands.filter fun c ↦ Kron.evalC D c = 0 ∧ Kron.evalC p c ≠ 0).dedup.map
        (Kron.evalC p)).dedup
      some (KS.cycField 2 vals0 p D [0, 1])

/-- **The raw run**: a square root of a squarefree polynomial of odd degree at least `5`, the
front end over the field of the poles with the Cantor oracle. -/
def certRNMC (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (n = 2) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf &&
      decide ((trim p).length % 2 = 0) && decide (6 ≤ (trim p).length) then
    (fieldMC p t).bind fun M ↦ kumSupPtsCC M p 2 t
  else none

theorem rawSoundN_certMC : RawSoundN.{u} certRNMC := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNMC at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hn, hsqc⟩, hlen⟩, hnf⟩, -⟩, -⟩ := hok
  subst hn
  obtain ⟨M, -, hM⟩ := Option.bind_eq_some_iff.mp h
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  exact raw_of_tree 2 (by norm_num) p hsq hdeg t hnf d
    (fun T hn' hg' ↦ kumSupPtsCC_spec M p 2 t d hM T hn' hg') hC hconst x y hx hy hgen

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front Differential

/-- **One square root of a polynomial of odd degree at least `5` over `ℚ(x)`, with poles**: the
cyclotomic front end over the field of the poles, every residue divisor proved of infinite order
by Cantor chains modulo three primes (`Sup.TC.torsOracleMC`). -/
def uDecideMC (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run certRNMC e
  | _ => none

universe u

/-- **`uDecideMC` is correct.** -/
theorem uDecideMC_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideMC e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideMC at h
  split at h
  · exact Prep.run_spec _ rawSoundN_certMC _ e ans h hC hconst x ρ hx hR hG
  · cases h

theorem uDecideMC_ok : UOK uDecideMC :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uDecideMC_spec e ans h hC hconst x ρ hx hR hG

end Uni
