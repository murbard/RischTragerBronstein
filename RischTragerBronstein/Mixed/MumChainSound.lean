import RischTragerBronstein.Mixed.MumChainCheck

/-!
# The Mumford torsion check by Cantor chains (a111)

a109's `mumCheck` certifies `m Γ̄` principal modulo `p` by one function of degree `m deg Γ`
(`posTest`) and `t Γ̄` non-principal by a rank test of size `t deg Γ` (`negTest`); orders above a
few hundred are out of reach. Here both are **Cantor chains** (`MumChainCheck`): `O(log m)` steps,
each a function `A + B y` of degree about `deg Γ + 2g`.

* `pBase`: a109's checks at one prime (`pOKF`) without the multiple: the roots of each component,
  base points, non-speciality; `pBase_comp`, `pBase_nodup`, `pBase_base`, `pBase_split`,
  **`pBase_facts`** (a109's proofs);
* `pOKC`: `pBase`, the base pair `(U₀, V₀)` (`U₀ = ∏ (x − r)^{mₖ}`, `V₀(r) = wₖ(r)`), a chain
  ending in a constant; its multiple `mC` is the order;
* `tC`: `gcd(m_p p^K, m_q q^K)`, `K = ⌊log₂(m_p + m_q)⌋` (enough: **`gcd_dvd_gcd_log`**);
* `negC`: a chain at `p` ending in `(tC, u, v)`, `0 < deg u < deg f`;
* **`mumCheckC_sound`**: no multiple of `Γ` is principal (the statement of `mumCheck_sound`);
* `MCert`, `mumAny`, **`mumAny_sound`**: either certificate.
-/

open Polynomial CPoly CPoly.Kron EllQuad

namespace Sup.MO

section ModP

variable (p : ℕ) [Fact p.Prime]

/-- a109's checks at one prime, without the multiple. -/
def pBase (f : CPoly ℚ) (cs : List MComp) (P : MPrime) : Bool :=
  let fp : CPoly (ZMod p) := f.map (Jac.ratMod p)
  let xs := castN p P.xs
  let ys := castN p P.ys
  let ζ0 : ZMod p := (P.z0 : ZMod p)
  let lam := P.lam.map (castN p)
  let g := P.xs.length
  let d := f.length - 1
  p != 2 && Jac.pIntL p f && decide (Jac.ratMod p (f.getD (f.length - 1) 0) ≠ 0) &&
    squarefreeCheck fp && decide (d - 1 ≤ 2 * g) && decide (ζ0 ^ 2 = 1) && decide (ζ0 ≠ 1) &&
    decide (P.ys.length = g) &&
    (List.range g).all (fun i ↦ decide (ys.getD i 0 ^ 2 = evalC fp (xs.getD i 0) ∧
      ys.getD i 0 ≠ 0)) &&
    decide xs.Nodup && nsCheckZ p d 2 g xs ys ζ0 lam &&
    (List.range cs.length).all (fun k ↦
      decide ((((compU cs k).getD ((compU cs k).length - 1) 0 : ℤ) : ZMod p) ≠ 0) &&
      decide ((P.rts.getD k []).length + 1 = (compU cs k).length) && Jac.pIntL p (compW cs k) &&
      (rzP p P.rts k).all (fun r ↦ evalC (uP p cs k) r == 0 &&
        evalC (CPoly.deriv (uP p cs k)) r != 0 && evalC (wP p cs k) r != 0 &&
        !(xs.contains r))) &&
    decide (((List.range cs.length).flatMap (rzP p P.rts)).Nodup)


end ModP


section Facts

variable {p : ℕ} [hp : Fact p.Prime]

/-- What `pBase` says about one component. -/
lemma pBase_comp {f : CPoly ℚ} {cs : List MComp} {P : MPrime} (h : pBase p f cs P = true) (k : ℕ)
    (hk : k < cs.length) :
    ((((compU cs k).getD ((compU cs k).length - 1) 0 : ℤ) : ZMod p) ≠ 0) ∧
      (P.rts.getD k []).length + 1 = (compU cs k).length ∧ Jac.pIntL p (compW cs k) = true ∧
      ∀ r ∈ rzP p P.rts k, evalC (uP p cs k) r = 0 ∧ evalC (CPoly.deriv (uP p cs k)) r ≠ 0 ∧
        evalC (wP p cs k) r ≠ 0 ∧ r ∉ castN p P.xs := by
  unfold pBase at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have h12 := h.1.2 k hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq, Bool.not_eq_true'] at h12
  obtain ⟨⟨⟨hlc, hlen⟩, hint⟩, hr⟩ := h12
  refine ⟨hlc, hlen, hint, fun r hr' ↦ ?_⟩
  have := hr r hr'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨h1, h2, h3, fun hm ↦ ?_⟩
  rw [List.contains_iff_mem.mpr hm] at h4
  cases h4

lemma pBase_nodup {f : CPoly ℚ} {cs : List MComp} {P : MPrime} (h : pBase p f cs P = true) :
    ((List.range cs.length).flatMap (rzP p P.rts)).Nodup := by
  unfold pBase at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

lemma pBase_base {f : CPoly ℚ} {cs : List MComp} {P : MPrime} (h : pBase p f cs P = true) :
    p ≠ 2 ∧ Jac.pIntL p f = true ∧ Jac.ratMod p (f.getD (f.length - 1) 0) ≠ 0 ∧
      squarefreeCheck (f.map (Jac.ratMod p)) = true ∧ f.length - 1 - 1 ≤ 2 * P.xs.length ∧
      (P.z0 : ZMod p) ^ 2 = 1 ∧ (P.z0 : ZMod p) ≠ 1 ∧ P.ys.length = P.xs.length ∧
      (∀ i < P.xs.length, (castN p P.ys).getD i 0 ^ 2 =
        evalC (f.map (Jac.ratMod p)) ((castN p P.xs).getD i 0) ∧ (castN p P.ys).getD i 0 ≠ 0) ∧
      (castN p P.xs).Nodup ∧
      nsCheckZ p (f.length - 1) 2 P.xs.length (castN p P.xs) (castN p P.ys) (P.z0 : ZMod p)
        (P.lam.map (castN p)) = true := by
  unfold pBase at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, -⟩, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun i hi ↦ h9 i hi, h10, h11⟩

/-- **Every component splits over `ℚ_p`.** -/
lemma pBase_split {f : CPoly ℚ} {cs : List MComp} {P : MPrime} (h : pBase p f cs P = true) (k : ℕ)
    (hk : k < cs.length) : ((toPoly (compU cs k)).map (algebraMap ℤ ℚ_[p])).Splits := by
  obtain ⟨hlc, hlen, -, hr⟩ := pBase_comp h k hk
  have hnd := (List.nodup_flatMap.mp (pBase_nodup h)).1 k (List.mem_range.mpr hk)
  exact (comp_lifts (compU cs k) (P.rts.getD k []) hlc hlen hnd
    (fun r hr' ↦ ⟨(hr _ (List.mem_map_of_mem hr')).1, (hr _ (List.mem_map_of_mem hr')).2.1⟩)).2.2

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option maxHeartbeats 8000000 in
/-- **The good-reduction data at a prime that passes `pBase`.** -/
theorem pBase_facts (f : CPoly ℚ) (cs : List MComp) (P : MPrime) (h : pBase p f cs P = true)
    (hf1 : 1 < f.length)
    (hmum : ∀ k < cs.length, toPoly ((compU cs k).map fun a : ℤ ↦ (a : ℚ)) ∣
      toPoly (compW cs k) ^ 2 - toPoly f)
    (φ : K →+* ℚ_[p]) {r : ℕ} (αK : Fin r → K) (κ : Fin r → ℕ) (hκ : ∀ q, κ q < cs.length)
    (hα : Function.Injective αK) (hu : ∀ q, aeval (αK q) (toPoly (compU cs (κ q))) = 0)
    (hcard : ∀ k < cs.length,
      (Finset.univ.filter fun q ↦ κ q = k).card = (compU cs k).length - 1) :
    ∃ D : SupGoodData p φ (toPoly (liftK (K := K) f)) 2 αK
        (fun q ↦ aeval (αK q) (toPoly (compW cs (κ q)))),
      D.f.map PadicInt.toZMod = toPoly (f.map (Jac.ratMod p)) ∧
      (∀ q, PadicInt.toZMod (D.β q) = evalC (wP p cs (κ q)) (PadicInt.toZMod (D.α q))) ∧
      (Function.Injective fun q ↦ PadicInt.toZMod (D.α q)) ∧
      (∀ k < cs.length, (rzP p P.rts k).Nodup) ∧
      (∀ k < cs.length, (Finset.univ.filter fun q ↦ κ q = k).image
        (fun q ↦ PadicInt.toZMod (D.α q)) = (rzP p P.rts k).toFinset) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := pBase_base h
  have hnodup := List.nodup_flatMap.mp (pBase_nodup h)
  have hnd : ∀ k < cs.length, (rzP p P.rts k).Nodup := fun k hk ↦
    hnodup.1 k (List.mem_range.mpr hk)
  have hlifts := fun k (hk : k < cs.length) ↦
    comp_lifts (compU cs k) (P.rts.getD k []) (pBase_comp h k hk).1 (pBase_comp h k hk).2.1
      (hnd k hk) (fun r hr' ↦ ⟨((pBase_comp h k hk).2.2.2 _ (List.mem_map_of_mem hr')).1,
        ((pBase_comp h k hk).2.2.2 _ (List.mem_map_of_mem hr')).2.1⟩)
  -- the lifts of the abscissae
  have hroot : ∀ q, aeval (φ (αK q)) (toPoly (compU cs (κ q))) = 0 := fun q ↦ by
    rw [← map_aevalZ, hu q, map_zero]
  have hz : ∀ q, ∃ z : ℤ_[p], φ (αK q) = z ∧ PadicInt.toZMod z ∈ rzP p P.rts (κ q) :=
    fun q ↦ (hlifts (κ q) (hκ q)).1 _ (hroot q)
  choose z hzφ hzr using hz
  have hzroot : ∀ q, aeval ((z q : ℤ_[p]) : ℚ_[p]) (toPoly (compU cs (κ q))) = 0 := fun q ↦ by
    rw [← hzφ]; exact hroot q
  -- the ordinates
  have hW : ∀ q, ∃ w : ℤ_[p], aeval ((z q : ℤ_[p]) : ℚ_[p]) (toPoly (compW cs (κ q))) = w ∧
      PadicInt.toZMod w = evalC (wP p cs (κ q)) (PadicInt.toZMod (z q)) := fun q ↦
    lift_eval _ (pBase_comp h (κ q) (hκ q)).2.2.1 (z q)
  choose W hWe hWr using hW
  set βK : Fin r → K := fun q ↦ aeval (αK q) (toPoly (compW cs (κ q))) with hβK
  have hβφ : ∀ q, φ (βK q) = W q := fun q ↦ by
    rw [hβK]; simp only; rw [map_aevalQ, hzφ, hWe]
  set R := phiFns (p := p) φ with hR
  have hRα : ∀ q, R.ok (αK q) = true ∧ R.red (αK q) = PadicInt.toZMod (z q) := fun q ↦
    phiFns_of φ (hzφ q)
  have hRβ : ∀ q, R.ok (βK q) = true ∧ R.red (βK q) = PadicInt.toZMod (W q) := fun q ↦
    phiFns_of φ (hβφ q)
  -- rational coefficients
  have hpint : ∀ a ∈ f, a.den % p ≠ 0 := by simpa [Jac.pIntL] using h2
  have hrat : ∀ a : ℚ, a.den % p ≠ 0 → R.ok (a : K) = true ∧ R.red (a : K) = Jac.ratMod p a := by
    intro a ha
    obtain ⟨w, hw, hwr⟩ := Jac.exists_lift_rat (p := p) ha
    have : φ (a : K) = w := by rw [map_ratCast, hw]
    rw [← hwr]
    exact phiFns_of φ this
  have hfmap : (liftK (K := K) f).map R.red = f.map (Jac.ratMod p) := by
    rw [liftK, List.map_map]
    apply List.map_congr_left
    intro a ha
    exact (hrat a (hpint a ha)).2
  have hlenK : (liftK (K := K) f).length = f.length := by simp [liftK]
  -- the residues are injective
  have hinj : Function.Injective fun q ↦ PadicInt.toZMod (z q) := by
    intro q q' hqq
    simp only at hqq
    by_cases hk : κ q = κ q'
    · have hz' : aeval ((z q' : ℤ_[p]) : ℚ_[p]) (toPoly (compU cs (κ q))) = 0 := by
        rw [hk]; exact hzroot q'
      have : z q = z q' := (hlifts (κ q) (hκ q)).2.1 _ _ (hzroot q) hz' hqq
      apply hα
      apply φ.injective
      rw [hzφ, hzφ, this]
    · exfalso
      have hdis := disj_of_pair hnodup.2 (hκ q) (hκ q') hk
      exact hdis (hzr q) (by rw [hqq]; exact hzr q')
  -- the good-reduction conditions
  have hsc : supCheckR p R (liftK (K := K) f) 2 P.xs.length αK βK (castN p P.xs) (castN p P.ys)
      (P.z0 : ZMod p) (P.lam.map (castN p)) := by
    refine ⟨le_refl 2, two_ne_zero_of (hp2 := h1), by omega, ?_, ?_, ?_, ?_, h6, ?_, ?_, ?_, ?_,
      h10, fun q ↦ ?_, fun q q' ↦ ?_, fun q q' hne he ↦ absurd (hα he) hne, ?_⟩
    · intro c hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact (hrat a (hpint a ha)).1
    · have e : (liftK (K := K) f).getD ((liftK (K := K) f).length - 1) 0 =
          ((f.getD (f.length - 1) 0 : ℚ) : K) := by
        rw [hlenK, List.getD_eq_getElem _ _ (by rw [hlenK]; omega),
          List.getD_eq_getElem _ _ (by omega)]
        simp [liftK]
      have hmem : f.getD (f.length - 1) 0 ∈ f := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      rw [e, (hrat _ (hpint _ hmem)).2]
      exact h3
    · rw [hlenK]; omega
    · rw [hfmap]; exact h4
    · intro l hl hl0
      have : l = 1 := by simp at hl; omega
      subst this
      rw [pow_one]; exact h7
    · simp [castN]
    · simp [castN, h8]
    · intro i hi
      rw [hfmap]
      exact h9 i (List.mem_range.mp hi)
    · obtain ⟨-, -, -, hr⟩ := pBase_comp h (κ q) (hκ q)
      obtain ⟨-, -, hw0, hxs⟩ := hr _ (hzr q)
      refine ⟨(hRα q).1, (hRβ q).1, by rw [(hRβ q).2, hWr]; exact hw0, ?_, fun x hx ↦ ?_⟩
      · rw [aeval_liftK_evalC]
        obtain ⟨G, hG⟩ := hmum (κ q) (hκ q)
        have := congrArg (aeval (αK q)) hG
        rw [map_sub, map_pow, map_mul, aeval_castQ, hu q, zero_mul, sub_eq_zero] at this
        exact this
      · rw [(hRα q).2]
        intro he
        exact hxs (he ▸ hx)
    · by_cases hqq : q = q'
      · left; rw [hqq]
      · right
        rw [(hRα q).2, (hRα q').2]
        exact fun he ↦ hqq (hinj he)
    · rw [hlenK]; exact h11
  obtain ⟨D, hDf, hDα, hDβ⟩ := supCheckR_spec R φ (phiFns_valid φ) hsc
  have hDα' : ∀ q, PadicInt.toZMod (D.α q) = PadicInt.toZMod (z q) := fun q ↦ by
    rw [hDα, (hRα q).2]
  refine ⟨D, by rw [hDf, hfmap], fun q ↦ ?_, ?_, hnd, fun k hk ↦ ?_⟩
  · rw [hDβ, (hRβ q).2, hWr, hDα']
  · intro q q' hqq
    simp only [hDα'] at hqq
    exact hinj hqq
  · have hinjD : Function.Injective fun q ↦ PadicInt.toZMod (D.α q) := by
      intro q q' hqq
      simp only [hDα'] at hqq
      exact hinj hqq
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      rw [List.mem_toFinset, hDα', ← (Finset.mem_filter.mp hq).2]
      exact hzr q
    · rw [Finset.card_image_of_injective _ hinjD, hcard k hk, List.toFinset_card_of_nodup (hnd k hk)]
      have := (pBase_comp h k hk).2.1
      simp only [rzP, castN, List.length_map]
      omega


end Facts

/-! ### The chain data and checks -/

/-- A step of a chain, the polynomials modulo `p` as lists of naturals. -/
structure CStepN where
  i : ℕ
  j : ℕ
  u : List ℕ
  v : List ℕ
  d : List ℕ
  c : List ℕ
  W : List ℕ
  V : List ℕ
  A : List ℕ
  B : List ℕ
  deriving Inhabited

/-- The data at one prime: a109's base data (`m`, `V`, `A`, `B`, `Q₁`, `Q₂` unused), the branch
`V₀` modulo `U₀ = ∏ (x − r)^{mₖ}`, the chain for the order. -/
structure CPrime where
  base : MPrime
  V0 : List ℕ
  steps : List CStepN
  deriving Inhabited

section ModPC

variable (p : ℕ) [Fact p.Prime]

def CStepN.cast (s : CStepN) : MC.Step (ZMod p) :=
  ⟨s.i, s.j, castN p s.u, castN p s.v, castN p s.d, castN p s.c, castN p s.W, castN p s.V,
    castN p s.A, castN p s.B⟩

/-- The last entry of a chain from the base `(U₀, V₀)`. -/
def endOf (f : CPoly ℚ) (cs : List MComp) (P : CPrime) (steps : List CStepN) :
    Option (MC.Ent (ZMod p)) :=
  MC.chainEnd (f.map (Jac.ratMod p)) (UP p cs P.base.rts 1) (castN p P.V0)
    (steps.map (CStepN.cast p))

/-- **The checks at one prime**: `pBase`, the base pair, a chain ending in a constant. -/
def pOKC (f : CPoly ℚ) (cs : List MComp) (P : CPrime) : Bool :=
  pBase p f cs P.base && MC.validC (f.map (Jac.ratMod p)) (UP p cs P.base.rts 1) (castN p P.V0) &&
    branchOK p cs P.base.rts (castN p P.V0) &&
    match endOf p f cs P P.steps with
    | some e => MC.endPos e
    | none => false

/-- The multiple certified at the prime. -/
def mAt (f : CPoly ℚ) (cs : List MComp) (P : CPrime) : ℕ :=
  match endOf p f cs P P.steps with
  | some e => e.1
  | none => 0

end ModPC

def pOKC' (f : CPoly ℚ) (cs : List MComp) (P : CPrime) : Bool :=
  if hp : P.base.p.Prime then
    haveI : Fact P.base.p.Prime := ⟨hp⟩
    pOKC P.base.p f cs P
  else false

def mC (f : CPoly ℚ) (cs : List MComp) (P : CPrime) : ℕ :=
  if hp : P.base.p.Prime then
    haveI : Fact P.base.p.Prime := ⟨hp⟩
    mAt P.base.p f cs P
  else 0

/-- `gcd(m_p p^K, m_q q^K)`, `K = ⌊log₂(m_p + m_q)⌋`. -/
def tC (mp p mq q : ℕ) : ℕ := Nat.gcd (mp * p ^ Nat.log 2 (mp + mq)) (mq * q ^ Nat.log 2 (mp + mq))

/-- **The negative test at the first prime**: a chain ending in `(tC, u, v)`, `0 < deg u < deg f`. -/
def negC (f : CPoly ℚ) (cs : List MComp) (Pp Pq : CPrime) (negSteps : List CStepN) : Bool :=
  if hp : Pp.base.p.Prime then
    haveI : Fact Pp.base.p.Prime := ⟨hp⟩
    match endOf Pp.base.p f cs Pp negSteps with
    | some e => MC.endNeg (f.map (Jac.ratMod Pp.base.p))
        (tC (mC f cs Pp) Pp.base.p (mC f cs Pq) Pq.base.p) e
    | none => false
  else false

/-- **The check by chains**: as `mumCheck`, the two primes and the negative test by chains. -/
def mumCheckC (f : CPoly ℚ) (cs : List MComp) (Pp Pq : CPrime) (negSteps : List CStepN) : Bool :=
  squarefreeCheck f && decide (1 < f.length) && decide (f.getD (f.length - 1) 0 ≠ 0) &&
    decide ((f.length - 1) % 2 = 1) &&
    (List.range cs.length).all (fun k ↦ isZero (divMod (sub (mul (compW cs k) (compW cs k)) f)
      ((compU cs k).map fun a : ℤ ↦ (a : ℚ))).2) &&
    decide (Pp.base.p ≠ Pq.base.p) && pOKC' f cs Pp && pOKC' f cs Pq && negC f cs Pp Pq negSteps

/-! ### Arithmetic -/

lemma factorization_le_log {n m : ℕ} (hn : n ≠ 0) (hnm : n ≤ m) (ℓ : ℕ) :
    n.factorization ℓ ≤ Nat.log 2 m := by
  by_cases hℓ : ℓ.Prime
  · have h1 : ℓ ^ (n.factorization ℓ) ≤ n := Nat.ordProj_le ℓ hn
    have h2 : 2 ^ (n.factorization ℓ) ≤ ℓ ^ (n.factorization ℓ) :=
      Nat.pow_le_pow_left hℓ.two_le _
    exact Nat.le_log_of_pow_le (by norm_num) (h2.trans (h1.trans hnm))
  · rw [Nat.factorization_eq_zero_of_not_prime n hℓ]; exact Nat.zero_le _

lemma gcd_dvd_log_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {mp mq : ℕ}
    (hmp : mp ≠ 0) (hmq : mq ≠ 0) (a b : ℕ) :
    Nat.gcd (mp * p ^ a) (mq * q ^ b) ∣ mp * p ^ Nat.log 2 (mp + mq) := by
  have hG0 : Nat.gcd (mp * p ^ a) (mq * q ^ b) ≠ 0 :=
    Nat.gcd_ne_zero_left (Nat.mul_ne_zero hmp (pow_ne_zero _ hp.ne_zero))
  rw [← Nat.factorization_le_iff_dvd hG0 (Nat.mul_ne_zero hmp (pow_ne_zero _ hp.ne_zero))]
  intro ℓ
  by_cases hℓ : ℓ = p
  · subst hℓ
    have h1 := (Nat.factorization_le_iff_dvd hG0 (Nat.mul_ne_zero hmq (pow_ne_zero _ hq.ne_zero))).mpr
      (Nat.gcd_dvd_right _ _) ℓ
    rw [factorization_mul_pow_other hq hpq mq b hmq] at h1
    have h2 := factorization_le_log hmq (Nat.le_add_left mq mp) ℓ
    rw [Nat.factorization_mul hmp (pow_ne_zero _ hp.ne_zero), Nat.factorization_pow,
      hp.factorization]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    omega
  · have h1 := (Nat.factorization_le_iff_dvd hG0 (Nat.mul_ne_zero hmp (pow_ne_zero _ hp.ne_zero))).mpr
      (Nat.gcd_dvd_left _ _) ℓ
    rw [factorization_mul_pow_other hp hℓ mp a hmp] at h1
    rw [factorization_mul_pow_other hp hℓ mp _ hmp]
    exact h1

/-- **The exponent `⌊log₂(m_p + m_q)⌋` is enough.** -/
lemma gcd_dvd_gcd_log {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {mp mq : ℕ}
    (hmp : mp ≠ 0) (hmq : mq ≠ 0) (a b : ℕ) :
    Nat.gcd (mp * p ^ a) (mq * q ^ b) ∣ tC mp p mq q := by
  refine Nat.dvd_gcd (gcd_dvd_log_one hp hq hpq hmp hmq a b) ?_
  rw [Nat.gcd_comm]
  have := gcd_dvd_log_one hq hp (Ne.symm hpq) hmq hmp b a
  rwa [add_comm mq mp] at this

/-! ### Soundness -/

section AtPrime

variable {p : ℕ} [hp : Fact p.Prime]

lemma fp_facts {f : CPoly ℚ} {cs : List MComp} {P : MPrime} (h : pBase p f cs P = true)
    (hlen : 1 < f.length) (hodd : (f.length - 1) % 2 = 1) :
    Squarefree (toPoly (f.map (Jac.ratMod p))) ∧
      (toPoly (f.map (Jac.ratMod p))).natDegree = f.length - 1 ∧ ((2 : ℕ) : ZMod p) ≠ 0 := by
  obtain ⟨h1, -, h3, h4, -⟩ := pBase_base h
  refine ⟨squarefreeCheck_sound h4, ?_, two_ne_zero_of (hp2 := h1)⟩
  have hl : (f.map (Jac.ratMod p)).getD ((f.map (Jac.ratMod p)).length - 1) 0 ≠ 0 := by
    rw [List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
    rwa [List.getD_eq_getElem _ _ (by omega)] at h3
  rw [natDegree_of_last hl, List.length_map]

/-- The curve modulo `p`. -/
noncomputable def curveP {f : CPoly ℚ} {cs : List MComp} {P : MPrime} (h : pBase p f cs P = true)
    (hlen : 1 < f.length) (hodd : (f.length - 1) % 2 = 1) :
    Differential.SuperData (ZMod p) (AlgebraicClosure (RatFunc (ZMod p))) :=
  Differential.SuperData.stdSuper (ZMod p) (toPoly (f.map (Jac.ratMod p))) 2 two_pos
    (fp_facts h hlen hodd).1 (by rw [(fp_facts h hlen hodd).2.1]; omega) (fp_facts h hlen hodd).2.2

lemma curveP_cop {f : CPoly ℚ} {cs : List MComp} {P : MPrime} (h : pBase p f cs P = true)
    (hlen : 1 < f.length) (hodd : (f.length - 1) % 2 = 1) :
    Nat.Coprime (curveP h hlen hodd).n (curveP h hlen hodd).p.natDegree := by
  show Nat.Coprime 2 (toPoly (f.map (Jac.ratMod p))).natDegree
  rw [(fp_facts h hlen hodd).2.1, Nat.coprime_two_left]
  exact Nat.odd_iff.mpr hodd

/-- **The positive chain at one prime**: `mAt Γ̄` is principal modulo `p`. -/
theorem pos_at {f : CPoly ℚ} {cs : List MComp} {P : CPrime} (h : pOKC p f cs P = true)
    (hlen : 1 < f.length) (hodd : (f.length - 1) % 2 = 1) {r : ℕ} (a b : Fin r → ZMod p)
    (κ : Fin r → ℕ) (hκ : ∀ q, κ q < cs.length) (hnd : ∀ k < cs.length, (rzP p P.base.rts k).Nodup)
    (himg : ∀ k < cs.length, (Finset.univ.filter fun q ↦ κ q = k).image a =
      (rzP p P.base.rts k).toFinset)
    (hinj : Function.Injective a) (hmem : ∀ q, a q ∈ rzP p P.base.rts (κ q))
    (hb : ∀ q, b q = evalC (wP p cs (κ q)) (a q))
    (hbf : ∀ q, b q ^ 2 = (toPoly (f.map (Jac.ratMod p))).eval (a q)) :
    1 ≤ mAt p f cs P ∧ PrincipalMulN (toPoly (f.map (Jac.ratMod p))) 2 (f.length - 1) a b
      (fun q ↦ compM cs (κ q)) (mAt p f cs P) := by
  unfold pOKC at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hbase, hval⟩, hbr⟩, hend⟩ := h
  have hfac := fp_facts hbase hlen hodd
  set S := curveP hbase hlen hodd with hS
  have hn : S.n = 2 := rfl
  have hcop := curveP_cop hbase hlen hodd
  cases he : endOf p f cs P P.steps with
  | none => rw [he] at hend; cases hend
  | some e =>
    rw [he] at hend
    have hm : mAt p f cs P = e.1 := by unfold mAt; rw [he]
    obtain ⟨hU, -⟩ := fam_U cs P.base.rts a κ hκ hnd himg hinj 1
    have hU' : toPoly (UP p cs P.base.rts 1) = ∏ q, (X - Polynomial.C (a q)) ^ (compM cs (κ q)) := by
      rw [← hU]; simp
    have hres := MC.chain_pos (S := S) hn hcop rfl hval he hend a b (fun q ↦ compM cs (κ q)) hinj
      (fun q ↦ by rw [hb]; exact ((pBase_comp hbase (κ q) (hκ q)).2.2.2 _ (hmem q)).2.2.1) hbf hU'
      (fun q ↦ by rw [branch_eval hbr (hκ q) (hmem q), hb])
    rw [hm]
    have hd : S.p.natDegree = f.length - 1 := hfac.2.1
    rw [hd] at hres
    refine ⟨?_, hres⟩
    simp only [MC.endPos, Bool.and_eq_true, decide_eq_true_eq] at hend
    exact hend.1

/-- **The negative chain at one prime**: `t Γ̄` is not principal modulo `p`. -/
theorem neg_at {f : CPoly ℚ} {cs : List MComp} {P : CPrime} (h : pOKC p f cs P = true)
    (hlen : 1 < f.length) (hodd : (f.length - 1) % 2 = 1) {negSteps : List CStepN} {t : ℕ}
    {e : MC.Ent (ZMod p)} (he : endOf p f cs P negSteps = some e)
    (hneg : MC.endNeg (f.map (Jac.ratMod p)) t e = true) {r : ℕ} (a b : Fin r → ZMod p)
    (κ : Fin r → ℕ) (hκ : ∀ q, κ q < cs.length) (hnd : ∀ k < cs.length, (rzP p P.base.rts k).Nodup)
    (himg : ∀ k < cs.length, (Finset.univ.filter fun q ↦ κ q = k).image a =
      (rzP p P.base.rts k).toFinset)
    (hinj : Function.Injective a) (hmem : ∀ q, a q ∈ rzP p P.base.rts (κ q))
    (hb : ∀ q, b q = evalC (wP p cs (κ q)) (a q))
    (hbf : ∀ q, b q ^ 2 = (toPoly (f.map (Jac.ratMod p))).eval (a q)) :
    ¬ PrincipalMulN (toPoly (f.map (Jac.ratMod p))) 2 (f.length - 1) a b
      (fun q ↦ compM cs (κ q)) t := by
  unfold pOKC at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hbase, hval⟩, hbr⟩, -⟩ := h
  have hfac := fp_facts hbase hlen hodd
  set S := curveP hbase hlen hodd with hS
  have hn : S.n = 2 := rfl
  have hcop := curveP_cop hbase hlen hodd
  · obtain ⟨hU, -⟩ := fam_U cs P.base.rts a κ hκ hnd himg hinj 1
    have hU' : toPoly (UP p cs P.base.rts 1) = ∏ q, (X - Polynomial.C (a q)) ^ (compM cs (κ q)) := by
      rw [← hU]; simp
    have hres := MC.chain_neg (S := S) hn hcop rfl hval he hneg a b (fun q ↦ compM cs (κ q)) hinj
      (fun q ↦ by rw [hb]; exact ((pBase_comp hbase (κ q) (hκ q)).2.2.2 _ (hmem q)).2.2.1) hbf hU'
      (fun q ↦ by rw [branch_eval hbr (hκ q) (hmem q), hb])
    have hd : S.p.natDegree = f.length - 1 := hfac.2.1
    rw [hd] at hres
    exact hres

theorem negC_at {f : CPoly ℚ} {cs : List MComp} {Pp Pq : CPrime} {negSteps : List CStepN}
    [Fact Pp.base.p.Prime] (hneg : negC f cs Pp Pq negSteps = true)
    (h : pOKC Pp.base.p f cs Pp = true)
    (hlen : 1 < f.length) (hodd : (f.length - 1) % 2 = 1) {r : ℕ} (a b : Fin r → ZMod Pp.base.p)
    (κ : Fin r → ℕ) (hκ : ∀ q, κ q < cs.length)
    (hnd : ∀ k < cs.length, (rzP Pp.base.p Pp.base.rts k).Nodup)
    (himg : ∀ k < cs.length, (Finset.univ.filter fun q ↦ κ q = k).image a =
      (rzP Pp.base.p Pp.base.rts k).toFinset)
    (hinj : Function.Injective a) (hmem : ∀ q, a q ∈ rzP Pp.base.p Pp.base.rts (κ q))
    (hb : ∀ q, b q = evalC (wP Pp.base.p cs (κ q)) (a q))
    (hbf : ∀ q, b q ^ 2 = (toPoly (f.map (Jac.ratMod Pp.base.p))).eval (a q)) :
    ¬ PrincipalMulN (toPoly (f.map (Jac.ratMod Pp.base.p))) 2 (f.length - 1) a b
      (fun q ↦ compM cs (κ q)) (tC (mC f cs Pp) Pp.base.p (mC f cs Pq) Pq.base.p) := by
  unfold negC at hneg
  rw [dif_pos (Fact.out)] at hneg
  cases he : endOf Pp.base.p f cs Pp negSteps with
  | none => simp only [he] at hneg; cases hneg
  | some e =>
    simp only [he] at hneg
    exact neg_at h hlen hodd he hneg a b κ hκ hnd himg hinj hmem hb hbf

end AtPrime

section Main

set_option maxHeartbeats 16000000 in
/-- **No multiple of the divisor of the components is principal.** -/
theorem mumCheckC_sound {F : Type*} [Field F] [CharZero F] (f : CPoly ℚ) (cs : List MComp)
    (Pp Pq : CPrime) (negSteps : List CStepN) (h : mumCheckC f cs Pp Pq negSteps = true) {r : ℕ} (α : Fin r → F)
    (κ : Fin r → ℕ) (hκ : ∀ q, κ q < cs.length) (hα : Function.Injective α)
    (hu : ∀ q, aeval (α q) (toPoly (compU cs (κ q))) = 0)
    (hcard : ∀ k < cs.length,
      (Finset.univ.filter fun q ↦ κ q = k).card = (compU cs k).length - 1) :
    ∀ N, 1 ≤ N → ¬ PrincipalMulN ((toPoly f).map (algebraMap ℚ F)) 2 (f.length - 1) α
      (fun q ↦ aeval (α q) (toPoly (compW cs (κ q)))) (fun q ↦ compM cs (κ q)) N := by
  classical
  intro N hN hPN
  unfold mumCheckC at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsq, hlen⟩, hlc⟩, hodd⟩, hmumc⟩, hpq⟩, hokp⟩, hokq⟩, hneg⟩ := h
  have hpp : Pp.base.p.Prime := by
    unfold pOKC' at hokp; split_ifs at hokp with hp; exact hp
  have hqp : Pq.base.p.Prime := by
    unfold pOKC' at hokq; split_ifs at hokq with hq; exact hq
  have : Fact Pp.base.p.Prime := ⟨hpp⟩
  have : Fact Pq.base.p.Prime := ⟨hqp⟩
  have hokp' : pOKC Pp.base.p f cs Pp = true := by unfold pOKC' at hokp; rwa [dif_pos hpp] at hokp
  have hokq' : pOKC Pq.base.p f cs Pq = true := by unfold pOKC' at hokq; rwa [dif_pos hqp] at hokq
  have hbasep : pBase Pp.base.p f cs Pp.base = true := by
    unfold pOKC at hokp'; simp only [Bool.and_eq_true] at hokp'; exact hokp'.1.1.1
  have hbaseq : pBase Pq.base.p f cs Pq.base = true := by
    unfold pOKC at hokq'; simp only [Bool.and_eq_true] at hokq'; exact hokq'.1.1.1
  have hmCp : mC f cs Pp = mAt Pp.base.p f cs Pp := by unfold mC; rw [dif_pos hpp]
  have hmCq : mC f cs Pq = mAt Pq.base.p f cs Pq := by unfold mC; rw [dif_pos hqp]
  have hmum : ∀ k < cs.length, toPoly ((compU cs k).map fun a : ℤ ↦ (a : ℚ)) ∣
      toPoly (compW cs k) ^ 2 - toPoly f := fun k hk ↦ by
    have := dvd_of_rem (hmumc k hk)
    rwa [toPoly_sub, toPoly_mul, ← sq] at this
  -- the field of the points and its embeddings
  set K := IntermediateField.adjoin ℚ (Set.range α) with hK
  have hαK : ∀ q, α q ∈ K := fun q ↦ IntermediateField.subset_adjoin ℚ _ ⟨q, rfl⟩
  set αK : Fin r → K := fun q ↦ ⟨α q, hαK q⟩ with hαKdef
  have hαKinj : Function.Injective αK := fun q q' he ↦ hα (congrArg Subtype.val he)
  have huK : ∀ q, aeval (αK q) (toPoly (compU cs (κ q))) = 0 := fun q ↦ by
    apply (K.val : K →+* F).injective
    rw [map_aevalZ, map_zero]
    exact hu q
  have hemb : ∀ (P : MPrime) [Fact P.p.Prime], pBase P.p f cs P = true →
      Nonempty (K →ₐ[ℚ] ℚ_[P.p]) := by
    intro P _ hok
    refine IntermediateField.nonempty_algHom_adjoin_of_splits ?_
    rintro s ⟨q, rfl⟩
    have hk := hκ q
    obtain ⟨hlc', -⟩ := pBase_comp hok (κ q) hk
    set uQ := toPoly ((compU cs (κ q)).map fun a : ℤ ↦ (a : ℚ)) with huQ
    have huQ0 : uQ ≠ 0 := by
      intro h0
      apply hlc'
      have : ((compU cs (κ q)).getD ((compU cs (κ q)).length - 1) 0 : ℤ) = 0 := by
        have h1 := congrArg (fun P : ℚ[X] ↦ P.coeff ((compU cs (κ q)).length - 1)) h0
        simp only [huQ, toPoly_castQ, coeff_map, coeff_zero, coeff_toPoly] at h1
        simpa using h1
      rw [this, Int.cast_zero]
    have hroot : aeval (α q) uQ = 0 := by rw [huQ, aeval_castQ]; exact hu q
    refine ⟨IsAlgebraic.isIntegral ⟨uQ, huQ0, hroot⟩, ?_⟩
    have hsp := pBase_split hok (κ q) hk
    have e : uQ.map (algebraMap ℚ ℚ_[P.p]) = (toPoly (compU cs (κ q))).map (algebraMap ℤ ℚ_[P.p]) := by
      rw [huQ, toPoly_castQ, Polynomial.map_map]
      congr 1
    exact Splits.of_dvd (by rw [e]; exact hsp)
      ((Polynomial.map_ne_zero_iff (algebraMap ℚ ℚ_[P.p]).injective).mpr huQ0)
      (Polynomial.map_dvd _ (minpoly.dvd ℚ (α q) hroot))
  obtain ⟨φp'⟩ := hemb Pp.base hbasep
  obtain ⟨φq'⟩ := hemb Pq.base hbaseq
  set φp : K →+* ℚ_[Pp.base.p] := φp'.toRingHom with hφp
  set φq : K →+* ℚ_[Pq.base.p] := φq'.toRingHom with hφq
  set βK : Fin r → K := fun q ↦ aeval (αK q) (toPoly (compW cs (κ q))) with hβK
  set fK : K[X] := toPoly (liftK (K := K) f) with hfK
  set mu : Fin r → ℕ := fun q ↦ compM cs (κ q) with hmu
  obtain ⟨Dp, hDpf, hDpβ, hDpinj, hDpnd, hDpimg⟩ : ∃ D : SupGoodData Pp.base.p φp fK 2 αK βK,
      D.f.map PadicInt.toZMod = toPoly (f.map (Jac.ratMod Pp.base.p)) ∧
      (∀ q, PadicInt.toZMod (D.β q) = evalC (wP Pp.base.p cs (κ q)) (PadicInt.toZMod (D.α q))) ∧
      (Function.Injective fun q ↦ PadicInt.toZMod (D.α q)) ∧
      (∀ k < cs.length, (rzP Pp.base.p Pp.base.rts k).Nodup) ∧
      (∀ k < cs.length, (Finset.univ.filter fun q ↦ κ q = k).image
        (fun q ↦ PadicInt.toZMod (D.α q)) = (rzP Pp.base.p Pp.base.rts k).toFinset) :=
    pBase_facts f cs Pp.base hbasep hlen hmum φp αK κ hκ hαKinj huK hcard
  obtain ⟨Dq, hDqf, hDqβ, hDqinj, hDqnd, hDqimg⟩ : ∃ D : SupGoodData Pq.base.p φq fK 2 αK βK,
      D.f.map PadicInt.toZMod = toPoly (f.map (Jac.ratMod Pq.base.p)) ∧
      (∀ q, PadicInt.toZMod (D.β q) = evalC (wP Pq.base.p cs (κ q)) (PadicInt.toZMod (D.α q))) ∧
      (Function.Injective fun q ↦ PadicInt.toZMod (D.α q)) ∧
      (∀ k < cs.length, (rzP Pq.base.p Pq.base.rts k).Nodup) ∧
      (∀ k < cs.length, (Finset.univ.filter fun q ↦ κ q = k).image
        (fun q ↦ PadicInt.toZMod (D.α q)) = (rzP Pq.base.p Pq.base.rts k).toFinset) :=
    pBase_facts f cs Pq.base hbaseq hlen hmum φq αK κ hκ hαKinj huK hcard
  have hfKmap : fK = (toPoly f).map (algebraMap ℚ K) := toPoly_liftK f
  have hdeg : fK.natDegree = f.length - 1 := by
    rw [hfKmap, natDegree_map]; exact natDegree_of_last hlc
  have hsqK : Squarefree fK := by
    rw [hfKmap]
    exact ((PerfectField.separable_iff_squarefree.mpr (squarefreeCheck_sound hsq)).map).squarefree
  have hd : 0 < fK.natDegree := by rw [hdeg]; omega
  have hcop : Nat.Coprime 2 fK.natDegree := by
    rw [hdeg, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hodd
  have hβ0 : ∀ q, βK q ≠ 0 := fun q h0 ↦ by
    have := Dp.hβmap q
    rw [h0, map_zero] at this
    exact (Dp.hβu q).ne_zero
      ((IsFractionRing.injective ℤ_[Pp.base.p] ℚ_[Pp.base.p]) (by rw [← this, map_zero]))
  have hβf : ∀ q, βK q ^ 2 = fK.eval (αK q) := fun q ↦ by
    rw [hfKmap, eval_map, ← aeval_def]
    obtain ⟨G, hG⟩ := hmum (κ q) (hκ q)
    have := congrArg (aeval (αK q)) hG
    rw [map_sub, map_pow, map_mul, aeval_castQ, huK q, zero_mul, sub_eq_zero] at this
    exact this
  have hΓK : ∀ q, ((2 : ℕ) : K) * βK q ^ (2 - 1) ≠ 0 ∧ βK q ^ 2 = fK.eval (αK q) := fun q ↦
    ⟨by simp [hβ0 q], hβf q⟩
  have hP : Function.Injective fun q ↦ (αK q, βK q) := fun q q' he ↦
    hαKinj (congrArg Prod.fst he)
  have hnK : ((2 : ℕ) : K) ≠ 0 := by norm_num
  -- descend to `K`
  have hPK : PrincipalMulN fK 2 fK.natDegree αK βK mu N := by
    rw [hdeg]
    refine principalMulN_descend (K.val : K →+* F) fK (by norm_num) _ αK βK mu hΓK N ?_
    have e1 : fK.map (K.val : K →+* F) = (toPoly f).map (algebraMap ℚ F) := by
      rw [hfKmap, Polynomial.map_map]
      congr 1
    have e2 : (fun q ↦ (K.val : K →+* F) (βK q)) =
        fun q ↦ aeval (α q) (toPoly (compW cs (κ q))) := funext fun q ↦ by
      rw [hβK]; simp only; rw [map_aevalQ]; rfl
    rw [e1, e2]
    exact hPN
  -- the reduced families
  set ap : Fin r → ZMod Pp.base.p := fun q ↦ PadicInt.toZMod (Dp.α q) with hap
  set bp : Fin r → ZMod Pp.base.p := fun q ↦ PadicInt.toZMod (Dp.β q) with hbp
  set aq : Fin r → ZMod Pq.base.p := fun q ↦ PadicInt.toZMod (Dq.α q) with haq
  set bq : Fin r → ZMod Pq.base.p := fun q ↦ PadicInt.toZMod (Dq.β q) with hbq
  have hmemp : ∀ q, ap q ∈ rzP Pp.base.p Pp.base.rts (κ q) := fun q ↦ by
    have : PadicInt.toZMod (Dp.α q) ∈ (Finset.univ.filter fun q' ↦ κ q' = κ q).image
        (fun q ↦ PadicInt.toZMod (Dp.α q)) := Finset.mem_image_of_mem _ (by simp)
    rw [hDpimg (κ q) (hκ q), List.mem_toFinset] at this
    exact this
  have hmemq : ∀ q, aq q ∈ rzP Pq.base.p Pq.base.rts (κ q) := fun q ↦ by
    have : PadicInt.toZMod (Dq.α q) ∈ (Finset.univ.filter fun q' ↦ κ q' = κ q).image
        (fun q ↦ PadicInt.toZMod (Dq.α q)) := Finset.mem_image_of_mem _ (by simp)
    rw [hDqimg (κ q) (hκ q), List.mem_toFinset] at this
    exact this
  obtain ⟨hp2, -⟩ := pBase_base hbasep
  have hbfp : ∀ q, bp q ^ 2 = (toPoly (f.map (Jac.ratMod Pp.base.p))).eval (ap q) := fun q ↦ by
    simp only [hbp, hap]
    rw [← hDpf, eval_map, eval₂_at_apply, ← map_pow, Dp.hβf q]
  have hbfq : ∀ q, bq q ^ 2 = (toPoly (f.map (Jac.ratMod Pq.base.p))).eval (aq q) := fun q ↦ by
    simp only [hbq, haq]
    rw [← hDqf, eval_map, eval₂_at_apply, ← map_pow, Dq.hβf q]
  obtain ⟨hm1p, hmp⟩ := pos_at hokp' hlen hodd ap bp κ hκ hDpnd hDpimg hDpinj hmemp
    (fun q ↦ hDpβ q) hbfp
  obtain ⟨hm1q, hmq⟩ := pos_at hokq' hlen hodd aq bq κ hκ hDqnd hDqimg hDqinj hmemq
    (fun q ↦ hDqβ q) hbfq
  have hmp' := zmod_to_res Dp.f _ hDpf Dp.α Dp.β mu _ _ hmp
  have hmq' := zmod_to_res Dq.f _ hDqf Dq.α Dq.β mu _ _ hmq
  rw [← hdeg] at hmp' hmq'
  have h1 := principal_at_prime_N φp fK (by norm_num) hsqK hd hcop αK βK mu hΓK Dp _ hmp' hN hPK
  have h2 := principal_at_prime_N φq fK (by norm_num) hsqK hd hcop αK βK mu hΓK Dq _ hmq' hN hPK
  have hg := PrincipalMulN.gcd fK (by norm_num) hsqK hd hcop hnK αK βK mu hP hβ0 hβf h1 h2
  have hmain : PrincipalMulN fK 2 fK.natDegree αK βK mu (tC (mC f cs Pp) Pp.base.p (mC f cs Pq) Pq.base.p) :=
    PrincipalMulN.of_dvd fK (by norm_num) hsqK hd hcop hnK αK βK mu hP hβ0 hβf
      (by rw [hmCp, hmCq]; exact gcd_dvd_gcd_log hpp hqp hpq (by omega) (by omega) _ _) hg
  -- its reduction modulo `p` is principal: the negative test forbids it
  have hred := hmain.map φp
  have e1 : (fun q ↦ φp (αK q)) = fun q ↦ algebraMap ℤ_[Pp.base.p] ℚ_[Pp.base.p] (Dp.α q) :=
    funext Dp.hαmap
  have e2 : (fun q ↦ φp (βK q)) = fun q ↦ algebraMap ℤ_[Pp.base.p] ℚ_[Pp.base.p] (Dp.β q) :=
    funext Dp.hβmap
  rw [Dp.hfmap, e1, e2] at hred
  have hres := MR.principal_reduce Dp.f (by norm_num) Dp.hnu Dp.α Dp.β mu Dp.hβu Dp.hβf hred
  have hz := res_to_zmod Dp.f _ hDpf Dp.α Dp.β mu _ _ hres
  exact negC_at hneg hokp' hlen hodd ap bp κ hκ hDpnd hDpimg hDpinj hmemp (fun q ↦ hDpβ q)
    hbfp (by rw [hdeg] at hz; exact hz)

end Main

/-! ### Either certificate -/

/-- a109's certificate (`posTest`, `negTest`) or a chain certificate. -/
inductive MCert where
  | old (Pp Pq : MPrime) (Vt : List ℕ)
  | chain (Pp Pq : CPrime) (negSteps : List CStepN)
  deriving Inhabited

/-- **The check of either certificate.** -/
def mumAny (f : CPoly ℚ) (cs : List MComp) : MCert → Bool
  | .old Pp Pq Vt => mumCheck f cs Pp Pq Vt
  | .chain Pp Pq ns => mumCheckC f cs Pp Pq ns

/-- **Soundness of either certificate** (the statement of `mumCheck_sound`). -/
theorem mumAny_sound {F : Type*} [Field F] [CharZero F] (f : CPoly ℚ) (cs : List MComp)
    (c : MCert) (h : mumAny f cs c = true) {r : ℕ} (α : Fin r → F)
    (κ : Fin r → ℕ) (hκ : ∀ q, κ q < cs.length) (hα : Function.Injective α)
    (hu : ∀ q, aeval (α q) (toPoly (compU cs (κ q))) = 0)
    (hcard : ∀ k < cs.length,
      (Finset.univ.filter fun q ↦ κ q = k).card = (compU cs k).length - 1) :
    ∀ N, 1 ≤ N → ¬ PrincipalMulN ((toPoly f).map (algebraMap ℚ F)) 2 (f.length - 1) α
      (fun q ↦ aeval (α q) (toPoly (compW cs (κ q)))) (fun q ↦ compM cs (κ q)) N := by
  cases c with
  | old Pp Pq Vt => exact mumCheck_sound f cs Pp Pq Vt h α κ hκ hα hu hcard
  | chain Pp Pq ns => exact mumCheckC_sound f cs Pp Pq ns h α κ hκ hα hu hcard

end Sup.MO
