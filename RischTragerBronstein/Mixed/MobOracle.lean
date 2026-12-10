import RischTragerBronstein.Mixed.MumChainSound
import RischTragerBronstein.Mixed.MobBase

/-!
# The Mumford oracle on the quintic model of a sextic, at a `p`-adic root (a118)

a109/a111's oracle (`mumCheckC_sound`) needs a curve of odd degree over `ℚ`. A sextic `f` without
a rational root has none; but at a prime `p` where an irreducible factor `g` of `f` has a simple
root `r`, its Hensel lift `θ_p` is a root of `f` in `ℚ_p`, and the quintic model
`mobC f θ` reduces to `mobC f̄ r` over `𝔽_p`, with the points `(α, w(α))` sent to
`(1/(α − θ), w(α)/(α − θ)³)`. Over the field `K = ℚ(θ)(α)` (`θ` a root of `g` in any field of
characteristic `0`), both primes embed `K` into `ℚ_p` (`θ ↦ θ_p`, then the components split), and
a111's argument runs on the model over `K` (odd degree) unchanged.

* `MobPrime`, `pBaseM`, `pOKCM`, `mobCheckC` (the checks);
* `coeff_model_lift`: the coefficients of the model over `K` are `p`-integral under `φ`, with
  reduction the model of `f̄` at `r`;
* `embed_theta`: `K` embeds in `ℚ_p` with `θ ↦ θ_p`;
* `pBaseM_facts` (the good-reduction data via `supCheckR_spec`), `posM_at`, `negM_at`;
* **`mobCheckC_sound`**: no multiple of the divisor of the components on the model is principal.
-/

open Polynomial CPoly CPoly.Kron EllQuad

namespace Sup.MO

/-- The data at one prime for the model: a109's base data (the roots of each component modulo `p`,
base points and non-speciality *on the model*), the root `r` of `ḡ`, the branch `V₀` on the model
and the chain for the order. -/
structure MobPrime where
  base : MPrime
  r : ℕ
  V0 : List ℕ
  steps : List CStepN
  deriving Inhabited

section ModP

variable (p : ℕ) [Fact p.Prime]

/-- The model modulo `p` at the root `r`. -/
def fmP (f : CPoly ℚ) (r : ℕ) : CPoly (ZMod p) := mobC (f.map (Jac.ratMod p)) (r : ZMod p)

/-- The abscissae on the model: `1/(x − r)`. -/
def rzM (rts : List (List ℕ)) (r : ℕ) (k : ℕ) : List (ZMod p) :=
  (rzP p rts k).map fun x ↦ (x - (r : ZMod p))⁻¹

/-- `U = ∏ (t − 1/(x − r))^{e mₖ}`. -/
def UPM (cs : List MComp) (rts : List (List ℕ)) (r e : ℕ) : CPoly (ZMod p) :=
  umod cs.length (rzM p rts r) (fun k ↦ e * compM cs k)

/-- `V(1/(x − r)) = wₖ(x)/(x − r)³`. -/
def branchOKM (cs : List MComp) (rts : List (List ℕ)) (r : ℕ) (V : CPoly (ZMod p)) : Bool :=
  (List.range cs.length).all fun k ↦ (rzP p rts k).all fun x ↦
    evalC V (x - (r : ZMod p))⁻¹ == evalC (wP p cs k) x * ((x - (r : ZMod p))⁻¹) ^ 3

/-- The checks at one prime (the model of degree `5`, base points on it). -/
def pBaseM (f : CPoly ℚ) (gZ : List ℤ) (cs : List MComp) (P : MPrime) (r : ℕ) : Bool :=
  let fp : CPoly (ZMod p) := f.map (Jac.ratMod p)
  let rr : ZMod p := (r : ZMod p)
  let fm := mobC fp rr
  let xs := castN p P.xs
  let ys := castN p P.ys
  let ζ0 : ZMod p := (P.z0 : ZMod p)
  let lam := P.lam.map (castN p)
  let g := P.xs.length
  p != 2 && Jac.pIntL p f && decide (f.length = 7) && decide (Jac.ratMod p (f.getD 6 0) ≠ 0) &&
    decide (evalC fp rr = 0) && decide (evalC (Jac.castL p gZ) rr = 0) &&
    decide (evalC (CPoly.deriv (Jac.castL p gZ)) rr ≠ 0) &&
    decide (fm.length = 6) && decide (fm.getD 5 0 ≠ 0) && squarefreeCheck fm &&
    decide (4 ≤ 2 * g) && decide (ζ0 ^ 2 = 1) && decide (ζ0 ≠ 1) &&
    decide (P.ys.length = g) &&
    (List.range g).all (fun i ↦ decide (ys.getD i 0 ^ 2 = evalC fm (xs.getD i 0) ∧
      ys.getD i 0 ≠ 0)) &&
    decide xs.Nodup && nsCheckZ p 5 2 g xs ys ζ0 lam &&
    (List.range cs.length).all (fun k ↦
      decide ((((compU cs k).getD ((compU cs k).length - 1) 0 : ℤ) : ZMod p) ≠ 0) &&
      decide ((P.rts.getD k []).length + 1 = (compU cs k).length) && Jac.pIntL p (compW cs k) &&
      (rzP p P.rts k).all (fun x ↦ evalC (uP p cs k) x == 0 &&
        evalC (CPoly.deriv (uP p cs k)) x != 0 && evalC (wP p cs k) x != 0 && x != rr &&
        !(xs.contains (x - rr)⁻¹))) &&
    decide (((List.range cs.length).flatMap (rzP p P.rts)).Nodup)

/-- The last entry of a chain on the model. -/
def endOfM (f : CPoly ℚ) (cs : List MComp) (P : MobPrime) (steps : List CStepN) :
    Option (MC.Ent (ZMod p)) :=
  MC.chainEnd (fmP p f P.r) (UPM p cs P.base.rts P.r 1) (castN p P.V0)
    (steps.map (CStepN.cast p))

/-- **The checks at one prime** on the model. -/
def pOKCM (f : CPoly ℚ) (gZ : List ℤ) (cs : List MComp) (P : MobPrime) : Bool :=
  pBaseM p f gZ cs P.base P.r && MC.validC (fmP p f P.r) (UPM p cs P.base.rts P.r 1) (castN p P.V0) &&
    branchOKM p cs P.base.rts P.r (castN p P.V0) &&
    match endOfM p f cs P P.steps with
    | some e => MC.endPos e
    | none => false

/-- The multiple certified at the prime. -/
def mAtM (f : CPoly ℚ) (cs : List MComp) (P : MobPrime) : ℕ :=
  match endOfM p f cs P P.steps with
  | some e => e.1
  | none => 0

end ModP

def pOKCM' (f : CPoly ℚ) (gZ : List ℤ) (cs : List MComp) (P : MobPrime) : Bool :=
  if hp : P.base.p.Prime then
    haveI : Fact P.base.p.Prime := ⟨hp⟩
    pOKCM P.base.p f gZ cs P
  else false

def mCM (f : CPoly ℚ) (cs : List MComp) (P : MobPrime) : ℕ :=
  if hp : P.base.p.Prime then
    haveI : Fact P.base.p.Prime := ⟨hp⟩
    mAtM P.base.p f cs P
  else 0

/-- The negative test at the first prime, on the model. -/
def negCM (f : CPoly ℚ) (cs : List MComp) (Pp Pq : MobPrime) (negSteps : List CStepN) : Bool :=
  if hp : Pp.base.p.Prime then
    haveI : Fact Pp.base.p.Prime := ⟨hp⟩
    match endOfM Pp.base.p f cs Pp negSteps with
    | some e => MC.endNeg (fmP Pp.base.p f Pp.r)
        (tC (mCM f cs Pp) Pp.base.p (mCM f cs Pq) Pq.base.p) e
    | none => false
  else false

/-- **The check** on the model: `f` squarefree of degree `6`, `g` irreducible dividing `f`, the
Mumford conditions over `ℚ`, two distinct primes with their checks, the negative test. -/
def mobCheckC (f : CPoly ℚ) (gZ : List ℤ) (cs : List MComp) (Pp Pq : MobPrime)
    (negSteps : List CStepN) : Bool :=
  squarefreeCheck f && decide (f.length = 7) && decide (f.getD 6 0 ≠ 0) &&
    Kron.irredQ (gZ.map fun a : ℤ ↦ (a : ℚ)) &&
    isZero (divMod f (gZ.map fun a : ℤ ↦ (a : ℚ))).2 &&
    (List.range cs.length).all (fun k ↦ isZero (divMod (sub (mul (compW cs k) (compW cs k)) f)
      ((compU cs k).map fun a : ℤ ↦ (a : ℚ))).2) &&
    decide (Pp.base.p ≠ Pq.base.p) && pOKCM' f gZ cs Pp && pOKCM' f gZ cs Pq &&
    negCM f cs Pp Pq negSteps

section FactsM

variable {p : ℕ} [hp : Fact p.Prime]

lemma pBaseM_comp {f : CPoly ℚ} {gZ : List ℤ} {cs : List MComp} {P : MPrime} {r : ℕ}
    (h : pBaseM p f gZ cs P r = true) (k : ℕ) (hk : k < cs.length) :
    ((((compU cs k).getD ((compU cs k).length - 1) 0 : ℤ) : ZMod p) ≠ 0) ∧
      (P.rts.getD k []).length + 1 = (compU cs k).length ∧ Jac.pIntL p (compW cs k) = true ∧
      ∀ x ∈ rzP p P.rts k, evalC (uP p cs k) x = 0 ∧ evalC (CPoly.deriv (uP p cs k)) x ≠ 0 ∧
        evalC (wP p cs k) x ≠ 0 ∧ x ≠ (r : ZMod p) ∧ (x - (r : ZMod p))⁻¹ ∉ castN p P.xs := by
  unfold pBaseM at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have h12 := h.1.2 k hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq, Bool.not_eq_true'] at h12
  obtain ⟨⟨⟨hlc, hlen⟩, hint⟩, hr⟩ := h12
  refine ⟨hlc, hlen, hint, fun x hx ↦ ?_⟩
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hr x hx
  refine ⟨h1, h2, h3, h4, fun hm ↦ ?_⟩
  rw [List.contains_iff_mem.mpr hm] at h5
  cases h5

lemma pBaseM_nodup {f : CPoly ℚ} {gZ : List ℤ} {cs : List MComp} {P : MPrime} {r : ℕ}
    (h : pBaseM p f gZ cs P r = true) : ((List.range cs.length).flatMap (rzP p P.rts)).Nodup := by
  unfold pBaseM at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

lemma pBaseM_base {f : CPoly ℚ} {gZ : List ℤ} {cs : List MComp} {P : MPrime} {r : ℕ}
    (h : pBaseM p f gZ cs P r = true) :
    p ≠ 2 ∧ Jac.pIntL p f = true ∧ f.length = 7 ∧ Jac.ratMod p (f.getD 6 0) ≠ 0 ∧
      evalC (f.map (Jac.ratMod p)) (r : ZMod p) = 0 ∧ evalC (Jac.castL p gZ) (r : ZMod p) = 0 ∧
      evalC (CPoly.deriv (Jac.castL p gZ)) (r : ZMod p) ≠ 0 ∧
      (fmP p f r).length = 6 ∧ (fmP p f r).getD 5 0 ≠ 0 ∧ squarefreeCheck (fmP p f r) = true ∧
      4 ≤ 2 * P.xs.length ∧ (P.z0 : ZMod p) ^ 2 = 1 ∧ (P.z0 : ZMod p) ≠ 1 ∧
      P.ys.length = P.xs.length ∧
      (∀ i < P.xs.length, (castN p P.ys).getD i 0 ^ 2 =
        evalC (fmP p f r) ((castN p P.xs).getD i 0) ∧ (castN p P.ys).getD i 0 ≠ 0) ∧
      (castN p P.xs).Nodup ∧
      nsCheckZ p 5 2 P.xs.length (castN p P.xs) (castN p P.ys) (P.z0 : ZMod p)
        (P.lam.map (castN p)) = true := by
  unfold pBaseM at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩, h17⟩, -⟩, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, fun i hi ↦ h15 i hi, h16,
    h17⟩

/-- Every component splits over `ℚ_p`. -/
lemma pBaseM_split {f : CPoly ℚ} {gZ : List ℤ} {cs : List MComp} {P : MPrime} {r : ℕ}
    (h : pBaseM p f gZ cs P r = true) (k : ℕ) (hk : k < cs.length) :
    ((toPoly (compU cs k)).map (algebraMap ℤ ℚ_[p])).Splits := by
  obtain ⟨hlc, hlen, -, hr⟩ := pBaseM_comp h k hk
  have hnd := (List.nodup_flatMap.mp (pBaseM_nodup h)).1 k (List.mem_range.mpr hk)
  exact (comp_lifts (compU cs k) (P.rts.getD k []) hlc hlen hnd
    (fun x hx' ↦ ⟨(hr _ (List.mem_map_of_mem hx')).1, (hr _ (List.mem_map_of_mem hx')).2.1⟩)).2.2

/-- The integral model of a `p`-integral `f`. -/
lemma exists_fZ (f : CPoly ℚ) (h : Jac.pIntL p f = true) :
    ∃ fZ : ℤ_[p][X], fZ.map (algebraMap ℤ_[p] ℚ_[p]) = (toPoly f).map (algebraMap ℚ ℚ_[p]) ∧
      fZ.map PadicInt.toZMod = toPoly (f.map (Jac.ratMod p)) := by
  classical
  have hpint : ∀ a ∈ f, a.den % p ≠ 0 := by simpa [Jac.pIntL] using h
  set Lf : ℚ → ℤ_[p] := fun c ↦ if hc : c.den % p ≠ 0 then Classical.choose (Jac.exists_lift_rat hc)
    else 0 with hLf
  have hL : ∀ c, c.den % p ≠ 0 → ((Lf c : ℤ_[p]) : ℚ_[p]) = c ∧ PadicInt.toZMod (Lf c) = Jac.ratMod p c :=
    fun c hc ↦ by simp only [hLf, dif_pos hc]; exact Classical.choose_spec (Jac.exists_lift_rat hc)
  have hL0 : Lf 0 = 0 := by
    have h0 := (hL 0 (by simp [Nat.mod_eq_of_lt hp.out.one_lt])).1
    exact (IsFractionRing.injective ℤ_[p] ℚ_[p]) (by rw [map_zero]; exact h0)
  refine ⟨toPoly (f.map Lf), ?_, ?_⟩
  · ext k
    rw [coeff_map, coeff_map, coeff_toPoly, coeff_toPoly]
    by_cases hk : k < f.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
        List.getD_eq_getElem _ _ hk]
      exact ((hL _ (hpint _ (List.getElem_mem hk))).1).trans (by simp)
    · rw [List.getD_eq_default _ _ (by simpa using hk), List.getD_eq_default _ _ (by omega)]
      simp
  · ext k
    rw [coeff_map, coeff_toPoly, coeff_toPoly]
    by_cases hk : k < f.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
        List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
      exact (hL _ (hpint _ (List.getElem_mem hk))).2
    · rw [List.getD_eq_default _ _ (by simpa using hk), List.getD_eq_default _ _ (by simpa using hk)]
      simp

end FactsM

section Coeffs

variable {K L : Type*} [Field K] [DecidableEq K] [CharZero K] [Field L] [DecidableEq L] [CharZero L]

lemma model_coeff_K (f : CPoly ℚ) (hf6 : (toPoly f).natDegree = 6) (e : K)
    (he : aeval e (toPoly f) = 0) {j : ℕ} (hj : j < 6) :
    (toPoly (mobC (liftK f) e)).coeff j =
      (((toPoly f).map (algebraMap ℚ K)).comp (X + Polynomial.C e)).coeff (6 - j) := by
  rw [mobC_coeff (liftK f) e (d := 6) (by rw [toPoly_liftK, natDegree_map]; exact hf6)
    (by norm_num) (by rw [toPoly_liftK, eval_map, ← aeval_def]; exact he) hj, toPoly_liftK]

omit [DecidableEq K] [DecidableEq L] in
lemma comp_shift_map (φ : K →+* L) (q : ℚ[X]) (e : K) :
    ((q.map (algebraMap ℚ K)).comp (X + Polynomial.C e)).map φ =
      (q.map (algebraMap ℚ L)).comp (X + Polynomial.C (φ e)) := by
  rw [Polynomial.map_comp, Polynomial.map_map, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, show φ.comp (algebraMap ℚ K) = algebraMap ℚ L from RingHom.ext_rat _ _]

lemma natDegree_model (f : CPoly ℚ) (hf6 : (toPoly f).natDegree = 6) (e : K)
    (he : aeval e (toPoly f) = 0) : (toPoly (mobC (liftK f) e)).natDegree ≤ 5 := by
  have := natDegree_toPoly_le' (mobC (liftK f) e)
  rw [mobC_length (liftK f) e (d := 6) (by rw [toPoly_liftK, natDegree_map]; exact hf6)
    (by norm_num) (by rw [toPoly_liftK, eval_map, ← aeval_def]; exact he)] at this
  omega

/-- The model commutes with field embeddings. -/
lemma model_map (f : CPoly ℚ) (hf6 : (toPoly f).natDegree = 6) (φ : K →+* L) (e : K)
    (he : aeval e (toPoly f) = 0) :
    (toPoly (mobC (liftK f) e)).map φ = toPoly (mobC (liftK f) (φ e)) := by
  have he' : aeval (φ e) (toPoly f) = 0 := by
    rw [← map_aevalQ, he, map_zero]
  ext j
  rw [coeff_map]
  by_cases hj : j < 6
  · rw [model_coeff_K f hf6 e he hj, model_coeff_K f hf6 (φ e) he' hj, ← coeff_map,
      comp_shift_map]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_model f hf6 e he) (by omega)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_model f hf6 (φ e) he')
        (by omega)), map_zero]

end Coeffs

section Lift

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-- **The coefficients of the model are `p`-integral**, with reduction the model of `f̄` at `r`. -/
lemma model_coeff_lift (f : CPoly ℚ) (hf6 : (toPoly f).natDegree = 6) (fZ : ℤ_[p][X])
    (hfZ : fZ.map (algebraMap ℤ_[p] ℚ_[p]) = (toPoly f).map (algebraMap ℚ ℚ_[p]))
    (r : ℕ) (hfZr : fZ.map PadicInt.toZMod = toPoly (f.map (Jac.ratMod p)))
    (hfp6 : (toPoly (f.map (Jac.ratMod p))).natDegree = 6)
    (hfpr : (toPoly (f.map (Jac.ratMod p))).eval (r : ZMod p) = 0)
    (φ : K →+* ℚ_[p]) (θK : K) (hθK : aeval θK (toPoly f) = 0) (θp : ℤ_[p])
    (hφθ : φ θK = θp) (hθr : PadicInt.toZMod θp = r) {j : ℕ} (hj : j < 6) :
    φ ((toPoly (mobC (liftK f) θK)).coeff j) = ((fZ.comp (X + Polynomial.C θp)).coeff (6 - j) : ℤ_[p]) ∧
      PadicInt.toZMod ((fZ.comp (X + Polynomial.C θp)).coeff (6 - j)) =
        (toPoly (fmP p f r)).coeff j := by
  constructor
  · rw [model_coeff_K f hf6 θK hθK hj, ← coeff_map, comp_shift_map, hφθ, ← hfZ]
    rw [show ((fZ.map (algebraMap ℤ_[p] ℚ_[p])).comp (X + Polynomial.C (θp : ℚ_[p]))) =
      (fZ.comp (X + Polynomial.C θp)).map (algebraMap ℤ_[p] ℚ_[p]) by
        rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]; rfl,
      coeff_map]
    rfl
  · rw [fmP, mobC_coeff' _ _ hfp6 (by norm_num) hj, ← coeff_map, Polynomial.map_comp,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, hθr, hfZr]

end Lift

section GoodM

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option maxHeartbeats 16000000 in
/-- **The good-reduction data of the model at a prime that passes `pBaseM`.** -/
theorem pBaseM_facts (f : CPoly ℚ) (gZ : List ℤ) (cs : List MComp) (P : MPrime) (r : ℕ)
    (h : pBaseM p f gZ cs P r = true) (hf6 : (toPoly f).natDegree = 6)
    (hmum : ∀ k < cs.length, toPoly ((compU cs k).map fun a : ℤ ↦ (a : ℚ)) ∣
      toPoly (compW cs k) ^ 2 - toPoly f)
    (φ : K →+* ℚ_[p]) (θK : K) (hθK : aeval θK (toPoly f) = 0) (θp : ℤ_[p]) (hφθ : φ θK = θp)
    (hθr : PadicInt.toZMod θp = r) {s : ℕ} (αK : Fin s → K) (κ' : Fin s → ℕ)
    (hκ : ∀ q, κ' q < cs.length) (hα : Function.Injective αK)
    (hu : ∀ q, aeval (αK q) (toPoly (compU cs (κ' q))) = 0)
    (hcard : ∀ k < cs.length,
      (Finset.univ.filter fun q ↦ κ' q = k).card = (compU cs k).length - 1) :
    ∃ (D : SupGoodData p φ (toPoly (mobC (liftK f) θK)) 2 (fun q ↦ (αK q - θK)⁻¹)
        (fun q ↦ aeval (αK q) (toPoly (compW cs (κ' q))) * ((αK q - θK)⁻¹) ^ 3))
        (xr : Fin s → ZMod p),
      D.f.map PadicInt.toZMod = toPoly (fmP p f r) ∧
      (∀ q, xr q ∈ rzP p P.rts (κ' q)) ∧
      (∀ q, PadicInt.toZMod (D.α q) = (xr q - (r : ZMod p))⁻¹) ∧
      (∀ q, PadicInt.toZMod (D.β q) =
        evalC (wP p cs (κ' q)) (xr q) * ((xr q - (r : ZMod p))⁻¹) ^ 3) ∧
      Function.Injective xr ∧ (∀ k < cs.length, (rzP p P.rts k).Nodup) ∧
      (∀ k < cs.length, (Finset.univ.filter fun q ↦ κ' q = k).image xr =
        (rzP p P.rts k).toFinset) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
    pBaseM_base h
  have hnodup := List.nodup_flatMap.mp (pBaseM_nodup h)
  have hnd : ∀ k < cs.length, (rzP p P.rts k).Nodup := fun k hk ↦
    hnodup.1 k (List.mem_range.mpr hk)
  have hlifts := fun k (hk : k < cs.length) ↦
    comp_lifts (compU cs k) (P.rts.getD k []) (pBaseM_comp h k hk).1 (pBaseM_comp h k hk).2.1
      (hnd k hk) (fun x hx' ↦ ⟨((pBaseM_comp h k hk).2.2.2 _ (List.mem_map_of_mem hx')).1,
        ((pBaseM_comp h k hk).2.2.2 _ (List.mem_map_of_mem hx')).2.1⟩)
  -- the lifts of the abscissae
  have hroot : ∀ q, aeval (φ (αK q)) (toPoly (compU cs (κ' q))) = 0 := fun q ↦ by
    rw [← map_aevalZ, hu q, map_zero]
  have hz : ∀ q, ∃ z : ℤ_[p], φ (αK q) = z ∧ PadicInt.toZMod z ∈ rzP p P.rts (κ' q) :=
    fun q ↦ (hlifts (κ' q) (hκ q)).1 _ (hroot q)
  choose z hzφ hzr using hz
  have hzroot : ∀ q, aeval ((z q : ℤ_[p]) : ℚ_[p]) (toPoly (compU cs (κ' q))) = 0 := fun q ↦ by
    rw [← hzφ]; exact hroot q
  -- the ordinates
  have hW : ∀ q, ∃ w : ℤ_[p], aeval ((z q : ℤ_[p]) : ℚ_[p]) (toPoly (compW cs (κ' q))) = w ∧
      PadicInt.toZMod w = evalC (wP p cs (κ' q)) (PadicInt.toZMod (z q)) := fun q ↦
    lift_eval _ (pBaseM_comp h (κ' q) (hκ q)).2.2.1 (z q)
  choose W hWe hWr using hW
  -- the abscissae on the model: `1/(z − θ_p)` is a unit
  have hcomp := fun q ↦ (pBaseM_comp h (κ' q) (hκ q)).2.2.2 _ (hzr q)
  have hunit : ∀ q, IsUnit (z q - θp) := fun q ↦ Jac.isUnit_of_toZMod (by
    rw [map_sub, hθr]; exact sub_ne_zero.mpr (hcomp q).2.2.2.1)
  set v : Fin s → ℤ_[p] := fun q ↦ ((hunit q).unit⁻¹ : ℤ_[p]ˣ) with hv
  have hvmul : ∀ q, v q * (z q - θp) = 1 := fun q ↦ by
    simp only [hv]; exact (hunit q).val_inv_mul
  have hvφ : ∀ q, φ ((αK q - θK)⁻¹) = v q := fun q ↦ by
    rw [map_inv₀, map_sub, hzφ, hφθ]
    have := congrArg (algebraMap ℤ_[p] ℚ_[p]) (hvmul q)
    rw [map_mul, map_sub, map_one] at this
    exact (eq_inv_of_mul_eq_one_left this).symm
  have hvr : ∀ q, PadicInt.toZMod (v q) = (PadicInt.toZMod (z q) - (r : ZMod p))⁻¹ := fun q ↦ by
    have := congrArg PadicInt.toZMod (hvmul q)
    rw [map_mul, map_sub, hθr, map_one] at this
    exact eq_inv_of_mul_eq_one_left this
  set α' : Fin s → K := fun q ↦ (αK q - θK)⁻¹ with hα'
  set β' : Fin s → K := fun q ↦ aeval (αK q) (toPoly (compW cs (κ' q))) * (α' q) ^ 3 with hβ'
  have hβφ : ∀ q, φ (β' q) = W q * v q ^ 3 := fun q ↦ by
    rw [hβ']; simp only; rw [map_mul, map_pow, map_aevalQ, hzφ, hWe, hvφ]
  set R := phiFns (p := p) φ with hR
  have hRα : ∀ q, R.ok (α' q) = true ∧ R.red (α' q) = PadicInt.toZMod (v q) := fun q ↦
    phiFns_of φ (hvφ q)
  have hRβ : ∀ q, R.ok (β' q) = true ∧ R.red (β' q) = PadicInt.toZMod (W q * v q ^ 3) :=
    fun q ↦ phiFns_of φ (by rw [hβφ]; first | (push_cast; done) | (push_cast; ring))
  -- the curve: the model and its reduction
  have hfp6 : (toPoly (f.map (Jac.ratMod p))).natDegree = 6 := by
    have hl : (f.map (Jac.ratMod p)).getD ((f.map (Jac.ratMod p)).length - 1) 0 ≠ 0 := by
      rw [List.length_map, h3, List.getD_eq_getElem _ _ (by simp [h3]), List.getElem_map]
      rwa [List.getD_eq_getElem _ _ (by omega)] at h4
    rw [natDegree_of_last hl, List.length_map, h3]
  have hfpr : (toPoly (f.map (Jac.ratMod p))).eval (r : ZMod p) = 0 := by
    rw [← evalC_eq]; exact h5
  obtain ⟨fZ, hfZ, hfZr⟩ := exists_fZ f h2
  set fK := mobC (liftK (K := K) f) θK with hfK
  have hlenK : fK.length = 6 := mobC_length (liftK f) θK (d := 6)
    (by rw [toPoly_liftK, natDegree_map]; exact hf6) (by norm_num)
    (by rw [toPoly_liftK, eval_map, ← aeval_def]; exact hθK)
  have hcoefK : ∀ j < 6, fK.getD j 0 = (toPoly fK).coeff j := fun j _ ↦ (coeff_toPoly fK j).symm
  have hRf : ∀ j < 6, R.ok (fK.getD j 0) = true ∧ R.red (fK.getD j 0) = (fmP p f r).getD j 0 := by
    intro j hj
    obtain ⟨e1, e2⟩ := model_coeff_lift f hf6 fZ hfZ r hfZr hfp6 hfpr φ θK hθK θp hφθ hθr hj
    rw [hcoefK j hj]
    refine ⟨(phiFns_of φ e1).1, ?_⟩
    rw [(phiFns_of φ e1).2, e2, coeff_toPoly]
  have hfmap : fK.map R.red = fmP p f r := by
    apply List.ext_getElem (by rw [List.length_map, hlenK, h8])
    intro j hj1 hj2
    rw [List.getElem_map]
    have hj : j < 6 := by rw [List.length_map, hlenK] at hj1; exact hj1
    have := (hRf j hj).2
    rwa [List.getD_eq_getElem _ _ (by rw [hlenK]; exact hj),
      List.getD_eq_getElem _ _ (by rw [h8]; exact hj)] at this
  -- the residues are injective
  have hinj : Function.Injective fun q ↦ PadicInt.toZMod (z q) := by
    intro q q' hqq
    simp only at hqq
    by_cases hk : κ' q = κ' q'
    · have hz' : aeval ((z q' : ℤ_[p]) : ℚ_[p]) (toPoly (compU cs (κ' q))) = 0 := by
        rw [hk]; exact hzroot q'
      have : z q = z q' := (hlifts (κ' q) (hκ q)).2.1 _ _ (hzroot q) hz' hqq
      apply hα
      apply φ.injective
      rw [hzφ, hzφ, this]
    · exfalso
      have hdis := disj_of_pair hnodup.2 (hκ q) (hκ q') hk
      exact hdis (hzr q) (by rw [hqq]; exact hzr q')
  have hinvinj : ∀ x y : ZMod p, x ≠ (r : ZMod p) → y ≠ (r : ZMod p) →
      (x - (r : ZMod p))⁻¹ = (y - (r : ZMod p))⁻¹ → x = y := by
    intro x y _ _ hxy
    rw [inv_inj, sub_left_inj] at hxy
    exact hxy
  -- the good-reduction conditions
  have hmemf : ∀ c ∈ fK, ∃ j < 6, c = fK.getD j 0 := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact ⟨j, by rw [hlenK] at hj; exact hj, (List.getD_eq_getElem _ _ hj).symm⟩
  have hsc : supCheckR p R fK 2 P.xs.length α' β' (castN p P.xs) (castN p P.ys)
      (P.z0 : ZMod p) (P.lam.map (castN p)) := by
    refine ⟨le_refl 2, two_ne_zero_of (hp2 := h1), by rw [hlenK]; omega, ?_, ?_, ?_, ?_, h12,
      ?_, ?_, ?_, ?_, ?_, fun q ↦ ?_, fun q q' ↦ ?_, fun q q' hne he ↦ ?_, ?_⟩
    · intro c hc
      obtain ⟨j, hj, rfl⟩ := hmemf c hc
      exact (hRf j hj).1
    · rw [hlenK, (hRf 5 (by norm_num)).2]; exact h9
    · rw [hlenK]; omega
    · rw [hfmap]; exact h10
    · intro l hl hl0
      have : l = 1 := by simp at hl; omega
      subst this
      rw [pow_one]; exact h13
    · simp [castN]
    · simp [castN, h14]
    · intro i hi
      rw [hfmap]
      exact h15 i (List.mem_range.mp hi)
    · exact List.Nodup.pairwise_of_forall_ne h16 (fun a _ b _ h ↦ h)
    · obtain ⟨-, -, -, hr'⟩ := pBaseM_comp h (κ' q) (hκ q)
      obtain ⟨-, -, hw0, hrr, hxs⟩ := hr' _ (hzr q)
      refine ⟨(hRα q).1, (hRβ q).1, ?_, ?_, fun x hx ↦ ?_⟩
      · rw [(hRβ q).2, map_mul, map_pow, hWr, hvr]
        exact mul_ne_zero hw0 (pow_ne_zero _ (inv_ne_zero (sub_ne_zero.mpr hrr)))
      · -- `β'² = P(α')`
        rw [evalC_eq, hfK]
        have hαne : αK q - θK ≠ 0 := sub_ne_zero.mpr fun h0 ↦ hrr (by
          have e := congrArg φ h0
          rw [hzφ, hφθ] at e
          have e' : z q = θp := (IsFractionRing.injective ℤ_[p] ℚ_[p]) e
          rw [e', hθr])
        have hα0 : α' q ≠ 0 := inv_ne_zero hαne
        have hP := P_eval (RingHom.id K) (liftK f) θK (d := 6)
          (by rw [toPoly_liftK, natDegree_map]; exact hf6) (by norm_num)
          (by rw [toPoly_liftK, eval_map, ← aeval_def]; exact hθK) hα0
        rw [Polynomial.map_id, Polynomial.map_id, RingHom.id_apply] at hP
        rw [show mobC (liftK (K := K) f) θK = ((trim (EllAlgo.shiftPoly (liftK f) θK)).drop 1).reverse
          from rfl, hP]
        rw [hα', inv_inv, sub_add_cancel, toPoly_liftK, eval_map, ← aeval_def]
        obtain ⟨G, hG⟩ := hmum (κ' q) (hκ q)
        have := congrArg (aeval (αK q)) hG
        rw [map_sub, map_pow, map_mul, aeval_castQ, hu q, zero_mul, sub_eq_zero] at this
        rw [← this, hβ']
        ring
      · rw [(hRα q).2, hvr]
        intro he; exact hxs (he ▸ hx)
    · by_cases hqq : q = q'
      · left; rw [hqq]
      · right
        rw [(hRα q).2, (hRα q').2, hvr, hvr]
        intro he
        exact hqq (hinj (hinvinj _ _ (hcomp q).2.2.2.1 (hcomp q').2.2.2.1 he))
    · exfalso; apply hne; apply hα
      have := inv_injective he
      exact sub_left_injective this
    · rw [hlenK]; exact h17
  obtain ⟨D, hDf, hDα, hDβ⟩ := supCheckR_spec R φ (phiFns_valid φ) hsc
  refine ⟨D, fun q ↦ PadicInt.toZMod (z q), by rw [hDf, hfmap], hzr, fun q ↦ ?_, fun q ↦ ?_, hinj,
    hnd, fun k hk ↦ ?_⟩
  · rw [hDα, (hRα q).2, hvr]
  · rw [hDβ, (hRβ q).2, map_mul, map_pow, hWr, hvr]
  · refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      rw [List.mem_toFinset, ← (Finset.mem_filter.mp hq).2]
      exact hzr q
    · rw [Finset.card_image_of_injective _ hinj, hcard k hk,
        List.toFinset_card_of_nodup (hnd k hk)]
      have := (pBaseM_comp h k hk).2.1
      simp only [rzP, castN, List.length_map]
      omega

end GoodM

section AtPrimeM

variable {p : ℕ} [hp : Fact p.Prime]

lemma fm_facts {f : CPoly ℚ} {gZ : List ℤ} {cs : List MComp} {P : MPrime} {r : ℕ}
    (h : pBaseM p f gZ cs P r = true) :
    Squarefree (toPoly (fmP p f r)) ∧ (toPoly (fmP p f r)).natDegree = 5 ∧
      ((2 : ℕ) : ZMod p) ≠ 0 := by
  obtain ⟨h1, -, -, -, -, -, -, h8, h9, h10, -⟩ := pBaseM_base h
  refine ⟨squarefreeCheck_sound h10, ?_, two_ne_zero_of (hp2 := h1)⟩
  have hl : (fmP p f r).getD ((fmP p f r).length - 1) 0 ≠ 0 := by rw [h8]; exact h9
  rw [natDegree_of_last hl, h8]

/-- The model modulo `p`. -/
noncomputable def curveM {f : CPoly ℚ} {gZ : List ℤ} {cs : List MComp} {P : MPrime} {r : ℕ}
    (h : pBaseM p f gZ cs P r = true) :
    Differential.SuperData (ZMod p) (AlgebraicClosure (RatFunc (ZMod p))) :=
  Differential.SuperData.stdSuper (ZMod p) (toPoly (fmP p f r)) 2 two_pos (fm_facts h).1
    (by rw [(fm_facts h).2.1]; norm_num) (fm_facts h).2.2

lemma curveM_cop {f : CPoly ℚ} {gZ : List ℤ} {cs : List MComp} {P : MPrime} {r : ℕ}
    (h : pBaseM p f gZ cs P r = true) :
    Nat.Coprime (curveM h).n (curveM h).p.natDegree := by
  show Nat.Coprime 2 (toPoly (fmP p f r)).natDegree
  rw [(fm_facts h).2.1]; decide

/-- The family on the model modulo `p`. -/
lemma famM {f : CPoly ℚ} {gZ : List ℤ} {cs : List MComp} {P : MPrime} {r : ℕ}
    (h : pBaseM p f gZ cs P r = true) {s : ℕ} (xr : Fin s → ZMod p) (κ' : Fin s → ℕ)
    (hκ : ∀ q, κ' q < cs.length) (hnd : ∀ k < cs.length, (rzP p P.rts k).Nodup)
    (himg : ∀ k < cs.length, (Finset.univ.filter fun q ↦ κ' q = k).image xr =
      (rzP p P.rts k).toFinset)
    (hinj : Function.Injective xr) (hmem : ∀ q, xr q ∈ rzP p P.rts (κ' q)) :
    Function.Injective (fun q ↦ (xr q - (r : ZMod p))⁻¹) ∧
      toPoly (UPM p cs P.rts r 1) =
        ∏ q, (X - Polynomial.C ((xr q - (r : ZMod p))⁻¹)) ^ (compM cs (κ' q)) := by
  classical
  have hne : ∀ k < cs.length, ∀ x ∈ rzP p P.rts k, x ≠ (r : ZMod p) := fun k hk x hx ↦
    ((pBaseM_comp h k hk).2.2.2 x hx).2.2.2.1
  set g : ZMod p → ZMod p := fun x ↦ (x - (r : ZMod p))⁻¹ with hg
  have hginj : ∀ x y, x ≠ (r : ZMod p) → y ≠ (r : ZMod p) → g x = g y → x = y := by
    intro x y _ _ hxy
    simp only [hg, inv_inj, sub_left_inj] at hxy
    exact hxy
  have hinjM : Function.Injective fun q ↦ g (xr q) := fun q q' hqq ↦
    hinj (hginj _ _ (hne _ (hκ q) _ (hmem q)) (hne _ (hκ q') _ (hmem q')) hqq)
  refine ⟨hinjM, ?_⟩
  have hndM : ∀ k < cs.length, (rzM p P.rts r k).Nodup := fun k hk ↦
    (hnd k hk).map_on fun x hx y hy hxy ↦ hginj x y (hne k hk x hx) (hne k hk y hy) hxy
  have himgM : ∀ k < cs.length, (Finset.univ.filter fun q ↦ κ' q = k).image (fun q ↦ g (xr q)) =
      (rzM p P.rts r k).toFinset := fun k hk ↦ by
    rw [show (fun q ↦ g (xr q)) = g ∘ xr from rfl, ← Finset.image_image, himg k hk, rzM]
    ext x
    simp [hg]
  rw [UPM, toPoly_umod]
  have := prod_fibres (fun q ↦ g (xr q)) κ' hκ (rzM p P.rts r) hndM himgM hinjM
    (fun k x ↦ (X - Polynomial.C x) ^ (1 * compM cs k))
  simp only [one_mul] at this ⊢
  exact this.symm

lemma branchM_eval {cs : List MComp} {rts : List (List ℕ)} {r : ℕ} {V : CPoly (ZMod p)}
    (h : branchOKM p cs rts r V = true) {k : ℕ} (hk : k < cs.length) {x : ZMod p}
    (hx : x ∈ rzP p rts k) :
    (toPoly V).eval (x - (r : ZMod p))⁻¹ = evalC (wP p cs k) x * ((x - (r : ZMod p))⁻¹) ^ 3 := by
  unfold branchOKM at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [← evalC_eq]
  exact h k hk x hx

/-- **The positive chain at one prime**, on the model. -/
theorem posM_at {f : CPoly ℚ} {gZ : List ℤ} {cs : List MComp} {P : MobPrime}
    (h : pOKCM p f gZ cs P = true) {s : ℕ} (xr : Fin s → ZMod p) (κ' : Fin s → ℕ)
    (hκ : ∀ q, κ' q < cs.length) (hnd : ∀ k < cs.length, (rzP p P.base.rts k).Nodup)
    (himg : ∀ k < cs.length, (Finset.univ.filter fun q ↦ κ' q = k).image xr =
      (rzP p P.base.rts k).toFinset)
    (hinj : Function.Injective xr) (hmem : ∀ q, xr q ∈ rzP p P.base.rts (κ' q))
    (hbf : ∀ q, (evalC (wP p cs (κ' q)) (xr q) * ((xr q - (P.r : ZMod p))⁻¹) ^ 3) ^ 2 =
      (toPoly (fmP p f P.r)).eval (xr q - (P.r : ZMod p))⁻¹) :
    1 ≤ mAtM p f cs P ∧ PrincipalMulN (toPoly (fmP p f P.r)) 2 5
      (fun q ↦ (xr q - (P.r : ZMod p))⁻¹)
      (fun q ↦ evalC (wP p cs (κ' q)) (xr q) * ((xr q - (P.r : ZMod p))⁻¹) ^ 3)
      (fun q ↦ compM cs (κ' q)) (mAtM p f cs P) := by
  unfold pOKCM at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hbase, hval⟩, hbr⟩, hend⟩ := h
  have hfac := fm_facts hbase
  set S := curveM hbase with hS
  have hn : S.n = 2 := rfl
  have hcop := curveM_cop hbase
  obtain ⟨hinjM, hU'⟩ := famM hbase xr κ' hκ hnd himg hinj hmem
  cases he : endOfM p f cs P P.steps with
  | none => rw [he] at hend; cases hend
  | some e =>
    rw [he] at hend
    have hm : mAtM p f cs P = e.1 := by unfold mAtM; rw [he]
    have hres := MC.chain_pos (S := S) hn hcop rfl hval he hend _ _ (fun q ↦ compM cs (κ' q))
      hinjM (fun q ↦ by
        have hc := (pBaseM_comp hbase (κ' q) (hκ q)).2.2.2 _ (hmem q)
        exact mul_ne_zero hc.2.2.1 (pow_ne_zero _ (inv_ne_zero (sub_ne_zero.mpr hc.2.2.2.1))))
      hbf hU' (fun q ↦ branchM_eval hbr (hκ q) (hmem q))
    rw [hm]
    have hd : S.p.natDegree = 5 := hfac.2.1
    rw [hd] at hres
    refine ⟨?_, hres⟩
    simp only [MC.endPos, Bool.and_eq_true, decide_eq_true_eq] at hend
    exact hend.1

/-- **The negative chain at one prime**, on the model. -/
theorem negM_at {f : CPoly ℚ} {gZ : List ℤ} {cs : List MComp} {P : MobPrime}
    (h : pOKCM p f gZ cs P = true) {negSteps : List CStepN} {t : ℕ}
    {e : MC.Ent (ZMod p)} (he : endOfM p f cs P negSteps = some e)
    (hneg : MC.endNeg (fmP p f P.r) t e = true) {s : ℕ} (xr : Fin s → ZMod p) (κ' : Fin s → ℕ)
    (hκ : ∀ q, κ' q < cs.length) (hnd : ∀ k < cs.length, (rzP p P.base.rts k).Nodup)
    (himg : ∀ k < cs.length, (Finset.univ.filter fun q ↦ κ' q = k).image xr =
      (rzP p P.base.rts k).toFinset)
    (hinj : Function.Injective xr) (hmem : ∀ q, xr q ∈ rzP p P.base.rts (κ' q))
    (hbf : ∀ q, (evalC (wP p cs (κ' q)) (xr q) * ((xr q - (P.r : ZMod p))⁻¹) ^ 3) ^ 2 =
      (toPoly (fmP p f P.r)).eval (xr q - (P.r : ZMod p))⁻¹) :
    ¬ PrincipalMulN (toPoly (fmP p f P.r)) 2 5 (fun q ↦ (xr q - (P.r : ZMod p))⁻¹)
      (fun q ↦ evalC (wP p cs (κ' q)) (xr q) * ((xr q - (P.r : ZMod p))⁻¹) ^ 3)
      (fun q ↦ compM cs (κ' q)) t := by
  unfold pOKCM at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hbase, hval⟩, hbr⟩, -⟩ := h
  have hfac := fm_facts hbase
  set S := curveM hbase with hS
  have hn : S.n = 2 := rfl
  have hcop := curveM_cop hbase
  obtain ⟨hinjM, hU'⟩ := famM hbase xr κ' hκ hnd himg hinj hmem
  have hres := MC.chain_neg (S := S) hn hcop rfl hval he hneg _ _ (fun q ↦ compM cs (κ' q))
    hinjM (fun q ↦ by
      have hc := (pBaseM_comp hbase (κ' q) (hκ q)).2.2.2 _ (hmem q)
      exact mul_ne_zero hc.2.2.1 (pow_ne_zero _ (inv_ne_zero (sub_ne_zero.mpr hc.2.2.2.1))))
    hbf hU' (fun q ↦ branchM_eval hbr (hκ q) (hmem q))
  have hd : S.p.natDegree = 5 := hfac.2.1
  rw [hd] at hres
  exact hres

end AtPrimeM

section Embed

variable {p : ℕ} [hp : Fact p.Prime]
variable {F : Type*} [Field F] [CharZero F]

open IntermediateField in
/-- **`ℚ(θ)(α)` embeds in `ℚ_p` with `θ ↦ θ_p`**, `θ_p` a root of the irreducible `g` in `ℚ_p`,
when the minimal polynomials of the `α` over `ℚ` split in `ℚ_p`. -/
theorem embed_theta (gQ : ℚ[X]) (hirr : Irreducible gQ) (θ : F) (hθ : aeval θ gQ = 0)
    (θp : ℚ_[p]) (hθp : aeval θp gQ = 0) {s : ℕ} (α : Fin s → F) (U : Fin s → ℚ[X])
    (hU0 : ∀ q, U q ≠ 0) (hUα : ∀ q, aeval (α q) (U q) = 0)
    (hUs : ∀ q, ((U q).map (algebraMap ℚ ℚ_[p])).Splits) :
    ∃ φ : adjoin ℚ⟮θ⟯ (Set.range α) →+* ℚ_[p],
      φ (algebraMap ℚ⟮θ⟯ (adjoin ℚ⟮θ⟯ (Set.range α)) (AdjoinSimple.gen ℚ θ)) = θp := by
  classical
  have hθi : IsIntegral ℚ θ := ⟨gQ * Polynomial.C gQ.leadingCoeff⁻¹,
    by rw [minpoly.eq_of_irreducible hirr hθ]; exact minpoly.monic (IsAlgebraic.isIntegral
      ⟨gQ, hirr.ne_zero, hθ⟩),
    by rw [← aeval_def, map_mul, hθ, zero_mul]⟩
  have hmem : θp ∈ (minpoly ℚ θ).aroots ℚ_[p] := by
    rw [mem_aroots]
    refine ⟨minpoly.ne_zero hθi, ?_⟩
    rw [← minpoly.eq_of_irreducible hirr hθ, map_mul, hθp, zero_mul]
  set e₁ : ℚ⟮θ⟯ →ₐ[ℚ] ℚ_[p] := (algHomAdjoinIntegralEquiv ℚ hθi).symm ⟨θp, hmem⟩ with he₁
  have he₁g : e₁ (AdjoinSimple.gen ℚ θ) = θp := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hθi _
  letI : Algebra ℚ⟮θ⟯ ℚ_[p] := e₁.toRingHom.toAlgebra
  have hK : ∀ x ∈ Set.range α, IsIntegral ℚ⟮θ⟯ x ∧
      ((minpoly ℚ⟮θ⟯ x).map (algebraMap ℚ⟮θ⟯ ℚ_[p])).Splits := by
    rintro x ⟨q, rfl⟩
    have hiQ : IsIntegral ℚ (α q) := IsAlgebraic.isIntegral ⟨U q, hU0 q, hUα q⟩
    have hiK : IsIntegral ℚ⟮θ⟯ (α q) := hiQ.tower_top
    refine ⟨hiK, ?_⟩
    have hdvd : minpoly ℚ⟮θ⟯ (α q) ∣ (U q).map (algebraMap ℚ ℚ⟮θ⟯) :=
      minpoly.dvd _ _ (by rw [aeval_map_algebraMap]; exact hUα q)
    have hmapU : ((U q).map (algebraMap ℚ ℚ⟮θ⟯)).map (algebraMap ℚ⟮θ⟯ ℚ_[p]) =
        (U q).map (algebraMap ℚ ℚ_[p]) := by
      rw [Polynomial.map_map]; congr 1; exact RingHom.ext_rat _ _
    have hne : (U q).map (algebraMap ℚ ℚ_[p]) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ ℚ_[p]).injective).mpr (hU0 q)
    exact Splits.of_dvd (hUs q) hne (by rw [← hmapU]; exact Polynomial.map_dvd _ hdvd)
  obtain ⟨ψ⟩ := nonempty_algHom_adjoin_of_splits hK
  refine ⟨ψ.toRingHom, ?_⟩
  show ψ (algebraMap ℚ⟮θ⟯ _ (AdjoinSimple.gen ℚ θ)) = θp
  rw [ψ.commutes]
  exact he₁g

end Embed

section MainM

theorem negCM_at {f : CPoly ℚ} {cs : List MComp} {Pp Pq : MobPrime}
    {negSteps : List CStepN} [Fact Pp.base.p.Prime] (hneg : negCM f cs Pp Pq negSteps = true) :
    ∃ e, endOfM Pp.base.p f cs Pp negSteps = some e ∧
      MC.endNeg (fmP Pp.base.p f Pp.r) (tC (mCM f cs Pp) Pp.base.p (mCM f cs Pq) Pq.base.p) e =
        true := by
  unfold negCM at hneg
  rw [dif_pos (Fact.out)] at hneg
  cases he : endOfM Pp.base.p f cs Pp negSteps with
  | none => simp only [he] at hneg; cases hneg
  | some e =>
    simp only [he] at hneg
    exact ⟨e, rfl, hneg⟩

open IntermediateField in
set_option maxHeartbeats 16000000 in
/-- **No multiple of the divisor of the components is principal on the quintic model of a sextic
at a root `θ` of `g`** (two primes, Cantor chains on the model modulo `p`). -/
theorem mobCheckC_sound {F : Type*} [Field F] [CharZero F] [DecidableEq F] (f : CPoly ℚ) (gZ : List ℤ)
    (cs : List MComp) (Pp Pq : MobPrime) (negSteps : List CStepN)
    (h : mobCheckC f gZ cs Pp Pq negSteps = true) (θ : F)
    (hθ : aeval θ (toPoly (gZ.map fun a : ℤ ↦ (a : ℚ))) = 0) {s : ℕ} (α : Fin s → F)
    (κ' : Fin s → ℕ) (hκ : ∀ q, κ' q < cs.length) (hα : Function.Injective α)
    (hu : ∀ q, aeval (α q) (toPoly (compU cs (κ' q))) = 0)
    (hcard : ∀ k < cs.length,
      (Finset.univ.filter fun q ↦ κ' q = k).card = (compU cs k).length - 1) :
    ∀ N, 1 ≤ N → ¬ PrincipalMulN (toPoly (mobC (liftK (K := F) f) θ)) 2 5
      (fun q ↦ (α q - θ)⁻¹) (fun q ↦ aeval (α q) (toPoly (compW cs (κ' q))) * ((α q - θ)⁻¹) ^ 3)
      (fun q ↦ compM cs (κ' q)) N := by
  classical
  intro N hN hPN
  unfold mobCheckC at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsq, hlen⟩, hlc⟩, hirr⟩, hgdvd⟩, hmumc⟩, hpq⟩, hokp⟩, hokq⟩, hneg⟩ := h
  have hpp : Pp.base.p.Prime := by
    unfold pOKCM' at hokp; split_ifs at hokp with hp; exact hp
  have hqp : Pq.base.p.Prime := by
    unfold pOKCM' at hokq; split_ifs at hokq with hq; exact hq
  have : Fact Pp.base.p.Prime := ⟨hpp⟩
  have : Fact Pq.base.p.Prime := ⟨hqp⟩
  have hokp' : pOKCM Pp.base.p f gZ cs Pp = true := by
    unfold pOKCM' at hokp; rwa [dif_pos hpp] at hokp
  have hokq' : pOKCM Pq.base.p f gZ cs Pq = true := by
    unfold pOKCM' at hokq; rwa [dif_pos hqp] at hokq
  have hbasep : pBaseM Pp.base.p f gZ cs Pp.base Pp.r = true := by
    unfold pOKCM at hokp'; simp only [Bool.and_eq_true] at hokp'; exact hokp'.1.1.1
  have hbaseq : pBaseM Pq.base.p f gZ cs Pq.base Pq.r = true := by
    unfold pOKCM at hokq'; simp only [Bool.and_eq_true] at hokq'; exact hokq'.1.1.1
  have hmCp : mCM f cs Pp = mAtM Pp.base.p f cs Pp := by unfold mCM; rw [dif_pos hpp]
  have hmCq : mCM f cs Pq = mAtM Pq.base.p f cs Pq := by unfold mCM; rw [dif_pos hqp]
  have hmum : ∀ k < cs.length, toPoly ((compU cs k).map fun a : ℤ ↦ (a : ℚ)) ∣
      toPoly (compW cs k) ^ 2 - toPoly f := fun k hk ↦ by
    have := dvd_of_rem (hmumc k hk)
    rwa [toPoly_sub, toPoly_mul, ← sq] at this
  have hf6 : (toPoly f).natDegree = 6 := by
    rw [natDegree_of_last (by rw [hlen]; exact hlc), hlen]
  set gQ := toPoly (gZ.map fun a : ℤ ↦ (a : ℚ)) with hgQ
  have hgirr : Irreducible gQ := Kron.irredQ_sound _ hirr
  have hθf : aeval θ (toPoly f) = 0 := by
    obtain ⟨c, hc⟩ := dvd_of_rem hgdvd
    rw [hc, map_mul, hθ, zero_mul]
  -- the field `ℚ(θ)(α)` and its embeddings
  set K := adjoin ℚ⟮θ⟯ (Set.range α) with hK
  set αK : Fin s → K := fun q ↦ ⟨α q, subset_adjoin _ _ ⟨q, rfl⟩⟩ with hαKdef
  set θK : K := algebraMap ℚ⟮θ⟯ K (AdjoinSimple.gen ℚ θ) with hθKdef
  have hvalθ : (K.val : K →+* F) θK = θ := rfl
  have hvalα : ∀ q, (K.val : K →+* F) (αK q) = α q := fun q ↦ rfl
  have hαKinj : Function.Injective αK := fun q q' he ↦ hα (congrArg Subtype.val he)
  have huK : ∀ q, aeval (αK q) (toPoly (compU cs (κ' q))) = 0 := fun q ↦ by
    apply (K.val : K →+* F).injective
    rw [map_aevalZ, map_zero]
    exact hu q
  have hθK : aeval θK (toPoly f) = 0 := by
    apply (K.val : K →+* F).injective
    rw [map_aevalQ, map_zero, hvalθ]
    exact hθf
  have hemb : ∀ (P : MobPrime) [Fact P.base.p.Prime],
      pBaseM P.base.p f gZ cs P.base P.r = true →
      ∃ (φ : K →+* ℚ_[P.base.p]) (θp : ℤ_[P.base.p]), φ θK = θp ∧
        PadicInt.toZMod θp = (P.r : ZMod P.base.p) := by
    intro P _ hok
    obtain ⟨-, -, -, -, -, h6, h7, -⟩ := pBaseM_base hok
    obtain ⟨z, hz, hzr⟩ := Jac.hensel_root_red (toPoly gZ) (P.r : ZMod P.base.p)
      (by rw [← PC.eval_castL]; exact h6) (by rw [← PC.eval_castL_deriv]; exact h7)
    have hz' : aeval (z : ℚ_[P.base.p]) gQ = 0 := by
      rw [hgQ, aeval_castQ, PC.aeval_coe, hz]; rfl
    have hU0 : ∀ q, toPoly ((compU cs (κ' q)).map fun a : ℤ ↦ (a : ℚ)) ≠ 0 := by
      intro q h0
      obtain ⟨hlc', -⟩ := pBaseM_comp hok (κ' q) (hκ q)
      apply hlc'
      have : ((compU cs (κ' q)).getD ((compU cs (κ' q)).length - 1) 0 : ℤ) = 0 := by
        have h1 := congrArg (fun P ↦ P.coeff ((compU cs (κ' q)).length - 1)) h0
        simp only [toPoly_castQ, coeff_map, coeff_zero, coeff_toPoly] at h1
        simpa using h1
      rw [this, Int.cast_zero]
    obtain ⟨φ, hφ⟩ := embed_theta gQ hgirr θ hθ (z : ℚ_[P.base.p]) hz' α
      (fun q ↦ toPoly ((compU cs (κ' q)).map fun a : ℤ ↦ (a : ℚ))) hU0
      (fun q ↦ by rw [aeval_castQ]; exact hu q)
      (fun q ↦ by
        have hsp := pBaseM_split hok (κ' q) (hκ q)
        rw [toPoly_castQ, Polynomial.map_map]
        convert hsp using 2
        exact RingHom.ext_int _ _)
    exact ⟨φ, z, hφ, hzr⟩
  obtain ⟨φp, θpp, hφθp, hθrp⟩ := hemb Pp hbasep
  obtain ⟨φq, θpq, hφθq, hθrq⟩ := hemb Pq hbaseq
  -- the model over `K`
  set fK : K[X] := toPoly (mobC (liftK (K := K) f) θK) with hfK
  set αK' : Fin s → K := fun q ↦ (αK q - θK)⁻¹ with hαK'
  set βK' : Fin s → K := fun q ↦ aeval (αK q) (toPoly (compW cs (κ' q))) * (αK' q) ^ 3
    with hβK'
  set mu : Fin s → ℕ := fun q ↦ compM cs (κ' q) with hmu
  obtain ⟨Dp, xrp, hDpf, hxrp, hDpα, hDpβ, hxinjp, hndp, himgp⟩ :=
    pBaseM_facts f gZ cs Pp.base Pp.r hbasep hf6 hmum φp θK hθK θpp hφθp hθrp αK κ' hκ hαKinj
      huK hcard
  obtain ⟨Dq, xrq, hDqf, hxrq, hDqα, hDqβ, hxinjq, hndq, himgq⟩ :=
    pBaseM_facts f gZ cs Pq.base Pq.r hbaseq hf6 hmum φq θK hθK θpq hφθq hθrq αK κ' hκ hαKinj
      huK hcard
  -- facts on the model over `K`
  have hfdK : (toPoly (liftK (K := K) f)).natDegree = 6 := by
    rw [toPoly_liftK, natDegree_map]; exact hf6
  have heK : (toPoly (liftK (K := K) f)).eval θK = 0 := by
    rw [toPoly_liftK, eval_map, ← aeval_def]; exact hθK
  have hsqfL : Squarefree (toPoly (liftK (K := K) f)) := by
    rw [toPoly_liftK]
    exact ((PerfectField.separable_iff_squarefree.mpr (squarefreeCheck_sound hsq)).map).squarefree
  have hsqK : Squarefree fK := squarefree_P _ θK hfdK (by norm_num) heK hsqfL
  have hdeg : fK.natDegree = 5 := by
    have hl := P_last_ne _ θK hfdK (by norm_num) heK hsqfL
    rw [hfK, mobC, natDegree_of_last hl, List.length_reverse, length_R _ θK hfdK (by norm_num) heK]
  have hd : 0 < fK.natDegree := by rw [hdeg]; norm_num
  have hcop : Nat.Coprime 2 fK.natDegree := by rw [hdeg]; decide
  have hnK : ((2 : ℕ) : K) ≠ 0 := by norm_num
  have hβ0 : ∀ q, βK' q ≠ 0 := fun q h0 ↦ by
    have : φp (βK' q) = algebraMap ℤ_[Pp.base.p] ℚ_[Pp.base.p] (Dp.β q) := Dp.hβmap q
    rw [h0, map_zero] at this
    exact (Dp.hβu q).ne_zero
      ((IsFractionRing.injective ℤ_[Pp.base.p] ℚ_[Pp.base.p]) (by rw [← this, map_zero]))
  have hβf : ∀ q, βK' q ^ 2 = fK.eval (αK' q) := fun q ↦ by
    apply φp.injective
    have hb : φp (βK' q) = algebraMap ℤ_[Pp.base.p] ℚ_[Pp.base.p] (Dp.β q) := Dp.hβmap q
    have ha : φp (αK' q) = algebraMap ℤ_[Pp.base.p] ℚ_[Pp.base.p] (Dp.α q) := Dp.hαmap q
    calc φp (βK' q ^ 2) = algebraMap ℤ_[Pp.base.p] ℚ_[Pp.base.p] (Dp.β q ^ 2) := by
          rw [map_pow, map_pow, hb]
      _ = algebraMap ℤ_[Pp.base.p] ℚ_[Pp.base.p] (Dp.f.eval (Dp.α q)) := by rw [Dp.hβf q]
      _ = (Dp.f.map (algebraMap ℤ_[Pp.base.p] ℚ_[Pp.base.p])).eval
          (algebraMap ℤ_[Pp.base.p] ℚ_[Pp.base.p] (Dp.α q)) := by rw [eval_map, eval₂_at_apply]
      _ = (fK.map φp).eval (φp (αK' q)) := by rw [← Dp.hfmap, ha]
      _ = φp (fK.eval (αK' q)) := by rw [eval_map, eval₂_at_apply]
  have hΓK : ∀ q, ((2 : ℕ) : K) * βK' q ^ (2 - 1) ≠ 0 ∧ βK' q ^ 2 = fK.eval (αK' q) := fun q ↦
    ⟨by simp [hβ0 q], hβf q⟩
  have hαK'inj : Function.Injective αK' := fun q q' he ↦ by
    simp only [hαK', inv_inj, sub_left_inj] at he
    exact hαKinj he
  have hP : Function.Injective fun q ↦ (αK' q, βK' q) := fun q q' he ↦
    hαK'inj (congrArg Prod.fst he)
  -- descend to `K`
  have hPK : PrincipalMulN fK 2 fK.natDegree αK' βK' mu N := by
    rw [hdeg]
    refine principalMulN_descend (K.val : K →+* F) fK (by norm_num) _ αK' βK' mu hΓK N ?_
    have e1 : fK.map (K.val : K →+* F) = toPoly (mobC (liftK (K := F) f) θ) := by
      rw [hfK, model_map f hf6 (K.val : K →+* F) θK hθK, hvalθ]
    have e2 : (fun q ↦ (K.val : K →+* F) (αK' q)) = fun q ↦ (α q - θ)⁻¹ := funext fun q ↦ by
      simp only [hαK', map_inv₀, map_sub, hvalα, hvalθ]
    have e3 : (fun q ↦ (K.val : K →+* F) (βK' q)) =
        fun q ↦ aeval (α q) (toPoly (compW cs (κ' q))) * ((α q - θ)⁻¹) ^ 3 := funext fun q ↦ by
      simp only [hβK', hαK', map_mul, map_pow, map_inv₀, map_sub, map_aevalQ, hvalα, hvalθ]
    rw [e1, e2, e3]
    exact hPN
  -- the reduced families
  set ap : Fin s → ZMod Pp.base.p := fun q ↦ PadicInt.toZMod (Dp.α q) with hap
  set bp : Fin s → ZMod Pp.base.p := fun q ↦ PadicInt.toZMod (Dp.β q) with hbp
  set aq : Fin s → ZMod Pq.base.p := fun q ↦ PadicInt.toZMod (Dq.α q) with haq
  set bq : Fin s → ZMod Pq.base.p := fun q ↦ PadicInt.toZMod (Dq.β q) with hbq
  have hbfp : ∀ q, bp q ^ 2 = (toPoly (fmP Pp.base.p f Pp.r)).eval (ap q) := fun q ↦ by
    simp only [hbp, hap]
    rw [← hDpf, eval_map, eval₂_at_apply, ← map_pow, Dp.hβf q]
  have hbfq : ∀ q, bq q ^ 2 = (toPoly (fmP Pq.base.p f Pq.r)).eval (aq q) := fun q ↦ by
    simp only [hbq, haq]
    rw [← hDqf, eval_map, eval₂_at_apply, ← map_pow, Dq.hβf q]
  have eap : ap = fun q ↦ (xrp q - (Pp.r : ZMod Pp.base.p))⁻¹ := funext hDpα
  have ebp : bp = fun q ↦ evalC (wP Pp.base.p cs (κ' q)) (xrp q) *
      ((xrp q - (Pp.r : ZMod Pp.base.p))⁻¹) ^ 3 := funext hDpβ
  have eaq : aq = fun q ↦ (xrq q - (Pq.r : ZMod Pq.base.p))⁻¹ := funext hDqα
  have ebq : bq = fun q ↦ evalC (wP Pq.base.p cs (κ' q)) (xrq q) *
      ((xrq q - (Pq.r : ZMod Pq.base.p))⁻¹) ^ 3 := funext hDqβ
  have hbfp' : ∀ q, (evalC (wP Pp.base.p cs (κ' q)) (xrp q) *
      ((xrp q - (Pp.r : ZMod Pp.base.p))⁻¹) ^ 3) ^ 2 =
      (toPoly (fmP Pp.base.p f Pp.r)).eval (xrp q - (Pp.r : ZMod Pp.base.p))⁻¹ := fun q ↦ by
    have := hbfp q
    rw [eap, ebp] at this
    exact this
  have hbfq' : ∀ q, (evalC (wP Pq.base.p cs (κ' q)) (xrq q) *
      ((xrq q - (Pq.r : ZMod Pq.base.p))⁻¹) ^ 3) ^ 2 =
      (toPoly (fmP Pq.base.p f Pq.r)).eval (xrq q - (Pq.r : ZMod Pq.base.p))⁻¹ := fun q ↦ by
    have := hbfq q
    rw [eaq, ebq] at this
    exact this
  obtain ⟨hm1p, hmp⟩ := posM_at hokp' xrp κ' hκ hndp himgp hxinjp hxrp hbfp'
  obtain ⟨hm1q, hmq⟩ := posM_at hokq' xrq κ' hκ hndq himgq hxinjq hxrq hbfq'
  rw [← eap, ← ebp] at hmp
  rw [← eaq, ← ebq] at hmq
  have hmp' := zmod_to_res Dp.f _ hDpf Dp.α Dp.β mu _ _ hmp
  have hmq' := zmod_to_res Dq.f _ hDqf Dq.α Dq.β mu _ _ hmq
  rw [← hdeg] at hmp' hmq'
  have h1 := principal_at_prime_N φp fK (by norm_num) hsqK hd hcop αK' βK' mu hΓK Dp _ hmp' hN hPK
  have h2 := principal_at_prime_N φq fK (by norm_num) hsqK hd hcop αK' βK' mu hΓK Dq _ hmq' hN hPK
  have hg := PrincipalMulN.gcd fK (by norm_num) hsqK hd hcop hnK αK' βK' mu hP hβ0 hβf h1 h2
  have hpq' : Pp.base.p ≠ Pq.base.p := hpq
  have hmain : PrincipalMulN fK 2 fK.natDegree αK' βK' mu
      (tC (mCM f cs Pp) Pp.base.p (mCM f cs Pq) Pq.base.p) :=
    PrincipalMulN.of_dvd fK (by norm_num) hsqK hd hcop hnK αK' βK' mu hP hβ0 hβf
      (by rw [hmCp, hmCq]; exact gcd_dvd_gcd_log hpp hqp hpq' (by omega) (by omega) _ _) hg
  -- its reduction modulo `p` is principal: the negative chain forbids it
  have hred := hmain.map φp
  have e1 : (fun q ↦ φp (αK' q)) = fun q ↦ algebraMap ℤ_[Pp.base.p] ℚ_[Pp.base.p] (Dp.α q) :=
    funext Dp.hαmap
  have e2 : (fun q ↦ φp (βK' q)) = fun q ↦ algebraMap ℤ_[Pp.base.p] ℚ_[Pp.base.p] (Dp.β q) :=
    funext Dp.hβmap
  rw [Dp.hfmap, e1, e2] at hred
  have hres := MR.principal_reduce Dp.f (by norm_num) Dp.hnu Dp.α Dp.β mu Dp.hβu Dp.hβf hred
  have hz := res_to_zmod Dp.f _ hDpf Dp.α Dp.β mu _ _ hres
  obtain ⟨e, he, hneg'⟩ := negCM_at (Pq := Pq) hneg
  have hnot := negM_at hokp' he hneg' xrp κ' hκ hndp himgp hxinjp hxrp hbfp'
  rw [← eap, ← ebp] at hnot
  apply hnot
  rw [hdeg] at hz
  exact hz

end MainM

end Sup.MO
