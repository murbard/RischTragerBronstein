import RischTragerBronstein.Mixed.GenAnti
import RischTragerBronstein.Computable.CurveModel
import RischTragerBronstein.Computable.CAlgVia
import RischTragerBronstein.Computable.GReduce

/-!
# Models for the generic antiderivative check

* `xMod x hx`: the codes of `ℚ(x)` valued in any differential field `L` with `x′ = 1` (over the
  constants of `L`).
* `stepMod M w t ht htr`: one more generator `t` with `t′ = w(t)`, `w` a polynomial with
  coefficients in the model `M`, when `t` is transcendental over the values of `M`.
* **Trigonometric functions through `u = tan(x/2)`**: in a field with `x′ = 1`,
  `u′ = (1 + u²)/2` and `u` transcendental over `C(x)`, put `cos x = (1 − u²)/(1 + u²)`,
  `sin x = 2u/(1 + u²)` and `cos kx + i sin kx = (cos x + i sin x)ᵏ` (`trigPairL`).
  `trig_elementary`: a candidate that passes `gCheck` in the model `trigMod` proves that the
  integral of an expression in `x`, `u`, `sin kx`, `cos kx` is elementary. No `i` is involved.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace GenAnti

open CPoly Curves.LT

universe u

variable {L : Type u} [Field L] [Differential L] [CharZero L]

/-- The operations of `ℚ`. -/
abbrev O0 : COps ℚ := COps.ofDecidableField ℚ

/-- The operations of `ℚ(x)`. -/
abbrev O1 : COps (GFrac ℚ) := O0.monomial [1]

/-- `ℚ` in the constants of `L`. -/
noncomputable def M0 (L : Type u) [Field L] [Differential L] [CharZero L] :
    CField ℚ (constants L) O0 :=
  CField.ofHom (algebraMap ℚ (constants L)) (fun _ ↦ rfl)

/-- **The model of `ℚ(x)`** in a differential field with `x′ = 1`. -/
noncomputable def xMod (x : L) (hx : x′ = 1) : CField (GFrac ℚ) L O1 :=
  (M0 L).monomialVia [1] (aeval x).toRingHom
    (fun p hp ↦ by
      have htr : Transcendental (constants L) x :=
        transcendental_of_deriv_ne_zero (fun _ ↦ rfl) (by rw [hx]; exact one_ne_zero)
      by_contra h0
      exact htr ⟨_, h0, hp⟩)
    (fun P ↦ by
      refine deriv_aeval_eq_implicitDeriv x _ ?_ P
      rw [hx]
      simp [M0, GPoly.toPoly_cons, CField.ofHom])

lemma sem_xMod (x : L) (hx : x′ = 1) (q : GFrac ℚ) :
    (xMod x hx).sem q = aeval x (GPoly.toPoly (M0 L) q.1) / aeval x (GPoly.toPoly (M0 L) q.2) :=
  rfl

/-- The code of `x`. -/
def xc : GFrac ℚ := ([0, 1], [1])

lemma sem_xc (x : L) (hx : x′ = 1) : (xMod x hx).sem xc = x := by
  rw [sem_xMod]
  simp [xc, M0, GPoly.toPoly_cons, CField.ofHom]

section Step

variable {α : Type*} {O : COps α} (M : CField α L O)

/-- **One more generator** `t` with `t′ = w(t)`, transcendental over the values of `M`. -/
noncomputable def stepMod (w : GPoly α) (t : L) (ht : t′ = (GPoly.toPoly M w).eval t)
    (htr : ∀ p : GPoly α, (GPoly.toPoly M p).eval t = 0 → GPoly.toPoly M p = 0) :
    CField (GFrac α) L (O.monomial w) :=
  M.monomialVia w (Polynomial.evalRingHom t) htr (fun P ↦ by
    have h := deriv_aeval_eq_implicitDeriv t (GPoly.toPoly M w)
      (by rw [coe_aeval_eq_eval]; exact ht) P
    simpa only [coe_aeval_eq_eval, coe_evalRingHom] using h)

lemma sem_stepMod (w : GPoly α) (t : L) (ht : t′ = (GPoly.toPoly M w).eval t)
    (htr : ∀ p : GPoly α, (GPoly.toPoly M p).eval t = 0 → GPoly.toPoly M p = 0) (q : GFrac α) :
    (stepMod M w t ht htr).sem q = (GPoly.toPoly M q.1).eval t / (GPoly.toPoly M q.2).eval t :=
  rfl

/-- The code of the new generator. -/
def tv (O : COps α) : GFrac α := ([O.zero, O.one], [O.one])

/-- The code of an element of the level below. -/
def lift (O : COps α) (c : α) : GFrac α := ([c], [O.one])

lemma sem_tv (w : GPoly α) (t : L) (ht : t′ = (GPoly.toPoly M w).eval t)
    (htr : ∀ p : GPoly α, (GPoly.toPoly M p).eval t = 0 → GPoly.toPoly M p = 0) :
    (stepMod M w t ht htr).sem (tv O) = t := by
  rw [sem_stepMod]
  simp [tv, GPoly.toPoly_cons, M.sem_zero, M.sem_one]

lemma sem_lift (w : GPoly α) (t : L) (ht : t′ = (GPoly.toPoly M w).eval t)
    (htr : ∀ p : GPoly α, (GPoly.toPoly M p).eval t = 0 → GPoly.toPoly M p = 0) (c : α) :
    (stepMod M w t ht htr).sem (lift O c) = M.sem c := by
  rw [sem_stepMod]
  simp [lift, GPoly.toPoly_cons, M.sem_one]

/-- Reducing a fraction by the gcd does not change its value. -/
lemma sem_stepMod_redFrac (w : GPoly α) (t : L) (ht : t′ = (GPoly.toPoly M w).eval t)
    (htr : ∀ p : GPoly α, (GPoly.toPoly M p).eval t = 0 → GPoly.toPoly M p = 0) (q : GFrac α) :
    (stepMod M w t ht htr).sem (GPoly.redFrac O q) = (stepMod M w t ht htr).sem q := by
  rw [sem_stepMod, sem_stepMod]
  by_cases ha : GPoly.toPoly M q.2 = 0
  · have hz : GPoly.isZero O q.2 = true := (GPoly.isZero_iff M _).mpr ha
    simp [GPoly.redFrac, hz]
  · obtain ⟨h1, h2⟩ := GPoly.redFrac_spec M q ha
    have hne : ∀ p : GPoly α, GPoly.toPoly M p ≠ 0 → (GPoly.toPoly M p).eval t ≠ 0 :=
      fun p hp h0 ↦ hp (htr p h0)
    have h1' := congrArg (Polynomial.eval t) h1
    rw [eval_mul, eval_mul] at h1'
    rw [div_eq_div_iff (hne _ h2) (hne _ ha)]
    linear_combination h1'

/-- **One more generator, with reduced fractions.** -/
noncomputable def stepModR (w : GPoly α) (t : L) (ht : t′ = (GPoly.toPoly M w).eval t)
    (htr : ∀ p : GPoly α, (GPoly.toPoly M p).eval t = 0 → GPoly.toPoly M p = 0) :
    CField (GFrac α) L ((O.monomial w).normalizeBy (GPoly.redFrac O)) :=
  (stepMod M w t ht htr).normalizeBy _ (sem_stepMod_redFrac M w t ht htr)

end Step

/-! ### Trigonometric functions through `u = tan(x/2)` -/

/-- `(cos kx, sin kx)` from `(c, s) = (cos x, sin x)`, in a field. -/
noncomputable def trigPairL (c s : L) : ℕ → L × L
  | 0 => (1, 0)
  | k + 1 => ((trigPairL c s k).1 * c - (trigPairL c s k).2 * s,
      (trigPairL c s k).2 * c + (trigPairL c s k).1 * s)

/-- The same on codes. -/
def trigPair {α : Type*} (O : COps α) (c s : α) : ℕ → α × α
  | 0 => (O.one, O.zero)
  | k + 1 => (O.add (O.mul (trigPair O c s k).1 c) (O.neg (O.mul (trigPair O c s k).2 s)),
      O.add (O.mul (trigPair O c s k).2 c) (O.mul (trigPair O c s k).1 s))

lemma sem_trigPair {α : Type*} {O : COps α} (M : CField α L O) (c s : α) : ∀ k,
    M.sem (trigPair O c s k).1 = (trigPairL (M.sem c) (M.sem s) k).1 ∧
      M.sem (trigPair O c s k).2 = (trigPairL (M.sem c) (M.sem s) k).2
  | 0 => by simp [trigPair, trigPairL, M.sem_one, M.sem_zero]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := sem_trigPair M c s k
    simp only [trigPair, trigPairL, M.sem_add, M.sem_mul, M.sem_neg, h1, h2]
    exact ⟨by ring, trivial⟩

/-- The derivative of `u = tan(x/2)`: `(1 + u²)/2`, as a polynomial with coefficients in
`ℚ(x)`. -/
def wTan : GPoly (GFrac ℚ) := [([1 / 2], [1]), ([], [1]), ([1 / 2], [1])]

/-- The operations of `ℚ(x)(u)`. -/
abbrev OTrig : COps (GFrac (GFrac ℚ)) := O1.monomial wTan

/-- The codes of `cos x` and `sin x`. -/
def cosC : GFrac (GFrac ℚ) :=
  OTrig.mul (OTrig.add OTrig.one (OTrig.neg (OTrig.mul (tv O1) (tv O1))))
    (OTrig.inv (OTrig.add OTrig.one (OTrig.mul (tv O1) (tv O1))))

def sinC : GFrac (GFrac ℚ) :=
  OTrig.mul (OTrig.mul (OTrig.natCast 2) (tv O1))
    (OTrig.inv (OTrig.add OTrig.one (OTrig.mul (tv O1) (tv O1))))

/-- **The atoms**: `0 ↦ x`, `1 ↦ u`, `2k ↦ sin kx`, `2k + 1 ↦ cos kx` (`k ≥ 1`). -/
def atomTrig (i : ℕ) : GFrac (GFrac ℚ) :=
  if i = 0 then lift O1 xc
  else if i = 1 then tv O1
  else if i % 2 = 0 then (trigPair OTrig cosC sinC (i / 2)).2
  else (trigPair OTrig cosC sinC (i / 2)).1

/-- The values of the atoms. -/
noncomputable def gTrig (x u : L) (i : ℕ) : L :=
  if i = 0 then x
  else if i = 1 then u
  else if i % 2 = 0 then (trigPairL ((1 - u ^ 2) / (1 + u ^ 2)) (2 * u / (1 + u ^ 2)) (i / 2)).2
  else (trigPairL ((1 - u ^ 2) / (1 + u ^ 2)) (2 * u / (1 + u ^ 2)) (i / 2)).1

section Trig

variable (x u : L) (hx : x′ = 1) (hu : u′ = (1 + u ^ 2) / 2)
  (htr : ∀ p : GPoly (GFrac ℚ), (GPoly.toPoly (xMod x hx) p).eval u = 0 →
    GPoly.toPoly (xMod x hx) p = 0)

include hu in
lemma wTan_eval : u′ = (GPoly.toPoly (xMod x hx) wTan).eval u := by
  rw [hu]
  simp only [wTan, GPoly.toPoly_cons, GPoly.toPoly_nil, sem_xMod, M0, CField.ofHom]
  simp
  have h2 : (algebraMap (constants L) L) 2 = 2 := map_ofNat _ 2
  rw [h2]
  ring

/-- **The model of `ℚ(x)(tan(x/2))`.** -/
noncomputable def trigMod : CField (GFrac (GFrac ℚ)) L OTrig :=
  stepMod (xMod x hx) wTan u (wTan_eval x u hx hu) htr

lemma sem_cosC : (trigMod x u hx hu htr).sem cosC = (1 - u ^ 2) / (1 + u ^ 2) := by
  have ht := sem_tv (xMod x hx) wTan u (wTan_eval x u hx hu) htr
  unfold cosC
  rw [CField.sem_mul, CField.sem_inv, CField.sem_add, CField.sem_add, CField.sem_neg,
    CField.sem_mul, CField.sem_one]
  change (1 + -((trigMod x u hx hu htr).sem (tv O1) * (trigMod x u hx hu htr).sem (tv O1))) *
    (1 + (trigMod x u hx hu htr).sem (tv O1) * (trigMod x u hx hu htr).sem (tv O1))⁻¹ = _
  rw [show (trigMod x u hx hu htr).sem (tv O1) = u from ht]
  rw [div_eq_mul_inv]
  ring

lemma sem_sinC : (trigMod x u hx hu htr).sem sinC = 2 * u / (1 + u ^ 2) := by
  have ht := sem_tv (xMod x hx) wTan u (wTan_eval x u hx hu) htr
  unfold sinC
  rw [CField.sem_mul, CField.sem_inv, CField.sem_add, CField.sem_mul, CField.sem_mul,
    CField.sem_one, CField.sem_natCast]
  change ((2 : ℕ) : L) * (trigMod x u hx hu htr).sem (tv O1) *
    (1 + (trigMod x u hx hu htr).sem (tv O1) * (trigMod x u hx hu htr).sem (tv O1))⁻¹ = _
  rw [show (trigMod x u hx hu htr).sem (tv O1) = u from ht]
  rw [div_eq_mul_inv]
  push_cast
  ring

lemma sem_atomTrig (i : ℕ) : (trigMod x u hx hu htr).sem (atomTrig i) = gTrig x u i := by
  unfold atomTrig gTrig
  split_ifs with h0 h1 h2
  · exact (sem_lift (xMod x hx) wTan u (wTan_eval x u hx hu) htr xc).trans (sem_xc x hx)
  · exact sem_tv (xMod x hx) wTan u (wTan_eval x u hx hu) htr
  · rw [(sem_trigPair (trigMod x u hx hu htr) cosC sinC (i / 2)).2, sem_cosC, sem_sinC]
  · rw [(sem_trigPair (trigMod x u hx hu htr) cosC sinC (i / 2)).1, sem_cosC, sem_sinC]

/-- **Trigonometric integrands: a checked candidate proves that the integral is elementary**,
in every differential field with `x′ = 1`, `u′ = (1 + u²)/2`, `u` transcendental over `ℚ(x)`
(`u = tan(x/2)`, `sin x = 2u/(1+u²)`, `cos x = (1−u²)/(1+u²)`). -/
theorem trig_elementary (hx : x′ = 1) (hu : u′ = (1 + u ^ 2) / 2)
    (htr : ∀ p : GPoly (GFrac ℚ), (GPoly.toPoly (xMod x hx) p).eval u = 0 →
      GPoly.toPoly (xMod x hx) p = 0)
    (A : GAnti) (e : ME) (h : gCheck OTrig atomTrig A e = true) :
    HasElementaryIntegral (e.ev (gTrig x u)) :=
  gCheck_elementary (trigMod x u hx hu htr) atomTrig (gTrig x u) (sem_atomTrig x u hx hu htr) A e h

/-- The antiderivative itself. -/
theorem trig_spec (hx : x′ = 1) (hu : u′ = (1 + u ^ 2) / 2)
    (htr : ∀ p : GPoly (GFrac ℚ), (GPoly.toPoly (xMod x hx) p).eval u = 0 →
      GPoly.toPoly (xMod x hx) p = 0)
    (A : GAnti) (e : ME) (h : gCheck OTrig atomTrig A e = true) :
    e.ev (gTrig x u) = (A.v.ev (gTrig x u))′ +
        (A.logs.map fun cu ↦ cu.1.ev (gTrig x u) * logDeriv (cu.2.ev (gTrig x u))).sum +
        (A.rs.map fun t ↦ t.1.ev (gTrig x u) * ((t.2.2.2.ev (gTrig x u))′ *
          (aeval (t.2.2.2.ev (gTrig x u)) (toPoly t.2.1) /
            aeval (t.2.2.2.ev (gTrig x u)) (toPoly t.2.2.1)))).sum :=
  (gCheck_spec (trigMod x u hx hu htr) atomTrig (gTrig x u) (sem_atomTrig x u hx hu htr) A e h).1

end Trig

/-! ### One generator over `ℚ(x)`, in general -/

/-- The atoms of `ℚ(x)(t)`: `0 ↦ x`, the others `↦ t`. -/
def atom1 (i : ℕ) : GFrac (GFrac ℚ) := if i = 0 then lift O1 xc else tv O1

/-- Their values. -/
def g1 (x t : L) (i : ℕ) : L := if i = 0 then x else t

section Mono1

variable (x t : L) (hx : x′ = 1) (w : GPoly (GFrac ℚ))
  (ht : t′ = (GPoly.toPoly (xMod x hx) w).eval t)
  (htr : ∀ p : GPoly (GFrac ℚ), (GPoly.toPoly (xMod x hx) p).eval t = 0 →
    GPoly.toPoly (xMod x hx) p = 0)

lemma sem_atom1 (i : ℕ) : (stepMod (xMod x hx) w t ht htr).sem (atom1 i) = g1 x t i := by
  unfold atom1 g1
  split_ifs with h0
  · exact (sem_lift (xMod x hx) w t ht htr xc).trans (sem_xc x hx)
  · exact sem_tv (xMod x hx) w t ht htr

/-- **One generator `t` with `t′ = w(t)` over `ℚ(x)`: a checked candidate proves that the
integral is elementary.** -/
theorem mono1_elementary (hx : x′ = 1) (w : GPoly (GFrac ℚ))
    (ht : t′ = (GPoly.toPoly (xMod x hx) w).eval t)
    (htr : ∀ p : GPoly (GFrac ℚ), (GPoly.toPoly (xMod x hx) p).eval t = 0 →
      GPoly.toPoly (xMod x hx) p = 0)
    (A : GAnti) (e : ME) (h : gCheck (O1.monomial w) atom1 A e = true) :
    HasElementaryIntegral (e.ev (g1 x t)) :=
  gCheck_elementary (stepMod (xMod x hx) w t ht htr) atom1 (g1 x t)
    (sem_atom1 x t hx w ht htr) A e h

/-- The antiderivative itself. -/
theorem mono1_spec (hx : x′ = 1) (w : GPoly (GFrac ℚ))
    (ht : t′ = (GPoly.toPoly (xMod x hx) w).eval t)
    (htr : ∀ p : GPoly (GFrac ℚ), (GPoly.toPoly (xMod x hx) p).eval t = 0 →
      GPoly.toPoly (xMod x hx) p = 0)
    (A : GAnti) (e : ME) (h : gCheck (O1.monomial w) atom1 A e = true) :
    e.ev (g1 x t) = (A.v.ev (g1 x t))′ +
        (A.logs.map fun cu ↦ cu.1.ev (g1 x t) * logDeriv (cu.2.ev (g1 x t))).sum +
        (A.rs.map fun s ↦ s.1.ev (g1 x t) * ((s.2.2.2.ev (g1 x t))′ *
          (aeval (s.2.2.2.ev (g1 x t)) (toPoly s.2.1) /
            aeval (s.2.2.2.ev (g1 x t)) (toPoly s.2.2.1)))).sum :=
  (gCheck_spec (stepMod (xMod x hx) w t ht htr) atom1 (g1 x t)
    (sem_atom1 x t hx w ht htr) A e h).1

end Mono1

/-! ### `θ = arctan x` -/

/-- `θ′ = 1/(1 + x²)`. -/
def wAtan : GPoly (GFrac ℚ) := [([1], [1, 0, 1])]

lemma wAtan_eval (x θ : L) (hx : x′ = 1) (hθ : θ′ = 1 / (1 + x ^ 2)) :
    θ′ = (GPoly.toPoly (xMod x hx) wAtan).eval θ := by
  rw [hθ]
  simp only [wAtan, GPoly.toPoly_cons, GPoly.toPoly_nil, sem_xMod, M0, CField.ofHom]
  simp
  ring

/-- **Integrands in `x` and `θ = arctan x`**: a checked candidate proves that the integral is
elementary, in every differential field with `x′ = 1`, `θ′ = 1/(1 + x²)`, `θ` transcendental
over `ℚ(x)`. -/
theorem atan_elementary (x θ : L) (hx : x′ = 1) (hθ : θ′ = 1 / (1 + x ^ 2))
    (htr : ∀ p : GPoly (GFrac ℚ), (GPoly.toPoly (xMod x hx) p).eval θ = 0 →
      GPoly.toPoly (xMod x hx) p = 0)
    (A : GAnti) (e : ME) (h : gCheck (O1.monomial wAtan) atom1 A e = true) :
    HasElementaryIntegral (e.ev (g1 x θ)) :=
  mono1_elementary x θ hx wAtan (wAtan_eval x θ hx hθ) htr A e h

/-! ### A radical `yⁿ = c` over a model -/

section Rad

variable {α : Type*} {O : COps α} (M : CField α L O)

/-- The code of `Yⁿ − c`. -/
def radP (O : COps α) (n : ℕ) (c : α) : GPoly α :=
  O.neg c :: (List.replicate (n - 1) O.zero ++ [O.one])

lemma toPoly_replicate_one (k : ℕ) :
    GPoly.toPoly M (List.replicate k O.zero ++ [O.one]) = (X : L[X]) ^ k := by
  induction k with
  | zero => simp [GPoly.toPoly_cons, M.sem_one]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, GPoly.toPoly_cons, ih, M.sem_zero, map_zero,
      zero_add, pow_succ']

lemma toPoly_radP (n : ℕ) (hn : 0 < n) (c : α) :
    GPoly.toPoly M (radP O n c) = (X : L[X]) ^ n - C (M.sem c) := by
  unfold radP
  rw [GPoly.toPoly_cons, toPoly_replicate_one, M.sem_neg, ← pow_succ', Nat.sub_add_cancel hn,
    map_neg]
  ring

/-- **The model of a radical** `yⁿ = c` of degree `n` over the values of `M`. -/
noncomputable def radMod (n : ℕ) (hn : 0 < n) (c : α) (y : L) (hy : y ^ n = M.sem c)
    (hmin : ∀ p : GPoly α, (GPoly.toPoly M p).natDegree < n → (GPoly.toPoly M p).eval y = 0 →
      GPoly.toPoly M p = 0) :
    CField (GPoly α) L (O.algExt (radP O n c)) :=
  M.algVia (radP O n c) n
    (by rw [toPoly_radP M n hn]; exact monic_X_pow_sub_C _ hn.ne')
    (by rw [toPoly_radP M n hn]; exact natDegree_X_pow_sub_C)
    hn (Polynomial.evalRingHom y)
    (by rw [toPoly_radP M n hn]; simp [hy])
    hmin
    (fun Q ↦ by
      have h := Differential.deriv_aeval_eq y Q
      simpa only [coe_aeval_eq_eval, coe_evalRingHom, eval_X] using h)

lemma sem_radMod (n : ℕ) (hn : 0 < n) (c : α) (y : L) (hy : y ^ n = M.sem c)
    (hmin : ∀ p : GPoly α, (GPoly.toPoly M p).natDegree < n → (GPoly.toPoly M p).eval y = 0 →
      GPoly.toPoly M p = 0) (a : GPoly α) :
    (radMod M n hn c y hy hmin).sem a = (GPoly.toPoly M a).eval y := rfl

end Rad

/-- The atoms of `ℚ(x)(t)(y)`: `0 ↦ x`, `1 ↦ t`, the others `↦ y`. -/
def atomR (i : ℕ) : GPoly (GFrac (GFrac ℚ)) :=
  if i = 0 then [lift O1 xc] else if i = 1 then [tv O1] else [O1.monomial_zero, O1.monomial_one]
  where
    O1.monomial_zero : GFrac (GFrac ℚ) := ([], [O1.one])
    O1.monomial_one : GFrac (GFrac ℚ) := ([O1.one], [O1.one])

/-- Their values. -/
def gR (x t y : L) (i : ℕ) : L := if i = 0 then x else if i = 1 then t else y

/-- **A radical over one generator**: in `ℚ(x)(t)(y)`, `t′ = w(t)`, `yⁿ = c(x, t)`, a checked
candidate proves that the integral is elementary. -/
theorem rad1_elementary (x t y : L) (hx : x′ = 1) (w : GPoly (GFrac ℚ))
    (ht : t′ = (GPoly.toPoly (xMod x hx) w).eval t)
    (htr : ∀ p : GPoly (GFrac ℚ), (GPoly.toPoly (xMod x hx) p).eval t = 0 →
      GPoly.toPoly (xMod x hx) p = 0)
    (n : ℕ) (hn : 0 < n) (c : GFrac (GFrac ℚ))
    (hy : y ^ n = (stepMod (xMod x hx) w t ht htr).sem c)
    (hmin : ∀ p : GPoly (GFrac (GFrac ℚ)),
      (GPoly.toPoly (stepMod (xMod x hx) w t ht htr) p).natDegree < n →
      (GPoly.toPoly (stepMod (xMod x hx) w t ht htr) p).eval y = 0 →
      GPoly.toPoly (stepMod (xMod x hx) w t ht htr) p = 0)
    (A : GAnti) (e : ME)
    (h : gCheck ((O1.monomial w).algExt (radP (O1.monomial w) n c)) atomR A e = true) :
    HasElementaryIntegral (e.ev (gR x t y)) := by
  refine gCheck_elementary (radMod (stepMod (xMod x hx) w t ht htr) n hn c y hy hmin) atomR
    (gR x t y) (fun i ↦ ?_) A e h
  have hs := sem_stepMod (xMod x hx) w t ht htr
  unfold atomR gR
  rw [sem_radMod]
  split_ifs with h0 h1
  · simp only [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, eval_C]
    exact (sem_lift (xMod x hx) w t ht htr xc).trans (sem_xc x hx)
  · simp only [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, eval_C]
    exact sem_tv (xMod x hx) w t ht htr
  · have h0' : (stepMod (xMod x hx) w t ht htr).sem atomR.O1.monomial_zero = 0 :=
      (stepMod (xMod x hx) w t ht htr).sem_zero
    have h1' : (stepMod (xMod x hx) w t ht htr).sem atomR.O1.monomial_one = 1 :=
      (stepMod (xMod x hx) w t ht htr).sem_one
    simp [GPoly.toPoly_cons, h0', h1']

end GenAnti
