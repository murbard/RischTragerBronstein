import RischTragerBronstein.Mixed.MumTest
import RischTragerBronstein.Mixed.ConstPoint

/-!
# Non-torsion of a divisor given by Mumford pairs over `ℚ` (a109)

On `y² = f` (`f ∈ ℚ[x]` squarefree of odd degree), a divisor `Γ = ∑ₖ mₖ ∑_{uₖ(α) = 0} (α, wₖ(α))`
given by **components** `(uₖ, wₖ, mₖ)` (`uₖ ∈ ℤ[x]`, `wₖ ∈ ℚ[x]`, `uₖ ∣ wₖ² − f`): its points lie
in the splitting field of the `uₖ`, which is never built.

At a prime `p` where every `uₖ` splits into distinct simple roots modulo `p` (`pOKF`), the field
of the points embeds into `ℚ_p` (Hensel, `comp_lifts`; Mathlib's extension of embeddings along
split polynomials), and the reduced divisor is known: the roots `rzP` of each component, the
ordinates `wₖ(r)`. Then:

* `m Γ̄` principal modulo `p`: a proposed `(V, A, B)` with `U = ∏ (x − r)^{m mₖ}`, `U ∣ V² − f`,
  `U ∣ A + B V`, both by proposed quotients (`posTest`, one product each, `O(deg U²)`: orders of
  several hundred are cheap);
* at a second prime `q` likewise, and `t Γ̄` *not* principal modulo `p` for
  `t = gcd(m_p p^{m_p+m_q}, m_q q^{m_p+m_q})` (`negTest`, a rank test of size `t deg Γ`);
* `NΓ` principal over the field would give `tΓ` principal (`principal_at_prime_N` at both
  primes, as in `torsDecideH_spec`), whose reduction (`MR.principal_reduce`) is principal.

**`mumCheck_sound`**: over any field `F` of characteristic `0` containing the points (a family
`α` with its components `κ`, all the roots of each `uₖ` once): no multiple of `Γ` is principal.
-/

open Polynomial CPoly CPoly.Kron

namespace Sup.MO

/-! ### The reduction given by an embedding into `ℚ_p` -/

section Phi

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]

open Classical in
/-- The reduction of `K` induced by `φ : K → ℚ_p` (noncomputable; used only in proofs). -/
noncomputable def phiFns (φ : K →+* ℚ_[p]) : RedFns p K where
  ok x := decide (∃ w : ℤ_[p], φ x = w)
  red x := if h : ∃ w : ℤ_[p], φ x = w then PadicInt.toZMod (Classical.choose h) else 0

lemma phiFns_valid (φ : K →+* ℚ_[p]) : RedValid p (phiFns φ) φ := by
  classical
  intro x hx
  have hx' : ∃ w : ℤ_[p], φ x = w := by simpa [phiFns] using hx
  refine ⟨Classical.choose hx', Classical.choose_spec hx', ?_⟩
  simp [phiFns, dif_pos hx']

lemma phiFns_of (φ : K →+* ℚ_[p]) {x : K} {w : ℤ_[p]} (h : φ x = w) :
    (phiFns φ).ok x = true ∧ (phiFns φ).red x = PadicInt.toZMod w := by
  classical
  have hex : ∃ w : ℤ_[p], φ x = w := ⟨w, h⟩
  refine ⟨by simpa [phiFns] using hex, ?_⟩
  have hc : Classical.choose hex = w := Subtype.ext ((Classical.choose_spec hex).symm.trans h)
  simp only [phiFns, dif_pos hex, hc]

end Phi

/-! ### Lifts -/

section Lift

variable {p : ℕ} [hp : Fact p.Prime]

/-- The value of a `p`-integral polynomial at a `p`-adic integer, and its reduction. -/
lemma lift_eval (c : CPoly ℚ) (hc : Jac.pIntL p c = true) (z : ℤ_[p]) :
    ∃ w : ℤ_[p], aeval (z : ℚ_[p]) (toPoly c) = w ∧
      PadicInt.toZMod w = evalC (c.map (Jac.ratMod p)) (PadicInt.toZMod z) := by
  induction c with
  | nil => exact ⟨0, by simp [toPoly_nil], by simp [evalC]⟩
  | cons a c ih =>
    simp only [Jac.pIntL, List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨w, hw, hwr⟩ := ih (by simpa [Jac.pIntL] using hc.2)
    obtain ⟨u, hu, hur⟩ := Jac.exists_lift_rat (p := p) hc.1
    refine ⟨u + z * w, ?_, ?_⟩
    · rw [toPoly_cons, map_add, map_mul, aeval_C, aeval_X, hw, eq_ratCast, ← hu]
      push_cast
      ring
    · rw [map_add, map_mul, hur, hwr]
      rfl

/-- **The roots of one component in `ℚ_p`**: the Hensel lifts of the roots modulo `p`. -/
theorem comp_lifts (uZ : List ℤ) (rs : List ℕ)
    (hlc : ((uZ.getD (uZ.length - 1) 0 : ℤ) : ZMod p) ≠ 0) (hlen : rs.length + 1 = uZ.length)
    (hnd : (rs.map fun r : ℕ ↦ (r : ZMod p)).Nodup)
    (hr : ∀ r ∈ rs, evalC (Jac.castL p uZ) (r : ZMod p) = 0 ∧
      evalC (CPoly.deriv (Jac.castL p uZ)) (r : ZMod p) ≠ 0) :
    (∀ w : ℚ_[p], aeval w (toPoly uZ) = 0 → ∃ z : ℤ_[p], w = z ∧
      PadicInt.toZMod z ∈ rs.map fun r : ℕ ↦ (r : ZMod p)) ∧
    (∀ z z' : ℤ_[p], aeval (z : ℚ_[p]) (toPoly uZ) = 0 → aeval (z' : ℚ_[p]) (toPoly uZ) = 0 →
      PadicInt.toZMod z = PadicInt.toZMod z' → z = z') ∧
    ((toPoly uZ).map (algebraMap ℤ ℚ_[p])).Splits := by
  classical
  set m := rs.length with hm
  have hlift : ∀ j : Fin m, ∃ z : ℤ_[p], aeval z (toPoly uZ) = 0 ∧
      PadicInt.toZMod z = ((rs.get j : ℕ) : ZMod p) := by
    intro j
    obtain ⟨h1, h2⟩ := hr _ (List.get_mem rs j)
    exact Jac.hensel_root_red (toPoly uZ) _ (by rw [← PC.eval_castL]; exact h1)
      (by rw [← PC.eval_castL_deriv]; exact h2)
  choose zz hzz using hlift
  set Z : Fin m → ℚ_[p] := fun j ↦ (zz j : ℚ_[p]) with hZ
  have hres_inj : Function.Injective fun j : Fin m ↦ ((rs.get j : ℕ) : ZMod p) := by
    intro i j hij
    have := (List.Nodup.get_inj_iff hnd (i := Fin.cast (by simp [hm]) i)
      (j := Fin.cast (by simp [hm]) j)).mp (by simpa using hij)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hZinj : Function.Injective Z := by
    intro i j hij
    apply hres_inj
    have : zz i = zz j := Subtype.ext hij
    simp only
    rw [← (hzz i).2, ← (hzz j).2, this]
  set P : ℚ_[p][X] := (toPoly uZ).map (algebraMap ℤ ℚ_[p]) with hP
  have hPev : ∀ w : ℚ_[p], P.eval w = aeval w (toPoly uZ) := fun w ↦ by
    rw [hP, eval_map, aeval_def]
  have hZr : ∀ j, P.eval (Z j) = 0 := fun j ↦ by
    rw [hPev, hZ, PC.aeval_coe, (hzz j).1]; rfl
  have hlcZ : uZ.getD (uZ.length - 1) 0 ≠ 0 := fun h0 ↦ hlc (by rw [h0]; simp)
  have hdegZ : (toPoly uZ).natDegree = m := by
    have : (toPoly uZ).natDegree = uZ.length - 1 := by
      refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [coeff_toPoly]; exact hlcZ))
      rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [coeff_toPoly, List.getD_eq_default _ _ (by omega)]
    omega
  have hinjQ : Function.Injective (algebraMap ℤ ℚ_[p]) := (algebraMap ℤ ℚ_[p]).injective_int
  have hdegP : P.natDegree = m := by rw [hP, natDegree_map_eq_of_injective hinjQ, hdegZ]
  have hP0 : P ≠ 0 := by
    intro h0
    rw [hP, Polynomial.map_eq_zero_iff hinjQ] at h0
    apply hlcZ
    rw [← coeff_toPoly, h0, coeff_zero]
  have hall : ∀ w : ℚ_[p], aeval w (toPoly uZ) = 0 → ∃ j, w = Z j := fun w hw ↦
    PC.root_mem_of_card P hP0 hdegP Z hZinj hZr w (by rw [hPev]; exact hw)
  refine ⟨fun w hw ↦ ?_, fun z z' hz hz' hzz' ↦ ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := hall w hw
    exact ⟨zz j, rfl, by
      rw [(hzz j).2]; exact List.mem_map.mpr ⟨rs.get j, List.get_mem _ _, rfl⟩⟩
  · obtain ⟨j, hj⟩ := hall _ hz
    obtain ⟨j', hj'⟩ := hall _ hz'
    have e1 : z = zz j := Subtype.ext hj
    have e2 : z' = zz j' := Subtype.ext hj'
    have : j = j' := hres_inj (by
      simp only
      rw [← (hzz j).2, ← (hzz j').2, ← e1, ← e2, hzz'])
    rw [e1, e2, this]
  · rw [splits_iff_card_roots]
    refine le_antisymm (card_roots' _) ?_
    rw [hdegP]
    have hsub : (Finset.univ.image Z).val ≤ P.roots := by
      rw [Multiset.le_iff_subset (Finset.univ.image Z).nodup]
      intro t ht
      rw [Finset.mem_val] at ht
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
      rw [mem_roots hP0]; exact hZr j
    have := Multiset.card_le_card hsub
    rwa [Finset.card_val, Finset.card_image_of_injective _ hZinj, Finset.card_univ,
      Fintype.card_fin] at this

end Lift

/-! ### The data and the checks -/

/-- A component: `u` over `ℤ` (the abscissae are its roots), the ordinate `w`, the
multiplicity. -/
abbrev MComp := List ℤ × CPoly ℚ × ℕ

def compU (cs : List MComp) (k : ℕ) : List ℤ := (cs.getD k ([], [], 0)).1
def compW (cs : List MComp) (k : ℕ) : CPoly ℚ := (cs.getD k ([], [], 0)).2.1
def compM (cs : List MComp) (k : ℕ) : ℕ := (cs.getD k ([], [], 0)).2.2

/-- The data at one prime (proposed): the roots of each component modulo `p`, the base points
and non-speciality certificate (as in `supCheckR`), the order `m` and the Mumford certificate
`(V, A, B)` of `m Γ̄` principal, with the quotients `Q₁ = (V² − f)/U`, `Q₂ = (A + B V)/U`. -/
structure MPrime where
  p : ℕ
  rts : List (List ℕ)
  xs : List ℕ
  ys : List ℕ
  z0 : ℕ
  lam : List (List ℕ)
  m : ℕ
  V : List ℕ
  A : List ℕ
  B : List ℕ
  Q1 : List ℕ
  Q2 : List ℕ
  deriving Inhabited

section ModP

variable (p : ℕ) [Fact p.Prime]

def castN (l : List ℕ) : CPoly (ZMod p) := l.map fun r : ℕ ↦ (r : ZMod p)
def rzP (rts : List (List ℕ)) (k : ℕ) : List (ZMod p) := castN p (rts.getD k [])
def wP (cs : List MComp) (k : ℕ) : CPoly (ZMod p) := (compW cs k).map (Jac.ratMod p)
def uP (cs : List MComp) (k : ℕ) : CPoly (ZMod p) := Jac.castL p (compU cs k)

/-- `∑ mᵢ` over the points. -/
def totM (cs : List MComp) (rts : List (List ℕ)) : ℕ :=
  ∑ k ∈ Finset.range cs.length, (rts.getD k []).length * compM cs k

/-- `U = ∏ (x − r)^{e mₖ}`. -/
def UP (cs : List MComp) (rts : List (List ℕ)) (e : ℕ) : CPoly (ZMod p) :=
  umod cs.length (rzP p rts) (fun k ↦ e * compM cs k)

/-- `V(r) = wₖ(r)` at every root. -/
def branchOK (cs : List MComp) (rts : List (List ℕ)) (V : CPoly (ZMod p)) : Bool :=
  (List.range cs.length).all fun k ↦ (rzP p rts k).all fun r ↦ evalC V r == evalC (wP p cs k) r

/-- **The checks at one prime.** -/
def pOKF (f : CPoly ℚ) (cs : List MComp) (P : MPrime) : Bool :=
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
    decide (((List.range cs.length).flatMap (rzP p P.rts)).Nodup) && decide (1 ≤ P.m) &&
    branchOK p cs P.rts (castN p P.V) &&
    posTest fp (UP p cs P.rts P.m) (castN p P.V) (castN p P.A) (castN p P.B) (castN p P.Q1)
      (castN p P.Q2) (P.m * totM cs P.rts) d

end ModP

def pOK (f : CPoly ℚ) (cs : List MComp) (P : MPrime) : Bool :=
  if hp : P.p.Prime then
    haveI : Fact P.p.Prime := ⟨hp⟩
    pOKF P.p f cs P
  else false

/-- The multiple tested at the first prime. -/
def tOf (Pp Pq : MPrime) : ℕ := Nat.gcd (Pp.m * Pp.p ^ (Pp.m + Pq.m)) (Pq.m * Pq.p ^ (Pp.m + Pq.m))

/-- **The negative test at the first prime**, with a proposed branch `Vt` modulo `Uₜ`. -/
def negOK (f : CPoly ℚ) (cs : List MComp) (Pp Pq : MPrime) (Vt : List ℕ) : Bool :=
  if hp : Pp.p.Prime then
    haveI : Fact Pp.p.Prime := ⟨hp⟩
    let t := tOf Pp Pq
    let Ut := UP Pp.p cs Pp.rts t
    let V := castN Pp.p Vt
    isZero (divMod (sub (mul V V) (f.map (Jac.ratMod Pp.p))) Ut).2 &&
      branchOK Pp.p cs Pp.rts V && negTest Ut V (t * totM cs Pp.rts) (f.length - 1)
  else false

/-- **The check**: `f` squarefree of odd degree, the Mumford conditions `uₖ ∣ wₖ² − f` over
`ℚ`, two distinct primes with their checks, the negative test. -/
def mumCheck (f : CPoly ℚ) (cs : List MComp) (Pp Pq : MPrime) (Vt : List ℕ) : Bool :=
  squarefreeCheck f && decide (1 < f.length) && decide (f.getD (f.length - 1) 0 ≠ 0) &&
    decide ((f.length - 1) % 2 = 1) &&
    (List.range cs.length).all (fun k ↦ isZero (divMod (sub (mul (compW cs k) (compW cs k)) f)
      ((compU cs k).map fun a : ℤ ↦ (a : ℚ))).2) &&
    decide (Pp.p ≠ Pq.p) && pOK f cs Pp && pOK f cs Pq && negOK f cs Pp Pq Vt

end Sup.MO
