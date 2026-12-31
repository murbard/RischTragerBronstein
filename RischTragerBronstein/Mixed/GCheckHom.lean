import RischTragerBronstein.Mixed.TowerAnti

/-!
# The antiderivative check holds in every differential field (a276)

`Lev.spec`, `trig_spec`, `mono1_spec` (`Mixed/TowerAnti.lean`, `Mixed/MonoModels.lean`) are stated
for realizations whose generators are transcendental over the level below. That hypothesis is not
needed for the conclusion "the candidate is an antiderivative": the check is an identity of
rational functions of the generators, and such an identity specializes.

* `Spec K L`: a **specialization** of a differential field `K` to a differential field `L` — a
  partial map (a functional relation) that respects `ℚ`, sums, products, opposites, inverses of
  elements with a non-zero value, and the derivation.
* `ratFunc_spec`: a specialization `K ⇝ L` extends to `K(T) ⇝ L`, `T ↦ t`, `T′ = W(T)`, for
  every `t : L` with `t′ = W_L(t)`. Nothing is asked of `t`: it may be algebraic over the image.
* `Tow c g`: the values `g` of the atoms satisfy the differential equations of the description
  `c` (`x′ = 1`; `t′ = a′ t`; `θ′ = a′/a` with `a ≠ 0`; `θ′ = a′/(1 + a²)` with `1 + a² ≠ 0`;
  `u′ = a′ (1 + u²)/2`; `λ′ = 0`), the denominators of the arguments being non-zero.
  **No independence, no transcendence, no minimality.**
* `Tow.formal`: then there are a differential field `K`, a realization of `c` in `K` with
  transcendental generators (the iterated field of rational functions) and a specialization
  `K ⇝ L` sending its atoms to `g`.
* **`gCheck_spec_hom`**, **`gCheck_elementary_hom`**: if `gCheck` accepts and the visible
  denominators (`GAnti.Good`: the arguments of the inverses of the integrand and of the
  candidate, the arguments of its logarithms, the values `s(U)` of its root sums) are non-zero in
  `L`, the candidate is an antiderivative of the integrand in `L`, which therefore has an
  elementary integral.
* `mono1_spec_hom`, `atan_spec_hom`, `trig_spec_hom` (and `_elementary_hom`): the same for the
  models of `Mixed/MonoModels.lean`.

Radicals (`cRad`) are not covered here.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace GenAnti

open CPoly Curves.LT

universe u

/-- **A specialization** of the differential field `K` to the differential field `L`: a partial
map, given as a functional relation, compatible with the field operations (an inverse only where
the value is non-zero) and with the derivations. -/
structure Spec (K : Type) (L : Type u) [Field K] [Differential K] [Field L] [Differential L] where
  r : K → L → Prop
  fn : ∀ {a : K} {u v : L}, r a u → r a v → u = v
  rat : ∀ q : ℚ, r (q : K) (q : L)
  add : ∀ {a b : K} {u v : L}, r a u → r b v → r (a + b) (u + v)
  mul : ∀ {a b : K} {u v : L}, r a u → r b v → r (a * b) (u * v)
  neg : ∀ {a : K} {u : L}, r a u → r (-a) (-u)
  inv : ∀ {a : K} {u : L}, r a u → u ≠ 0 → r a⁻¹ u⁻¹
  deriv : ∀ {a : K} {u : L}, r a u → r a′ u′

/-- The arguments of the inverses of an expression have non-zero values. -/
def ME.Good {L : Type u} [Field L] [Differential L] [CharZero L] (g : ℕ → L) : ME → Prop
  | .atom _ => True
  | .cst _ => True
  | .add a b => ME.Good g a ∧ ME.Good g b
  | .mul a b => ME.Good g a ∧ ME.Good g b
  | .neg a => ME.Good g a
  | .inv a => ME.Good g a ∧ a.ev g ≠ 0

namespace Spec

variable {K : Type} {L : Type u} [Field K] [Differential K] [Field L] [Differential L]
  (S : Spec K L)

lemma zero : S.r 0 0 := by simpa using S.rat 0

lemma one : S.r 1 1 := by simpa using S.rat 1

lemma natCast (n : ℕ) : S.r (n : K) (n : L) := by simpa using S.rat n

lemma sub {a b : K} {u v : L} (h : S.r a u) (h' : S.r b v) : S.r (a - b) (u - v) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact S.add h (S.neg h')

lemma div {a b : K} {u v : L} (h : S.r a u) (h' : S.r b v) (hv : v ≠ 0) :
    S.r (a / b) (u / v) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact S.mul h (S.inv h' hv)

lemma pow {a : K} {u : L} (h : S.r a u) : ∀ n : ℕ, S.r (a ^ n) (u ^ n)
  | 0 => by simpa using S.one
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact S.mul (pow h n) h

lemma listSum {ι : Type*} (l : List ι) (f : ι → K) (f' : ι → L)
    (h : ∀ x ∈ l, S.r (f x) (f' x)) : S.r (l.map f).sum (l.map f').sum := by
  induction l with
  | nil => simpa using S.zero
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact S.add (h x List.mem_cons_self) (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

lemma finSum {ι : Type*} (s : Finset ι) (f : ι → K) (f' : ι → L)
    (h : ∀ x ∈ s, S.r (f x) (f' x)) : S.r (∑ x ∈ s, f x) (∑ x ∈ s, f' x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.zero
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact S.add (h x (Finset.mem_insert_self _ _))
      (ih fun y hy ↦ h y (Finset.mem_insert_of_mem hy))

variable [CharZero K] [CharZero L]

/-- **The value of an expression specializes**, when the arguments of its inverses have non-zero
values in `L`. -/
lemma ev {gK : ℕ → K} {g : ℕ → L} (hg : ∀ i, S.r (gK i) (g i)) :
    ∀ e : ME, e.Good g → S.r (e.ev gK) (e.ev g)
  | .atom i, _ => hg i
  | .cst q, _ => S.rat q
  | .add a b, h => S.add (ev hg a h.1) (ev hg b h.2)
  | .mul a b, h => S.mul (ev hg a h.1) (ev hg b h.2)
  | .neg a, h => S.neg (ev hg a h)
  | .inv a, h => S.inv (ev hg a h.1) h.2

/-- A polynomial over `ℚ` at a value. -/
lemma aevalQ {a : K} {u : L} (h : S.r a u) :
    ∀ q : CPoly ℚ, S.r (aeval a (toPoly q)) (aeval u (toPoly q))
  | [] => by simpa using S.zero
  | c :: cs => by
    rw [toPoly_cons, map_add, map_mul, aeval_C, aeval_X, map_add, map_mul, aeval_C, aeval_X,
      eq_ratCast, eq_ratCast]
    exact S.add (S.rat c) (S.mul h (aevalQ h cs))

end Spec

/-! ### Polynomials -/

section RPsec

variable {K : Type} {L : Type u} [Field K] [Differential K] [Field L] [Differential L]

/-- Coefficientwise specialization of polynomials. -/
def RP (S : Spec K L) (p : K[X]) (P : L[X]) : Prop := ∀ n, S.r (p.coeff n) (P.coeff n)

namespace RP

variable {S : Spec K L} {p q : K[X]} {P Q : L[X]}

lemma fn {P' : L[X]} (h : RP S p P) (h' : RP S p P') : P = P' :=
  Polynomial.ext fun n ↦ S.fn (h n) (h' n)

lemma zero : RP S 0 0 := fun n ↦ by simpa using S.zero

lemma C {a : K} {u : L} (h : S.r a u) : RP S (C a) (C u) := fun n ↦ by
  rw [coeff_C, coeff_C]
  split_ifs
  exacts [h, S.zero]

lemma X : RP S X X := fun n ↦ by
  rw [coeff_X, coeff_X]
  split_ifs
  exacts [S.one, S.zero]

lemma one : RP S 1 1 := by
  have := RP.C (S := S) S.one
  rwa [C_1, C_1] at this

lemma add (h : RP S p P) (h' : RP S q Q) : RP S (p + q) (P + Q) := fun n ↦ by
  rw [coeff_add, coeff_add]
  exact S.add (h n) (h' n)

lemma neg (h : RP S p P) : RP S (-p) (-P) := fun n ↦ by
  rw [coeff_neg, coeff_neg]
  exact S.neg (h n)

lemma sub (h : RP S p P) (h' : RP S q Q) : RP S (p - q) (P - Q) := fun n ↦ by
  rw [coeff_sub, coeff_sub]
  exact S.sub (h n) (h' n)

lemma mul (h : RP S p P) (h' : RP S q Q) : RP S (p * q) (P * Q) := fun n ↦ by
  rw [coeff_mul, coeff_mul]
  exact S.finSum _ _ _ fun x _ ↦ S.mul (h x.1) (h' x.2)

lemma derivative (h : RP S p P) : RP S (derivative p) (derivative P) := fun n ↦ by
  rw [coeff_derivative, coeff_derivative]
  exact S.mul (h (n + 1)) (S.add (S.natCast n) S.one)

lemma mapCoeffs (h : RP S p P) : RP S (mapCoeffs p) (mapCoeffs P) := fun n ↦ by
  rw [coeff_mapCoeffs, coeff_mapCoeffs]
  exact S.deriv (h n)

lemma implicit {v : K[X]} {V : L[X]} (hv : RP S v V) (h : RP S p P) :
    RP S (implicitDeriv v p) (implicitDeriv V P) := by
  have e1 : implicitDeriv v p = Differential.mapCoeffs p + v * Polynomial.derivative p := by
    simp [implicitDeriv]
  have e2 : implicitDeriv V P = Differential.mapCoeffs P + V * Polynomial.derivative P := by
    simp [implicitDeriv]
  rw [e1, e2]
  exact h.mapCoeffs.add (hv.mul h.derivative)

lemma cons {α : Type*} {O : COps α} (M : CField α K O) {a : α} {u : L} {p : GPoly α}
    (ha : S.r (M.sem a) u) (hp : RP S (GPoly.toPoly M p) P) :
    RP S (GPoly.toPoly M (a :: p)) (Polynomial.C u + Polynomial.X * P) := by
  rw [GPoly.toPoly_cons]
  exact (RP.C ha).add (RP.X.mul hp)

/-- Two models of the same codes whose values correspond. -/
lemma toPoly {α : Type*} {O : COps α} (M : CField α K O) (ML : CField α L O)
    (h : ∀ a, S.r (M.sem a) (ML.sem a)) :
    ∀ p : GPoly α, RP S (GPoly.toPoly M p) (GPoly.toPoly ML p)
  | [] => RP.zero
  | a :: p => by
    rw [GPoly.toPoly_cons ML]
    exact RP.cons M (h a) (toPoly M ML h p)

end RP

end RPsec

variable {L : Type u} [Field L] [Differential L] [CharZero L]

lemma deriv_ratCast' (q : ℚ) : ((q : L))′ = 0 := by
  rw [Rat.cast_def, Derivation.leibniz_div, Derivation.map_intCast, Derivation.map_natCast]
  simp

/-! ### One more generator: `K(T) ⇝ L` -/

section Step

variable {K : Type} [Field K] [Differential K] [CharZero K]

/-- **A specialization extends to the field of rational functions**: `T ↦ t`, for any `t` with
the same differential equation. `t` need not be transcendental over anything. -/
theorem ratFunc_spec (S : Spec K L) (W : K[X]) (WL : L[X]) (hW : RP S W WL) (t : L)
    (ht : t′ = WL.eval t) :
    letI := ratFuncOfDeriv W
    ∃ S' : Spec (RatFunc K) L,
      (∀ a u, S.r a u → S'.r (algebraMap K (RatFunc K) a) u) ∧ S'.r RatFunc.X t := by
  let _ := ratFuncOfDeriv W
  have hinj : Function.Injective (algebraMap K[X] (RatFunc K)) := RatFunc.algebraMap_injective K
  have hder : ∀ p : K[X], (algebraMap K[X] (RatFunc K) p)′ =
      algebraMap K[X] (RatFunc K) (implicitDeriv W p) := fun p ↦ ratFuncOfDeriv_algebraMap W p
  have hderL : ∀ P : L[X], (P.eval t)′ = (implicitDeriv WL P).eval t := fun P ↦ by
    have h := deriv_aeval_eq_implicitDeriv t WL (by rw [coe_aeval_eq_eval]; exact ht) P
    simpa only [coe_aeval_eq_eval] using h
  have hq0 : ∀ {q : K[X]} {Q : L[X]}, RP S q Q → Q.eval t ≠ 0 →
      algebraMap K[X] (RatFunc K) q ≠ 0 := by
    intro q Q h hQ h0
    have hq : q = 0 := hinj (by rw [h0, map_zero])
    subst hq
    exact hQ (by rw [RP.fn h RP.zero, eval_zero])
  refine ⟨{
    r := fun f v ↦ ∃ (p q : K[X]) (P Q : L[X]), RP S p P ∧ RP S q Q ∧ Q.eval t ≠ 0 ∧
      f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q ∧
      v = P.eval t / Q.eval t
    fn := ?_, rat := ?_, add := ?_, mul := ?_, neg := ?_, inv := ?_, deriv := ?_ }, ?_, ?_⟩
  · rintro f u v ⟨p, q, P, Q, hp, hq, hQ, rfl, rfl⟩ ⟨p', q', P', Q', hp', hq', hQ', hf, rfl⟩
    rw [div_eq_div_iff (hq0 hq hQ) (hq0 hq' hQ')] at hf
    have h2 : p * q' = p' * q := hinj (by rw [map_mul, map_mul, hf])
    have h3 : P * Q' = P' * Q := RP.fn (hp.mul hq') (by rw [h2]; exact hp'.mul hq)
    have h4 := congrArg (Polynomial.eval t) h3
    rw [eval_mul, eval_mul] at h4
    rw [div_eq_div_iff hQ hQ']
    exact h4
  · intro c
    refine ⟨Polynomial.C (c : K), 1, Polynomial.C (c : L), 1, RP.C (S.rat c), RP.one, by simp,
      ?_, by simp⟩
    rw [map_one, div_one, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, map_ratCast]
  · rintro a b u v ⟨p, q, P, Q, hp, hq, hQ, rfl, rfl⟩ ⟨p', q', P', Q', hp', hq', hQ', rfl, rfl⟩
    refine ⟨p * q' + q * p', q * q', P * Q' + Q * P', Q * Q',
      (hp.mul hq').add (hq.mul hp'), hq.mul hq', ?_, ?_, ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero hQ hQ'
    · rw [div_add_div _ _ (hq0 hq hQ) (hq0 hq' hQ'), map_add, map_mul, map_mul, map_mul]
    · rw [div_add_div _ _ hQ hQ', eval_add, eval_mul, eval_mul, eval_mul]
  · rintro a b u v ⟨p, q, P, Q, hp, hq, hQ, rfl, rfl⟩ ⟨p', q', P', Q', hp', hq', hQ', rfl, rfl⟩
    refine ⟨p * p', q * q', P * P', Q * Q', hp.mul hp', hq.mul hq', ?_, ?_, ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero hQ hQ'
    · rw [div_mul_div_comm, map_mul, map_mul]
    · rw [div_mul_div_comm, eval_mul, eval_mul]
  · rintro a u ⟨p, q, P, Q, hp, hq, hQ, rfl, rfl⟩
    exact ⟨-p, q, -P, Q, hp.neg, hq, hQ, by rw [map_neg, neg_div], by rw [eval_neg, neg_div]⟩
  · rintro a u ⟨p, q, P, Q, hp, hq, hQ, rfl, rfl⟩ hu
    have hP : P.eval t ≠ 0 := fun h ↦ hu (by rw [h, zero_div])
    exact ⟨q, p, Q, P, hq, hp, hP, by rw [inv_div], by rw [inv_div]⟩
  · rintro a u ⟨p, q, P, Q, hp, hq, hQ, rfl, rfl⟩
    refine ⟨implicitDeriv W p * q - p * implicitDeriv W q, q * q,
      implicitDeriv WL P * Q - P * implicitDeriv WL Q, Q * Q,
      ((hW.implicit hp).mul hq).sub (hp.mul (hW.implicit hq)), hq.mul hq, ?_, ?_, ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero hQ hQ
    · have hq' : q ≠ 0 := fun h ↦ hq0 hq hQ (by rw [h, map_zero])
      have key := (letI := polynomialOfDeriv W; ofFractionRing_deriv_div K[X] (RatFunc K) p q hq')
      rw [show algebraMap K[X] (RatFunc K) (q * q) = algebraMap K[X] (RatFunc K) q ^ 2 by
        rw [map_mul, sq]]
      exact key
    · rw [Derivation.leibniz_div, hderL, hderL, eval_sub, eval_mul, eval_mul, eval_mul]
      simp only [smul_eq_mul]
      field_simp
  · intro a u h
    refine ⟨Polynomial.C a, 1, Polynomial.C u, 1, RP.C h, RP.one, by simp, ?_, by simp⟩
    rw [map_one, div_one, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  · refine ⟨Polynomial.X, 1, Polynomial.X, 1, RP.X, RP.one, by simp, ?_, by simp⟩
    rw [map_one, div_one, RatFunc.algebraMap_X]

/-- **The step for a model**: a model `M` in `K` with a specialization `K ⇝ L`, a generator
`t : L` with `t′ = W_L(t)` where `W_L` is the specialization of the derivation polynomial `w`:
there are a field `K'`, the model transported to `K'`, a transcendental `T : K'` with
`T′ = w(T)`, and a specialization `K' ⇝ L` extending the first one with `T ↦ t`. -/
theorem step_formal {α : Type} {O : COps α} (M : CField α K O) (S : Spec K L) (w : GPoly α)
    (WL : L[X]) (hW : RP S (GPoly.toPoly M w) WL) (t : L) (ht : t′ = WL.eval t) :
    ∃ (K' : Type) (_ : Field K') (_ : Differential K') (_ : CharZero K')
      (M' : CField α K' O) (S' : Spec K' L) (T : K'),
      T′ = (GPoly.toPoly M' w).eval T ∧
      (∀ p : GPoly α, (GPoly.toPoly M' p).eval T = 0 → GPoly.toPoly M' p = 0) ∧
      (∀ a u, S.r (M.sem a) u → S'.r (M'.sem a) u) ∧ S'.r T t := by
  let _ := ratFuncOfDeriv (GPoly.toPoly M w)
  obtain ⟨S', hl, hX⟩ := ratFunc_spec S (GPoly.toPoly M w) WL hW t ht
  have hDA := differentialAlgebra_ratFuncOfDeriv (GPoly.toPoly M w)
  have hj : ∀ a : K, algebraMap K (RatFunc K) a′ = (algebraMap K (RatFunc K) a)′ :=
    fun a ↦ (hDA.deriv_algebraMap a).symm
  have hev : ∀ p : GPoly α,
      (GPoly.toPoly (M.mapHom (algebraMap K (RatFunc K)) hj) p).eval RatFunc.X =
        algebraMap K[X] (RatFunc K) (GPoly.toPoly M p) := fun p ↦ by
    rw [GPoly.toPoly_mapHom, eval_map, ← aeval_def, RatFunc.aeval_X_left_eq_algebraMap]
  refine ⟨RatFunc K, inferInstance, ratFuncOfDeriv (GPoly.toPoly M w), inferInstance,
    M.mapHom (algebraMap K (RatFunc K)) hj, S', RatFunc.X, ?_, ?_, fun a u h ↦ hl _ u h, hX⟩
  · rw [hev]
    exact ratFuncOfDeriv_X _
  · intro p hp
    rw [hev] at hp
    have h0 : GPoly.toPoly M p = 0 := RatFunc.algebraMap_injective K (by rw [hp, map_zero])
    rw [GPoly.toPoly_mapHom, h0, Polynomial.map_zero]

end Step

/-! ### The base `ℚ(x)` -/

lemma coe_M0 (K : Type u) [Field K] [Differential K] [CharZero K] (a : ℚ) :
    algebraMap (constants K) K ((M0 K).sem a) = (a : K) := by
  simp [M0, CField.ofHom]

section Base

variable {K : Type} [Field K] [Differential K] [CharZero K]

lemma Spec.aevalM0 (S : Spec K L) {T : K} {x : L} (h : S.r T x) :
    ∀ p : GPoly ℚ, S.r (aeval T (GPoly.toPoly (M0 K) p)) (aeval x (GPoly.toPoly (M0 L) p))
  | [] => by simpa using S.zero
  | a :: p => by
    rw [GPoly.toPoly_cons, GPoly.toPoly_cons, map_add, map_mul, aeval_C, aeval_X, map_add,
      map_mul, aeval_C, aeval_X, coe_M0, coe_M0]
    exact S.add (S.rat a) (S.mul h (Spec.aevalM0 S h p))

/-- The values of the codes of `ℚ(x)` correspond, whatever the code. -/
lemma Spec.xMod (S : Spec K L) {T : K} {x : L} (hT : T′ = 1) (hx : x′ = 1) (h : S.r T x)
    (q : GFrac ℚ) : S.r ((xMod T hT).sem q) ((xMod x hx).sem q) := by
  rw [sem_xMod, sem_xMod]
  by_cases h0 : aeval x (GPoly.toPoly (M0 L) q.2) = 0
  · have htr : Transcendental (constants L) x :=
      transcendental_of_deriv_ne_zero (fun _ ↦ rfl) (by rw [hx]; exact one_ne_zero)
    have hz : GPoly.toPoly (M0 L) q.2 = 0 := by
      by_contra hne
      exact htr ⟨_, hne, h0⟩
    have hzK : GPoly.toPoly (M0 K) q.2 = 0 :=
      (GPoly.isZero_iff (M0 K) q.2).mp ((GPoly.isZero_iff (M0 L) q.2).mpr hz)
    rw [hz, hzK, map_zero, map_zero, div_zero, div_zero]
    exact S.zero
  · exact S.div (S.aevalM0 h q.1) (S.aevalM0 h q.2) h0

end Base

/-- **The formal `ℚ(x)`** and its specialization to any differential field with `x′ = 1`. -/
theorem base_formal (x : L) (hx : x′ = 1) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : CharZero K) (X : K) (hX : X′ = 1)
      (S : Spec K L), ∀ q : GFrac ℚ, S.r ((xMod X hX).sem q) ((xMod x hx).sem q) := by
  let _ : Differential ℚ := ⟨0⟩
  have hd0 : ∀ a : ℚ, a′ = 0 := fun _ ↦ rfl
  let S0 : Spec ℚ L :=
    { r := fun a v ↦ v = (a : L)
      fn := by rintro a u v rfl rfl; rfl
      rat := fun q ↦ by simp
      add := by rintro a b u v rfl rfl; push_cast; rfl
      mul := by rintro a b u v rfl rfl; push_cast; rfl
      neg := by rintro a u rfl; push_cast; rfl
      inv := by rintro a u rfl _; push_cast; rfl
      deriv := by
        rintro a u rfl
        rw [hd0 a, deriv_ratCast']
        simp }
  have e1 : GPoly.toPoly (CField.ofDecidableField ℚ hd0) [1] = Polynomial.C 1 := by
    simp [GPoly.toPoly_cons, CField.ofDecidableField]
  obtain ⟨K, iF, iD, iC, M', S, T, hT, -, -, hTx⟩ :=
    step_formal (CField.ofDecidableField ℚ hd0) S0 [1] (Polynomial.C 1)
      (by rw [e1]; exact RP.C (S := S0) (a := 1) (u := 1) (by change (1 : L) = ((1 : ℚ) : L); simp))
      x (by rw [hx]; simp)
  have h1 : M'.sem (1 : ℚ) = 1 := M'.sem_one
  have hT' : T′ = 1 := by
    rw [hT]
    simp [GPoly.toPoly_cons, h1]
  exact ⟨K, iF, iD, iC, T, hT', S, fun q ↦ S.xMod hT' hx hTx q⟩

/-! ### The conclusion of the check, and the visible denominators -/

/-- **The candidate is an antiderivative** of the integrand for the values `g` of the atoms
(the conclusion of `gCheck_spec`). -/
def AntiSpec (g : ℕ → L) (A : GAnti) (e : ME) : Prop :=
  e.ev g = (A.v.ev g)′ +
      (A.logs.map fun cu ↦ cu.1.ev g * logDeriv (cu.2.ev g)).sum +
      (A.rs.map fun t ↦ t.1.ev g * ((t.2.2.2.ev g)′ *
        (aeval (t.2.2.2.ev g) (toPoly t.2.1) /
          aeval (t.2.2.2.ev g) (toPoly t.2.2.1)))).sum ∧
    (∀ cu ∈ A.logs, (cu.1.ev g)′ = 0 ∧ cu.2.ev g ≠ 0) ∧
    ∀ t ∈ A.rs, (t.1.ev g)′ = 0 ∧ Squarefree (toPoly t.2.2.1) ∧
      (toPoly t.2.1).degree < (toPoly t.2.2.1).degree ∧
      aeval (t.2.2.2.ev g) (toPoly t.2.2.1) ≠ 0

/-- An antiderivative of that form proves that the integral is elementary. -/
theorem AntiSpec.elementary {g : ℕ → L} {A : GAnti} {e : ME} (h : AntiSpec g A e) :
    HasElementaryIntegral (e.ev g) := by
  obtain ⟨hval, hne, hrs⟩ := h
  rw [hval]
  refine HasElementaryIntegral.add ?_ ?_
  · have := hasElementaryIntegral_of_liouville_form (A.v.ev g)
      (A.logs.map fun cu ↦ (cu.1.ev g, cu.2.ev g)) (by
        intro q hq
        obtain ⟨cu, hcu, rfl⟩ := List.mem_map.mp hq
        exact hne cu hcu)
    rw [List.map_map] at this
    exact this
  · generalize A.rs = rs at hrs
    induction rs with
    | nil => simpa using hasElementaryIntegral_of_deriv (0 : L)
    | cons t rs ih =>
      rw [List.map_cons, List.sum_cons]
      obtain ⟨hm, hsq, hdeg, hnz⟩ := hrs t List.mem_cons_self
      exact HasElementaryIntegral.add
        ((hasElementaryIntegral_rootSum (toPoly t.2.1) (toPoly t.2.2.1) hsq hdeg _ hnz).const_mul
          _ hm)
        (ih fun t' ht' ↦ hrs t' (List.mem_cons_of_mem _ ht'))

/-- **The visible denominators are non-zero**: the arguments of the inverses of the integrand
and of the candidate, the arguments of the logarithms of the candidate, and the values `s(U)`
of its root sums. -/
def GAnti.Good (g : ℕ → L) (A : GAnti) (e : ME) : Prop :=
  e.Good g ∧ A.v.Good g ∧
    (∀ cu ∈ A.logs, cu.1.Good g ∧ cu.2.Good g ∧ cu.2.ev g ≠ 0) ∧
    ∀ t ∈ A.rs, t.1.Good g ∧ t.2.2.2.Good g ∧ aeval (t.2.2.2.ev g) (toPoly t.2.2.1) ≠ 0

/-- **Transfer along a specialization**: a check passed in a realization in `K` gives the
antiderivative in `L`, when the visible denominators are non-zero in `L`. -/
theorem spec_transfer {c : CLev} {K : Type} [Field K] [Differential K] [CharZero K]
    (l : Lev K c) (S : Spec K L) (g : ℕ → L) (hg : ∀ i, S.r (l.g i) (g i)) (A : GAnti) (e : ME)
    (h : gCheck c.O c.atom A e = true) (hG : A.Good g e) : AntiSpec g A e := by
  obtain ⟨hval, hlog, hrs⟩ := gCheck_spec l.M c.atom l.g l.hatom A e h
  obtain ⟨he, hv, hGl, hGr⟩ := hG
  refine ⟨?_, ?_, ?_⟩
  · refine S.fn (S.ev hg e he) ?_
    rw [hval]
    refine S.add (S.add (S.deriv (S.ev hg _ hv)) (S.listSum _ _ _ fun cu hcu ↦ ?_))
      (S.listSum _ _ _ fun t ht ↦ ?_)
    · obtain ⟨h1, h2, h3⟩ := hGl cu hcu
      exact S.mul (S.ev hg _ h1) (S.div (S.deriv (S.ev hg _ h2)) (S.ev hg _ h2) h3)
    · obtain ⟨h1, h2, h3⟩ := hGr t ht
      exact S.mul (S.ev hg _ h1) (S.mul (S.deriv (S.ev hg _ h2))
        (S.div (S.aevalQ (S.ev hg _ h2) _) (S.aevalQ (S.ev hg _ h2) _) h3))
  · intro cu hcu
    obtain ⟨h1, h2, h3⟩ := hGl cu hcu
    refine ⟨S.fn (S.deriv (S.ev hg _ h1)) ?_, h3⟩
    rw [(hlog cu hcu).1]
    exact S.zero
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hGr t ht
    obtain ⟨hm, hsq, hdeg, -⟩ := hrs t ht
    refine ⟨S.fn (S.deriv (S.ev hg _ h1)) ?_, hsq, hdeg, h3⟩
    rw [hm]
    exact S.zero

/-! ### Towers -/

/-- **A formal model exists**: a differential field with a realization of the description (its
generators transcendental) and a specialization to `L` sending its atoms to `g`. -/
def HasFormal (c : CLev) (g : ℕ → L) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : CharZero K) (l : Lev K c)
    (S : Spec K L), ∀ i, S.r (l.g i) (g i)

/-- With a formal model, the check gives the antiderivative in `L`. -/
theorem HasFormal.spec {c : CLev} {g : ℕ → L} (hf : HasFormal c g) (A : GAnti) (e : ME)
    (h : gCheck c.O c.atom A e = true) (hG : A.Good g e) : AntiSpec g A e := by
  obtain ⟨K, iF, iD, iC, l, S, hg⟩ := hf
  exact spec_transfer l S g hg A e h hG

/-- One more generator `t′ = w(t)`. -/
theorem HasFormal.mono {c : CLev} {g : ℕ → L} (hf : HasFormal c g) (k : ℕ) (w : GPoly c.α)
    (t : L)
    (hw : ∀ (K : Type) [Field K] [Differential K] [CharZero K] (l : Lev K c) (S : Spec K L),
      (∀ i, S.r (l.g i) (g i)) → ∃ WL : L[X], RP S (GPoly.toPoly l.M w) WL ∧ t′ = WL.eval t) :
    HasFormal (cMono k c w) (fun i ↦ if i = k then t else g i) := by
  obtain ⟨K, iF, iD, iC, l, S, hg⟩ := hf
  obtain ⟨WL, hW, ht⟩ := hw K l S hg
  obtain ⟨K', iF', iD', iC', M', S', T, hT, htr, hl, hTt⟩ := step_formal l.M S w WL hW t ht
  let l0 : Lev K' c := ⟨M', fun i ↦ M'.sem (c.atom i), fun _ ↦ rfl⟩
  refine ⟨K', iF', iD', iC', l0.mono k w T hT htr, S', fun i ↦ ?_⟩
  change S'.r (if i = k then T else M'.sem (c.atom i)) (if i = k then t else g i)
  split_ifs
  · exact hTt
  · exact hl _ _ (by rw [l.hatom]; exact hg i)

/-- **The values `g` of the atoms satisfy the equations of the description `c`.** Only the
differential equations and the non-vanishing of the denominators that occur in them: the
generators may be algebraically dependent. -/
inductive Tow {L : Type u} [Field L] [Differential L] [CharZero L] : CLev → (ℕ → L) → Prop
  | base (x : L) (hx : x′ = 1) : Tow cBase (fun _ ↦ x)
  | const {c : CLev} {g : ℕ → L} (k : ℕ) (lam : L) (h : Tow c g) (hlam : lam′ = 0) :
      Tow (cConst k c) (fun i ↦ if i = k then lam else g i)
  | exp {c : CLev} {g : ℕ → L} (k : ℕ) (a : ME) (t : L) (h : Tow c g) (ha : a.Good g)
      (ht : t′ = (a.ev g)′ * t) : Tow (cExp k a c) (fun i ↦ if i = k then t else g i)
  | log {c : CLev} {g : ℕ → L} (k : ℕ) (a : ME) (θ : L) (h : Tow c g) (ha : a.Good g)
      (h0 : a.ev g ≠ 0) (hθ : θ′ = (a.ev g)′ / a.ev g) :
      Tow (cPrim k false a c) (fun i ↦ if i = k then θ else g i)
  | atan {c : CLev} {g : ℕ → L} (k : ℕ) (a : ME) (θ : L) (h : Tow c g) (ha : a.Good g)
      (h0 : 1 + a.ev g ^ 2 ≠ 0) (hθ : θ′ = (a.ev g)′ / (1 + a.ev g ^ 2)) :
      Tow (cPrim k true a c) (fun i ↦ if i = k then θ else g i)
  | tan {c : CLev} {g : ℕ → L} (k : ℕ) (a : ME) (v : L) (h : Tow c g) (ha : a.Good g)
      (hv : v′ = (a.ev g)′ * (1 + v ^ 2) / 2) :
      Tow (cTan k a c) (fun i ↦ if i = k then v else g i)

/-- **Every tower of equations has a formal model.** -/
theorem Tow.formal {c : CLev} {g : ℕ → L} (h : Tow c g) : HasFormal c g := by
  induction h with
  | base x hx =>
    obtain ⟨K, iF, iD, iC, X, hX, S, hq⟩ := base_formal x hx
    refine ⟨K, iF, iD, iC, baseLev X hX, S, fun i ↦ ?_⟩
    have := hq xc
    rwa [sem_xc, sem_xc] at this
  | @const c g k lam _ hlam ih =>
    exact ih.mono k [] lam fun K _ _ _ l S hg ↦ ⟨0, RP.zero, by rw [hlam, eval_zero]⟩
  | @exp c g k a t _ ha ht ih =>
    refine ih.mono k _ t fun K _ _ _ l S hg ↦
      ⟨Polynomial.C 0 + Polynomial.X * (Polynomial.C ((a.ev g)′) + Polynomial.X * 0),
        RP.cons l.M (by rw [l.M.sem_zero]; exact S.zero)
          (RP.cons l.M (by rw [l.M.sem_deriv, l.sem_comp']; exact S.deriv (S.ev hg a ha))
            RP.zero), ?_⟩
    rw [ht]
    simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero, zero_add]
    ring
  | @log c g k a θ _ ha h0 hθ ih =>
    refine ih.mono k [primCode c false a] θ fun K _ _ _ l S hg ↦
      ⟨Polynomial.C ((a.ev g)′ / a.ev g) + Polynomial.X * 0,
        RP.cons l.M (by
          rw [l.sem_primCode]
          exact S.div (S.deriv (S.ev hg a ha)) (S.ev hg a ha) h0) RP.zero, ?_⟩
    rw [hθ]
    simp
  | @atan c g k a θ _ ha h0 hθ ih =>
    refine ih.mono k [primCode c true a] θ fun K _ _ _ l S hg ↦
      ⟨Polynomial.C ((a.ev g)′ / (1 + a.ev g ^ 2)) + Polynomial.X * 0,
        RP.cons l.M (by
          rw [l.sem_primCode]
          exact S.div (S.deriv (S.ev hg a ha)) (S.add S.one (S.pow (S.ev hg a ha) 2)) h0)
          RP.zero, ?_⟩
    rw [hθ]
    simp
  | @tan c g k a v _ ha hv ih =>
    refine ih.mono k _ v fun K _ _ _ l S hg ↦
      ⟨Polynomial.C (((1 / 2 : ℚ) : L) * (a.ev g)′) + Polynomial.X * (Polynomial.C 0 +
          Polynomial.X * (Polynomial.C (((1 / 2 : ℚ) : L) * (a.ev g)′) + Polynomial.X * 0)),
        RP.cons l.M (by
            rw [l.M.sem_mul, sem_ratCode, l.M.sem_deriv, l.sem_comp']
            exact S.mul (S.rat _) (S.deriv (S.ev hg a ha)))
          (RP.cons l.M (by rw [l.M.sem_zero]; exact S.zero)
            (RP.cons l.M (by
              rw [l.M.sem_mul, sem_ratCode, l.M.sem_deriv, l.sem_comp']
              exact S.mul (S.rat _) (S.deriv (S.ev hg a ha))) RP.zero)), ?_⟩
    rw [hv]
    simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero]
    push_cast
    ring

/-- **A candidate that passes the check is an antiderivative, in every differential field in
which the generators satisfy their equations** (`Tow`) and the visible denominators are non-zero
(`GAnti.Good`). No transcendence, no independence of the generators. -/
theorem gCheck_spec_hom {c : CLev} {g : ℕ → L} (hT : Tow c g) (A : GAnti) (e : ME)
    (h : gCheck c.O c.atom A e = true) (hG : A.Good g e) : AntiSpec g A e :=
  hT.formal.spec A e h hG

/-- **… and the integrand has an elementary integral there.** -/
theorem gCheck_elementary_hom {c : CLev} {g : ℕ → L} (hT : Tow c g) (A : GAnti) (e : ME)
    (h : gCheck c.O c.atom A e = true) (hG : A.Good g e) : HasElementaryIntegral (e.ev g) :=
  (gCheck_spec_hom hT A e h hG).elementary

/-- The tower `ℚ(x)(θ)(t)`, `θ = log x`, `t = exp(θ/2)`: `Tow` asks for the two differential
equations and `x ≠ 0`, nothing else — the relation `t² = c x` of the functions is allowed. -/
example (x θ t : L) (hx : x′ = 1) (h0 : x ≠ 0) (hθ : θ′ = 1 / x)
    (ht : t′ = (θ * ((1 / 2 : ℚ) : L))′ * t) :
    Tow (cExp 2 (.mul (.atom 1) (.cst (1 / 2))) (cPrim 1 false (.atom 0) cBase))
      (fun i ↦ if i = 2 then t else if i = 1 then θ else x) := by
  refine Tow.exp 2 _ t (Tow.log 1 (.atom 0) θ (Tow.base x hx) trivial h0 ?_) ⟨trivial, trivial⟩ ?_
  · change θ′ = x′ / x
    rw [hθ, hx]
  · simpa [ME.ev] using ht

/-! ### The models of `Mixed/MonoModels.lean` -/

/-- **One generator `t′ = w(t)` over `ℚ(x)`**, `w` any polynomial with coefficients in `ℚ(x)`:
`mono1_spec` without the transcendence of `t`. -/
theorem mono1_spec_hom (x t : L) (hx : x′ = 1) (w : GPoly (GFrac ℚ))
    (ht : t′ = (GPoly.toPoly (xMod x hx) w).eval t) (A : GAnti) (e : ME)
    (h : gCheck (O1.monomial w) atom1 A e = true) (hG : A.Good (g1 x t) e) :
    AntiSpec (g1 x t) A e := by
  obtain ⟨K, iF, iD, iC, X, hX, S, hq⟩ := base_formal x hx
  obtain ⟨K', iF', iD', iC', M', S', T, hT, htr, hl, hTt⟩ :=
    step_formal (xMod X hX) S w _ (RP.toPoly (xMod X hX) (xMod x hx) hq w) t ht
  let l : Lev K' ⟨_, O1.monomial w, atom1⟩ :=
    ⟨stepMod M' w T hT htr, fun i ↦ (stepMod M' w T hT htr).sem (atom1 i), fun _ ↦ rfl⟩
  refine spec_transfer l S' (g1 x t) (fun i ↦ ?_) A e h hG
  change S'.r ((stepMod M' w T hT htr).sem (atom1 i)) (g1 x t i)
  unfold atom1 g1
  split_ifs
  · rw [sem_lift]
    refine hl _ _ ?_
    have := hq xc
    rwa [sem_xc x hx] at this
  · rw [sem_tv]
    exact hTt

theorem mono1_elementary_hom (x t : L) (hx : x′ = 1) (w : GPoly (GFrac ℚ))
    (ht : t′ = (GPoly.toPoly (xMod x hx) w).eval t) (A : GAnti) (e : ME)
    (h : gCheck (O1.monomial w) atom1 A e = true) (hG : A.Good (g1 x t) e) :
    HasElementaryIntegral (e.ev (g1 x t)) :=
  (mono1_spec_hom x t hx w ht A e h hG).elementary

/-- **`θ′ = 1/(1 + x²)`** (`θ = arctan x`): `mono1_spec` for `wAtan` without the transcendence
of `θ`. -/
theorem atan_spec_hom (x θ : L) (hx : x′ = 1) (hθ : θ′ = 1 / (1 + x ^ 2)) (A : GAnti) (e : ME)
    (h : gCheck (O1.monomial wAtan) atom1 A e = true) (hG : A.Good (g1 x θ) e) :
    AntiSpec (g1 x θ) A e :=
  mono1_spec_hom x θ hx wAtan (wAtan_eval x θ hx hθ) A e h hG

theorem atan_elementary_hom (x θ : L) (hx : x′ = 1) (hθ : θ′ = 1 / (1 + x ^ 2)) (A : GAnti)
    (e : ME) (h : gCheck (O1.monomial wAtan) atom1 A e = true) (hG : A.Good (g1 x θ) e) :
    HasElementaryIntegral (e.ev (g1 x θ)) :=
  (atan_spec_hom x θ hx hθ A e h hG).elementary

section TrigHom

variable {K : Type} [Field K] [Differential K] [CharZero K]

lemma sem_cosC' (N : CField (GFrac (GFrac ℚ)) K OTrig) :
    N.sem cosC = (1 - N.sem (tv O1) ^ 2) / (1 + N.sem (tv O1) ^ 2) := by
  simp only [cosC, N.sem_mul, N.sem_inv, N.sem_add, N.sem_neg, N.sem_one]
  rw [div_eq_mul_inv]
  ring

lemma sem_sinC' (N : CField (GFrac (GFrac ℚ)) K OTrig) :
    N.sem sinC = 2 * N.sem (tv O1) / (1 + N.sem (tv O1) ^ 2) := by
  simp only [sinC, N.sem_mul, N.sem_inv, N.sem_add, N.sem_one, N.sem_natCast]
  rw [div_eq_mul_inv]
  push_cast
  ring

lemma Spec.trigPairL (S : Spec K L) {c s : K} {c' s' : L} (hc : S.r c c') (hs : S.r s s') :
    ∀ k, S.r (trigPairL c s k).1 (trigPairL c' s' k).1 ∧
      S.r (trigPairL c s k).2 (trigPairL c' s' k).2
  | 0 => ⟨S.one, S.zero⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := Spec.trigPairL S hc hs k
    exact ⟨S.sub (S.mul h1 hc) (S.mul h2 hs), S.add (S.mul h2 hc) (S.mul h1 hs)⟩

end TrigHom

/-- **Trigonometric integrands through `u` with `u′ = (1 + u²)/2`** (`u = tan(x/2)`):
`trig_spec` without the transcendence of `u`; `1 + u² ≠ 0` is needed for `sin`, `cos`. -/
theorem trig_spec_hom (x v : L) (hx : x′ = 1) (hv : v′ = (1 + v ^ 2) / 2) (h1 : 1 + v ^ 2 ≠ 0)
    (A : GAnti) (e : ME) (h : gCheck OTrig atomTrig A e = true) (hG : A.Good (gTrig x v) e) :
    AntiSpec (gTrig x v) A e := by
  obtain ⟨K, iF, iD, iC, X, hX, S, hq⟩ := base_formal x hx
  obtain ⟨K', iF', iD', iC', M', S', T, hT, htr, hl, hTt⟩ :=
    step_formal (xMod X hX) S wTan _ (RP.toPoly (xMod X hX) (xMod x hx) hq wTan) v
      (wTan_eval x v hx hv)
  let N : CField (GFrac (GFrac ℚ)) K' OTrig := stepMod M' wTan T hT htr
  have hNt : N.sem (tv O1) = T := sem_tv M' wTan T hT htr
  let l : Lev K' ⟨_, OTrig, atomTrig⟩ := ⟨N, fun i ↦ N.sem (atomTrig i), fun _ ↦ rfl⟩
  have hd : S'.r (1 + T ^ 2) (1 + v ^ 2) := S'.add S'.one (S'.pow hTt 2)
  have hc : S'.r (N.sem cosC) ((1 - v ^ 2) / (1 + v ^ 2)) := by
    rw [sem_cosC', hNt]
    exact S'.div (S'.sub S'.one (S'.pow hTt 2)) hd h1
  have hs : S'.r (N.sem sinC) (2 * v / (1 + v ^ 2)) := by
    rw [sem_sinC', hNt]
    exact S'.div (S'.mul (by simpa using S'.natCast 2) hTt) hd h1
  refine spec_transfer l S' (gTrig x v) (fun i ↦ ?_) A e h hG
  change S'.r (N.sem (atomTrig i)) (gTrig x v i)
  unfold atomTrig gTrig
  split_ifs
  · rw [show N.sem (lift O1 xc) = M'.sem xc from sem_lift M' wTan T hT htr xc]
    refine hl _ _ ?_
    have := hq xc
    rwa [sem_xc x hx] at this
  · rw [hNt]
    exact hTt
  · rw [(sem_trigPair N cosC sinC (i / 2)).2]
    exact (S'.trigPairL hc hs (i / 2)).2
  · rw [(sem_trigPair N cosC sinC (i / 2)).1]
    exact (S'.trigPairL hc hs (i / 2)).1

theorem trig_elementary_hom (x v : L) (hx : x′ = 1) (hv : v′ = (1 + v ^ 2) / 2)
    (h1 : 1 + v ^ 2 ≠ 0) (A : GAnti) (e : ME) (h : gCheck OTrig atomTrig A e = true)
    (hG : A.Good (gTrig x v) e) : HasElementaryIntegral (e.ev (gTrig x v)) :=
  (trig_spec_hom x v hx hv h1 A e h hG).elementary

end GenAnti
