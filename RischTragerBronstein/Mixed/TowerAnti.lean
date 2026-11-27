import RischTragerBronstein.Mixed.MonoModels

/-!
# Certified antiderivatives in any tower over `ℚ(x)`

`CLev`: the computable description of a tower — a type of codes, its operations, and the codes
of the generators (atoms). `cBase` is `ℚ(x)`; `cPrim`, `cExp`, `cTan`, `cRad`, `cConst` add one
generator:

* `cPrim k b g`: `θ = arctan g` (`b = true`) or `θ = log g`, i.e. `θ′ = g′/(1 + g²)`, `g′/g`;
* `cExp k g`: `t = exp g`, `t′ = g′ t`;
* `cTan k g`: `u = tan(g/2)`, `u′ = g′ (1 + u²)/2`;
* `cRad k n c`: `yⁿ = c`;
* `cConst k`: a transcendental constant (`λ′ = 0`), e.g. `log 2`;

`g`, `c` are expressions (`ME`) in the generators already present, `k` is the atom of the new
one.

`Lev L c`: a realization of the description `c` in a differential field `L` — a model of the
codes together with the values of the atoms. `baseLev` (from `x′ = 1`) and `Lev.prim`, `Lev.exp`,
`Lev.tan`, `Lev.rad`, `Lev.const` build realizations from the natural hypotheses: the
differential equation of the new generator, and its transcendence (for a radical: its degree)
over the level below.

**`Lev.elementary`, `Lev.spec`**: in every realization, a candidate that passes `gCheck` is an
antiderivative of the integrand, which therefore has an elementary integral. One theorem for all
towers; the tool only has to produce the description and a candidate.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace GenAnti

open CPoly Curves.LT

universe u

/-- **The computable description of a tower.** -/
structure CLev where
  α : Type
  O : COps α
  atom : ℕ → α

/-- `ℚ(x)`: every atom is `x` until a generator takes its index. -/
def cBase : CLev := ⟨GFrac ℚ, O1, fun _ ↦ xc⟩

/-- One generator `t` with `t′ = w(t)`. -/
def cMono (k : ℕ) (c : CLev) (w : GPoly c.α) : CLev :=
  ⟨GFrac c.α, c.O.monomial w, fun i ↦ if i = k then tv c.O else lift c.O (c.atom i)⟩

/-- The derivative of `arctan g` or `log g`, as a code. -/
def primCode (c : CLev) (b : Bool) (g : ME) : c.α :=
  if b then c.O.mul (c.O.deriv (g.comp c.O c.atom))
    (c.O.inv (c.O.add c.O.one (c.O.mul (g.comp c.O c.atom) (g.comp c.O c.atom))))
  else c.O.mul (c.O.deriv (g.comp c.O c.atom)) (c.O.inv (g.comp c.O c.atom))

/-- `θ = arctan g` or `log g`. -/
def cPrim (k : ℕ) (b : Bool) (g : ME) (c : CLev) : CLev := cMono k c [primCode c b g]

/-- `t = exp g`. -/
def cExp (k : ℕ) (g : ME) (c : CLev) : CLev :=
  cMono k c [c.O.zero, c.O.deriv (g.comp c.O c.atom)]

/-- `u = tan(g/2)`. -/
def cTan (k : ℕ) (g : ME) (c : CLev) : CLev :=
  cMono k c [c.O.mul (ratCode c.O (1 / 2)) (c.O.deriv (g.comp c.O c.atom)), c.O.zero,
    c.O.mul (ratCode c.O (1 / 2)) (c.O.deriv (g.comp c.O c.atom))]

/-- A transcendental constant. -/
def cConst (k : ℕ) (c : CLev) : CLev := cMono k c []

/-- `yⁿ = e`. -/
def cRad (k n : ℕ) (e : ME) (c : CLev) : CLev :=
  ⟨GPoly c.α, c.O.algExt (radP c.O n (e.comp c.O c.atom)),
    fun i ↦ if i = k then [c.O.zero, c.O.one] else [c.atom i]⟩

variable {L : Type u} [Field L] [Differential L] [CharZero L]

/-- **A realization of a description** in a differential field: a model of the codes and the
values of the atoms. -/
structure Lev (L : Type u) [Field L] [Differential L] [CharZero L] (c : CLev) where
  M : CField c.α L c.O
  g : ℕ → L
  hatom : ∀ i, M.sem (c.atom i) = g i

/-- **The realization of `ℚ(x)`** from `x′ = 1`. -/
noncomputable def baseLev (x : L) (hx : x′ = 1) : Lev L cBase :=
  ⟨xMod x hx, fun _ ↦ x, fun _ ↦ sem_xc x hx⟩

namespace Lev

variable {c : CLev} (l : Lev L c)

/-- The value of an expression in a realization. -/
lemma sem_comp' (e : ME) : l.M.sem (e.comp c.O c.atom) = e.ev l.g :=
  sem_comp l.M c.atom l.g l.hatom e

/-- **One more generator** with `t′ = w(t)`, transcendental over the level. -/
noncomputable def mono (k : ℕ) (w : GPoly c.α) (t : L)
    (ht : t′ = (GPoly.toPoly l.M w).eval t)
    (htr : ∀ p : GPoly c.α, (GPoly.toPoly l.M p).eval t = 0 → GPoly.toPoly l.M p = 0) :
    Lev L (cMono k c w) :=
  ⟨stepMod l.M w t ht htr, fun i ↦ if i = k then t else l.g i, fun i ↦ by
    change (stepMod l.M w t ht htr).sem (if i = k then tv c.O else lift c.O (c.atom i)) = _
    split_ifs with h
    · exact sem_tv l.M w t ht htr
    · exact (sem_lift l.M w t ht htr _).trans (l.hatom i)⟩

lemma sem_primCode (b : Bool) (g : ME) :
    l.M.sem (primCode c b g) =
      if b then (g.ev l.g)′ / (1 + g.ev l.g ^ 2) else (g.ev l.g)′ / g.ev l.g := by
  unfold primCode
  split_ifs with hb
  · rw [l.M.sem_mul, l.M.sem_inv, l.M.sem_add, l.M.sem_mul, l.M.sem_one, l.M.sem_deriv,
      l.sem_comp', div_eq_mul_inv, sq]
  · rw [l.M.sem_mul, l.M.sem_inv, l.M.sem_deriv, l.sem_comp', div_eq_mul_inv]

/-- **`θ = arctan g`** (`b = true`: `θ′ = g′/(1 + g²)`) **or `θ = log g`** (`θ′ = g′/g`),
transcendental over the level. -/
noncomputable def prim (k : ℕ) (b : Bool) (g : ME) (θ : L)
    (hθ : θ′ = if b then (g.ev l.g)′ / (1 + g.ev l.g ^ 2) else (g.ev l.g)′ / g.ev l.g)
    (htr : ∀ p : GPoly c.α, (GPoly.toPoly l.M p).eval θ = 0 → GPoly.toPoly l.M p = 0) :
    Lev L (cPrim k b g c) :=
  l.mono k [primCode c b g] θ (by
    rw [hθ, ← l.sem_primCode b g]
    simp [GPoly.toPoly_cons]) htr

/-- **`t = exp g`**: `t′ = g′ t`, transcendental over the level. -/
noncomputable def exp (k : ℕ) (g : ME) (t : L) (ht : t′ = (g.ev l.g)′ * t)
    (htr : ∀ p : GPoly c.α, (GPoly.toPoly l.M p).eval t = 0 → GPoly.toPoly l.M p = 0) :
    Lev L (cExp k g c) :=
  l.mono k [c.O.zero, c.O.deriv (g.comp c.O c.atom)] t (by
    rw [ht]
    simp [GPoly.toPoly_cons, l.M.sem_zero, l.M.sem_deriv, l.sem_comp']) htr

/-- **`u = tan(g/2)`**: `u′ = g′ (1 + u²)/2`, transcendental over the level. -/
noncomputable def tan (k : ℕ) (g : ME) (u : L) (hu : u′ = (g.ev l.g)′ * (1 + u ^ 2) / 2)
    (htr : ∀ p : GPoly c.α, (GPoly.toPoly l.M p).eval u = 0 → GPoly.toPoly l.M p = 0) :
    Lev L (cTan k g c) :=
  l.mono k _ u (by
    rw [hu]
    simp [GPoly.toPoly_cons, l.M.sem_zero, l.M.sem_mul, l.M.sem_deriv, l.sem_comp', sem_ratCode]
    ring) htr

/-- **A transcendental constant** `λ′ = 0`. -/
noncomputable def const (k : ℕ) (lam : L) (hlam : lam′ = 0)
    (htr : ∀ p : GPoly c.α, (GPoly.toPoly l.M p).eval lam = 0 → GPoly.toPoly l.M p = 0) :
    Lev L (cConst k c) :=
  l.mono k [] lam (by rw [hlam]; simp) htr

/-- **A radical** `yⁿ = e` of degree `n` over the level. -/
noncomputable def rad (k n : ℕ) (hn : 0 < n) (e : ME) (y : L) (hy : y ^ n = e.ev l.g)
    (hmin : ∀ p : GPoly c.α, (GPoly.toPoly l.M p).natDegree < n →
      (GPoly.toPoly l.M p).eval y = 0 → GPoly.toPoly l.M p = 0) :
    Lev L (cRad k n e c) :=
  ⟨radMod l.M n hn (e.comp c.O c.atom) y (by rw [hy, l.sem_comp']) hmin,
    fun i ↦ if i = k then y else l.g i, fun i ↦ by
      change (radMod l.M n hn (e.comp c.O c.atom) y _ hmin).sem
        (if i = k then [c.O.zero, c.O.one] else [c.atom i]) = _
      rw [sem_radMod]
      split_ifs with h
      · simp [GPoly.toPoly_cons, l.M.sem_zero, l.M.sem_one]
      · simp [GPoly.toPoly_cons, l.hatom i]⟩

/-- **In every realization, a candidate that passes the check is an antiderivative.** -/
theorem spec (A : GAnti) (e : ME) (h : gCheck c.O c.atom A e = true) :
    e.ev l.g = (A.v.ev l.g)′ +
        (A.logs.map fun cu ↦ cu.1.ev l.g * logDeriv (cu.2.ev l.g)).sum +
        (A.rs.map fun t ↦ t.1.ev l.g * ((t.2.2.2.ev l.g)′ *
          (aeval (t.2.2.2.ev l.g) (toPoly t.2.1) /
            aeval (t.2.2.2.ev l.g) (toPoly t.2.2.1)))).sum :=
  (gCheck_spec l.M c.atom l.g l.hatom A e h).1

/-- **In every realization, a checked candidate proves that the integral is elementary.** -/
theorem elementary (A : GAnti) (e : ME) (h : gCheck c.O c.atom A e = true) :
    HasElementaryIntegral (e.ev l.g) :=
  gCheck_elementary l.M c.atom l.g l.hatom A e h

end Lev

end GenAnti
