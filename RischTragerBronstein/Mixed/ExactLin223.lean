import RischTragerBronstein.Mixed.FrontNKP193

/-!
# (a223) A curve of degree one in the top generator: the proposed antiderivative checked in `K(Y)`

Let `K ⊆ L` be differential fields, `t ∈ L` transcendental over `K` with `t′ = w₀ + w₁ t`
(`w₀, w₁ ∈ K`: a logarithm or an exponential over `K`), and `θ ∈ L` with
`A₀(θ) + A₁(θ) t = 0`, `A₀, A₁ ∈ K[Y]` coprime (a Bezout identity, checked). Then

* `θ` is **transcendental over `K`** (otherwise `t = −A₀(θ)/A₁(θ)` would be algebraic over `K`):
  a polynomial of `K[Y]` that is not zero does not vanish at `θ`;
* `θ′ = Gn(θ)/Gd(θ)` with `Gd = A₀_Y A₁ − A₁_Y A₀`,
  `Gn = −(A₀^δ A₁ − A₁^δ A₀ + w₀ A₁² − w₁ A₀ A₁)`;
* every element `∑ⱼ cⱼ(t) θʲ`, `cⱼ ∈ K(t)`, is a quotient of two polynomials in `θ` over `K`
  (`t = −A₀(θ)/A₁(θ)`), computed by `yfr`.

So the identity `Nu(θ)/De(θ) = Hn(θ)/Hd(θ) + ∑ c U(θ)′/U(θ) + ∑ (Wn(θ)/Wd(θ))′` (`Hn/Hd` a
remainder, `0` for an antiderivative) is checked by arithmetic in `K[Y]` alone (`linChk`): the difference, a quotient of two polynomials, has a numerator that is
the zero polynomial and a denominator that is not. No inverse modulo the curve and no arithmetic
in `K(t)` is needed (a193's `nkSubC` with `zeroModR`, `invModU` took 35 s on
`y³ + y = x + eˣ`; this check takes milliseconds), and there is no condition on the places of
the curve.

* `linChk`, **`lin_eq`**: the abstract statement;
* `exLin`, **`MTower.lin_eq`**: over a tower, for the curve `∑ pᵢ(t) Yⁱ` with `pᵢ` of degree
  at most one in the top generator `t` (the leading coefficient may contain `t`: the curve
  need not be monic).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

namespace L223

section Codes

variable {α : Type} (O : COps α)

/-- `Gd = A₀_Y A₁ − A₁_Y A₀`. -/
def gd (A0 A1 : GPoly α) : GPoly α :=
  GPoly.sub O (GPoly.mul O (GPoly.derivX O A0) A1) (GPoly.mul O (GPoly.derivX O A1) A0)

/-- `Gn = −(A₀^δ A₁ − A₁^δ A₀ + w₀ A₁² − w₁ A₀ A₁)`. -/
def gn (wl A0 A1 : GPoly α) : GPoly α :=
  GPoly.neg O (GPoly.add O
    (GPoly.sub O (GPoly.mul O (GPoly.mapD O A0) A1) (GPoly.mul O (GPoly.mapD O A1) A0))
    (GPoly.sub O (GPoly.mul O [wl.getD 0 O.zero] (GPoly.mul O A1 A1))
      (GPoly.mul O [wl.getD 1 O.zero] (GPoly.mul O A0 A1))))

/-- `Gd · (X(θ))′` as a polynomial in `θ`. -/
def dl (Gd Gn X : GPoly α) : GPoly α :=
  GPoly.add O (GPoly.mul O (GPoly.mapD O X) Gd) (GPoly.mul O (GPoly.derivX O X) Gn)

/-- A quotient of two polynomials in `Y`. -/
abbrev Fr (α : Type) := GPoly α × GPoly α

def fadd (p q : Fr α) : Fr α :=
  (GPoly.add O (GPoly.mul O p.1 q.2) (GPoly.mul O q.1 p.2), GPoly.mul O p.2 q.2)

def fsub (p q : Fr α) : Fr α :=
  (GPoly.sub O (GPoly.mul O p.1 q.2) (GPoly.mul O q.1 p.2), GPoly.mul O p.2 q.2)

def fmul (p q : Fr α) : Fr α := (GPoly.mul O p.1 q.1, GPoly.mul O p.2 q.2)

def fdiv (p q : Fr α) : Fr α := (GPoly.mul O p.1 q.2, GPoly.mul O p.2 q.1)

/-- The derivative of a quotient. -/
def fder (Gd Gn : GPoly α) (p : Fr α) : Fr α :=
  (GPoly.sub O (GPoly.mul O (dl O Gd Gn p.1) p.2) (GPoly.mul O p.1 (dl O Gd Gn p.2)),
    GPoly.mul O (GPoly.mul O p.2 p.2) Gd)

/-- A polynomial in `t` over `K` as a quotient of polynomials in `Y` (`t = −A₀/A₁`). -/
def tfr (A0 A1 : GPoly α) : GPoly α → Fr α
  | [] => ([], [O.one])
  | a :: q =>
    if q.isEmpty then ([a], [O.one])
    else
      let r := tfr A0 A1 q
      (GPoly.sub O (GPoly.mul O [a] (GPoly.mul O r.2 A1)) (GPoly.mul O A0 r.1),
        GPoly.mul O r.2 A1)

/-- A quotient of two polynomials in `t` as a quotient of polynomials in `Y`. -/
def cfr (A0 A1 : GPoly α) (c : GPoly α × GPoly α) : Fr α :=
  fdiv O (tfr O A0 A1 c.1) (tfr O A0 A1 c.2)

/-- A polynomial in `Y` with coefficients in `K(t)` as a quotient of polynomials in `Y`. -/
def yfr (A0 A1 : GPoly α) : List (GPoly α × GPoly α) → Fr α
  | [] => ([], [O.one])
  | c :: r => fadd O (cfr O A0 A1 c) (fmul O ([O.zero, O.one], [O.one]) (yfr A0 A1 r))

/-- Subtract `c U′/U`. -/
def subLog (Gd Gn A0 A1 : GPoly α) (acc : Fr α) (cU : ℚ × List (GPoly α × GPoly α)) : Fr α :=
  fsub O acc (fmul O ([P193.qC O cU.1], [O.one])
    (fdiv O (fder O Gd Gn (yfr O A0 A1 cU.2)) (yfr O A0 A1 cU.2)))

/-- Subtract `(Wn/Wd)′`. -/
def subDer (Gd Gn A0 A1 : GPoly α) (acc : Fr α)
    (W : List (GPoly α × GPoly α) × List (GPoly α × GPoly α)) : Fr α :=
  fsub O acc (fder O Gd Gn (fdiv O (yfr O A0 A1 W.1) (yfr O A0 A1 W.2)))

/-- `Nu/De − Hn/Hd − ∑ c U′/U − ∑ (Wn/Wd)′` as a quotient of polynomials in `Y`. -/
def linRes (wl A0 A1 : GPoly α) (Nu De Hn Hd : List (GPoly α × GPoly α))
    (logs : List (ℚ × List (GPoly α × GPoly α)))
    (ders : List (List (GPoly α × GPoly α) × List (GPoly α × GPoly α))) : Fr α :=
  ders.foldl (subDer O (gd O A0 A1) (gn O wl A0 A1) A0 A1)
    (logs.foldl (subLog O (gd O A0 A1) (gn O wl A0 A1) A0 A1)
      (fsub O (fdiv O (yfr O A0 A1 Nu) (yfr O A0 A1 De))
        (fdiv O (yfr O A0 A1 Hn) (yfr O A0 A1 Hd))))

/-- **The check**: `t′` of degree at most one in `t`; `A₀`, `A₁` coprime (the Bezout identity of
`egcd`, checked); `Gd ≠ 0`; the denominators not zero; the difference zero. -/
def linChk (wl A0 A1 : GPoly α) (Nu De Hn Hd : List (GPoly α × GPoly α))
    (logs : List (ℚ × List (GPoly α × GPoly α)))
    (ders : List (List (GPoly α × GPoly α) × List (GPoly α × GPoly α))) : Bool :=
  let e := GPoly.egcd O A0 A1
  let c := (GPoly.trim O e.1).getD 0 O.zero
  let R := linRes O wl A0 A1 Nu De Hn Hd logs ders
  decide (wl.length ≤ 2) && !O.isZero c &&
    GPoly.isZero O (GPoly.sub O (GPoly.add O (GPoly.mul O e.2.1 A0) (GPoly.mul O e.2.2 A1)) [c]) &&
    !GPoly.isZero O (gd O A0 A1) && !GPoly.isZero O (yfr O A0 A1 De).2 &&
    !GPoly.isZero O (yfr O A0 A1 Hd).2 &&
    ders.all (fun W ↦ !GPoly.isZero O (yfr O A0 A1 W.2).2) &&
    GPoly.isZero O R.1 && !GPoly.isZero O R.2

end Codes

section Sem

variable {α : Type} {O : COps α} {K L : Type*} [Field K] [Field L] [Algebra K L]
  [Differential K] [Differential L] [CharZero K]
  (hcomm : ∀ z : K, (algebraMap K L z)′ = algebraMap K L z′) (M : CField α K O) (θ t : L)

/-- The value at `θ`. -/
noncomputable def ε (p : GPoly α) : L := aeval θ (GPoly.toPoly M p)

/-- The value at `t`. -/
noncomputable def τ (p : GPoly α) : L := aeval t (GPoly.toPoly M p)

/-- The value of a quotient. -/
noncomputable def V (q : Fr α) : L := ε M θ q.1 / ε M θ q.2

/-- The value of a coefficient in `K(t)`. -/
noncomputable def cval (c : GPoly α × GPoly α) : L := τ M t c.1 / τ M t c.2

/-- The value of a polynomial in `θ` with coefficients in `K(t)`. -/
noncomputable def valY (l : List (GPoly α × GPoly α)) : L :=
  l.foldr (fun c acc ↦ cval M t c + θ * acc) 0

lemma valY_nil : valY M θ t [] = 0 := rfl

lemma valY_cons (c : GPoly α × GPoly α) (l : List (GPoly α × GPoly α)) :
    valY M θ t (c :: l) = cval M t c + θ * valY M θ t l := rfl

@[simp] lemma ε_add (p q : GPoly α) : ε M θ (GPoly.add O p q) = ε M θ p + ε M θ q := by
  simp [ε]

@[simp] lemma ε_sub (p q : GPoly α) : ε M θ (GPoly.sub O p q) = ε M θ p - ε M θ q := by
  simp [ε]

@[simp] lemma ε_mul (p q : GPoly α) : ε M θ (GPoly.mul O p q) = ε M θ p * ε M θ q := by
  simp [ε]

@[simp] lemma ε_neg (p : GPoly α) : ε M θ (GPoly.neg O p) = -ε M θ p := by
  simp [ε]

@[simp] lemma ε_nil : ε M θ ([] : GPoly α) = 0 := by simp [ε]

@[simp] lemma ε_cons (a : α) (p : GPoly α) :
    ε M θ (a :: p) = algebraMap K L (M.sem a) + θ * ε M θ p := by
  simp [ε]

@[simp] lemma τ_nil : τ M t ([] : GPoly α) = 0 := by simp [τ]

@[simp] lemma τ_cons (a : α) (p : GPoly α) :
    τ M t (a :: p) = algebraMap K L (M.sem a) + t * τ M t p := by
  simp [τ]

lemma ε_one : ε M θ [O.one] = 1 := by simp [M.sem_one]

lemma ε_Y : ε M θ [O.zero, O.one] = θ := by simp [M.sem_one, M.sem_zero]

include hcomm in
lemma deriv_ε (p : GPoly α) :
    (ε M θ p)′ = ε M θ (GPoly.mapD O p) + ε M θ (GPoly.derivX O p) * θ′ := by
  rw [ε, deriv_aeval_coeff hcomm θ, ε, ε, GPoly.toPoly_mapD, GPoly.toPoly_derivX]

lemma V_fmul (p q : Fr α) : V M θ (fmul O p q) = V M θ p * V M θ q := by
  simp only [V, fmul, ε_mul]
  rw [mul_div_mul_comm]

lemma V_fdiv (p q : Fr α) : V M θ (fdiv O p q) = V M θ p / V M θ q := by
  simp only [V, fdiv, ε_mul]
  rw [div_div_div_eq]

lemma V_fadd (p q : Fr α) (hp : ε M θ p.2 ≠ 0) (hq : ε M θ q.2 ≠ 0) :
    V M θ (fadd O p q) = V M θ p + V M θ q := by
  simp only [V, fadd, ε_mul, ε_add]
  field_simp

lemma V_fsub (p q : Fr α) (hp : ε M θ p.2 ≠ 0) (hq : ε M θ q.2 ≠ 0) :
    V M θ (fsub O p q) = V M θ p - V M θ q := by
  simp only [V, fsub, ε_mul, ε_sub]
  field_simp

/-- The hypotheses on `θ` that the check establishes. -/
structure Hyp (A0 A1 Gd Gn : GPoly α) : Prop where
  a1 : ε M θ A1 ≠ 0
  rel : ε M θ A0 + ε M θ A1 * t = 0
  inj : ∀ p : GPoly α, GPoly.isZero O p = false → ε M θ p ≠ 0
  gd : ε M θ Gd ≠ 0
  dθ : θ′ * ε M θ Gd = ε M θ Gn

variable {A0 A1 Gd Gn : GPoly α} (H : Hyp M θ t A0 A1 Gd Gn)

include H in
lemma V_tfr : ∀ p : GPoly α, ε M θ (tfr O A0 A1 p).2 ≠ 0 ∧ V M θ (tfr O A0 A1 p) = τ M t p
  | [] => by simp [tfr, V, M.sem_one]
  | a :: q => by
    obtain ⟨h2, hv⟩ := V_tfr q
    unfold tfr
    by_cases hq : q.isEmpty = true
    · rw [if_pos hq]
      obtain rfl : q = [] := List.isEmpty_iff.mp hq
      simp [V, M.sem_one]
    · rw [if_neg hq]
      have ha1 := H.a1
      have hrel := H.rel
      refine ⟨by simp only [ε_mul]; exact mul_ne_zero h2 ha1, ?_⟩
      rw [τ_cons, ← hv]
      simp only [V, ε_mul, ε_sub, ε_cons, ε_nil, mul_zero, add_zero]
      rw [div_eq_iff (mul_ne_zero h2 ha1)]
      have e2 : (algebraMap K L (M.sem a) +
          t * (ε M θ (tfr O A0 A1 q).1 / ε M θ (tfr O A0 A1 q).2)) *
            (ε M θ (tfr O A0 A1 q).2 * ε M θ A1) =
          algebraMap K L (M.sem a) * (ε M θ (tfr O A0 A1 q).2 * ε M θ A1) +
            t * ε M θ (tfr O A0 A1 q).1 * ε M θ A1 := by
        field_simp
      rw [e2]
      linear_combination (-ε M θ (tfr O A0 A1 q).1) * hrel

include H in
lemma V_cfr (c : GPoly α × GPoly α) : V M θ (cfr O A0 A1 c) = cval M t c := by
  rw [cfr, V_fdiv, (V_tfr M θ t H c.1).2, (V_tfr M θ t H c.2).2, cval]

include H in
lemma V_yfr : ∀ l : List (GPoly α × GPoly α), ε M θ (yfr O A0 A1 l).2 ≠ 0 →
    V M θ (yfr O A0 A1 l) = valY M θ t l
  | [], _ => by simp [yfr, V, valY_nil, M.sem_one]
  | c :: r, h => by
    have h' : ε M θ (cfr O A0 A1 c).2 * (ε M θ [O.one] * ε M θ (yfr O A0 A1 r).2) ≠ 0 := by
      simpa only [yfr, fadd, fmul, ε_mul] using h
    have hc := left_ne_zero_of_mul h'
    have hr := right_ne_zero_of_mul (right_ne_zero_of_mul h')
    have hm : ε M θ (fmul O ([O.zero, O.one], [O.one]) (yfr O A0 A1 r)).2 ≠ 0 := by
      simpa only [fmul, ε_mul] using right_ne_zero_of_mul h'
    rw [yfr, V_fadd M θ _ _ hc hm, V_fmul, V_cfr M θ t H, V_yfr r hr, valY_cons]
    congr 1
    rw [V, ε_Y, ε_one, div_one]

include hcomm H in
lemma ε_dl (X : GPoly α) : ε M θ (dl O Gd Gn X) = (ε M θ X)′ * ε M θ Gd := by
  rw [dl, ε_add, ε_mul, ε_mul, deriv_ε hcomm M θ X, ← H.dθ]
  ring

include hcomm H in
lemma V_fder (p : Fr α) (hp : ε M θ p.2 ≠ 0) : V M θ (fder O Gd Gn p) = (V M θ p)′ := by
  have hg := H.gd
  simp only [V, fder, ε_mul, ε_sub, ε_dl hcomm M θ t H]
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

/-- The value of the proposed logarithmic part. -/
noncomputable def logsS (logs : List (ℚ × List (GPoly α × GPoly α))) : L :=
  (logs.map fun cU ↦ (cU.1 : L) * logDeriv (valY M θ t cU.2)).sum

/-- The value of the proposed rational part. -/
noncomputable def dersS
    (ders : List (List (GPoly α × GPoly α) × List (GPoly α × GPoly α))) : L :=
  (ders.map fun W ↦ (valY M θ t W.1 / valY M θ t W.2)′).sum

include hcomm H in
lemma subLogs_spec : ∀ (logs : List (ℚ × List (GPoly α × GPoly α))) (acc : Fr α),
    ε M θ (logs.foldl (subLog O Gd Gn A0 A1) acc).2 ≠ 0 →
    ε M θ acc.2 ≠ 0 ∧
      V M θ acc = V M θ (logs.foldl (subLog O Gd Gn A0 A1) acc) + logsS M θ t logs
  | [], acc, h => ⟨h, by simp [logsS]⟩
  | cU :: l, acc, h => by
    obtain ⟨h2, e⟩ := subLogs_spec l (subLog O Gd Gn A0 A1 acc cU) h
    have h2' : ε M θ acc.2 * (ε M θ [O.one] *
        ((ε M θ (yfr O A0 A1 cU.2).2 * ε M θ (yfr O A0 A1 cU.2).2 * ε M θ Gd) *
          ε M θ (yfr O A0 A1 cU.2).1)) ≠ 0 := by
      simpa only [subLog, fsub, fmul, fdiv, fder, ε_mul] using h2
    have ha := left_ne_zero_of_mul h2'
    have hu2 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (right_ne_zero_of_mul (right_ne_zero_of_mul h2'))))
    have hX : ε M θ (fmul O ([P193.qC O cU.1], [O.one])
        (fdiv O (fder O Gd Gn (yfr O A0 A1 cU.2)) (yfr O A0 A1 cU.2))).2 ≠ 0 := by
      simpa only [fmul, fdiv, fder, ε_mul] using right_ne_zero_of_mul h2'
    refine ⟨ha, ?_⟩
    rw [List.foldl_cons] at *
    have e2 : V M θ (subLog O Gd Gn A0 A1 acc cU) =
        V M θ acc - (cU.1 : L) * logDeriv (valY M θ t cU.2) := by
      rw [subLog, V_fsub M θ _ _ ha hX, V_fmul, V_fdiv, V_fder hcomm M θ t H _ hu2,
        V_yfr M θ t H _ hu2, logDeriv]
      congr 1
      congr 1
      rw [V, ε_cons, ε_nil, mul_zero, add_zero, ε_one, div_one,
        sem_qC O M cU.1]
      simp
    rw [logsS, List.map_cons, List.sum_cons, ← logsS, add_left_comm, ← e, e2]
    ring

include hcomm H in
lemma subDers_spec : ∀ (ders : List (List (GPoly α × GPoly α) × List (GPoly α × GPoly α)))
    (acc : Fr α), (∀ W ∈ ders, ε M θ (yfr O A0 A1 W.2).2 ≠ 0) →
    ε M θ (ders.foldl (subDer O Gd Gn A0 A1) acc).2 ≠ 0 →
    ε M θ acc.2 ≠ 0 ∧
      V M θ acc = V M θ (ders.foldl (subDer O Gd Gn A0 A1) acc) + dersS M θ t ders
  | [], acc, _, h => ⟨h, by simp [dersS]⟩
  | W :: l, acc, hW, h => by
    obtain ⟨h2, e⟩ := subDers_spec l (subDer O Gd Gn A0 A1 acc W)
      (fun W' hW' ↦ hW W' (List.mem_cons_of_mem _ hW')) h
    have hd := hW W List.mem_cons_self
    have h2' : ε M θ acc.2 * ((ε M θ (yfr O A0 A1 W.1).2 * ε M θ (yfr O A0 A1 W.2).1) *
        (ε M θ (yfr O A0 A1 W.1).2 * ε M θ (yfr O A0 A1 W.2).1) * ε M θ Gd) ≠ 0 := by
      simpa only [subDer, fsub, fdiv, fder, ε_mul] using h2
    have ha := left_ne_zero_of_mul h2'
    have hq := left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul h2'))
    have hn := left_ne_zero_of_mul hq
    have hX : ε M θ (fder O Gd Gn (fdiv O (yfr O A0 A1 W.1) (yfr O A0 A1 W.2))).2 ≠ 0 := by
      simpa only [fdiv, fder, ε_mul] using right_ne_zero_of_mul h2'
    have hq' : ε M θ (fdiv O (yfr O A0 A1 W.1) (yfr O A0 A1 W.2)).2 ≠ 0 := by
      simpa only [fdiv, ε_mul] using hq
    refine ⟨ha, ?_⟩
    rw [List.foldl_cons] at *
    have e2 : V M θ (subDer O Gd Gn A0 A1 acc W) =
        V M θ acc - (valY M θ t W.1 / valY M θ t W.2)′ := by
      rw [subDer, V_fsub M θ _ _ ha hX, V_fder hcomm M θ t H _ hq', V_fdiv,
        V_yfr M θ t H _ hn, V_yfr M θ t H _ hd]
    rw [dersS, List.map_cons, List.sum_cons, ← dersS, add_left_comm, ← e, e2]
    ring

lemma τ_two (wl : GPoly α) (h : wl.length ≤ 2) :
    τ M t wl = algebraMap K L (M.sem (wl.getD 0 O.zero)) +
      algebraMap K L (M.sem (wl.getD 1 O.zero)) * t := by
  match wl, h with
  | [], _ => simp [M.sem_zero]
  | [a], _ => simp [M.sem_zero]
  | [a, b], _ => simp [mul_comm]
  | _ :: _ :: _ :: _, h => simp at h

include hcomm in
/-- **The check establishes the hypotheses**: `θ` is transcendental over `K` and
`θ′ Gd(θ) = Gn(θ)`. -/
theorem hyp_of_chk (htr : Transcendental K t) (wl A0 A1 : GPoly α)
    (ht : t′ = τ M t wl) (hrel : ε M θ A0 + ε M θ A1 * t = 0) (hwl : wl.length ≤ 2)
    (u v : GPoly α) (c : α) (hc : O.isZero c = false)
    (hbez : GPoly.isZero O
      (GPoly.sub O (GPoly.add O (GPoly.mul O u A0) (GPoly.mul O v A1)) [c]) = true)
    (hgd : GPoly.isZero O (gd O A0 A1) = false) :
    Hyp M θ t A0 A1 (gd O A0 A1) (gn O wl A0 A1) := by
  have hc' : M.sem c ≠ 0 := fun h0 ↦ by
    rw [(M.isZero_iff c).mpr h0] at hc; cases hc
  have hb : ε M θ u * ε M θ A0 + ε M θ v * ε M θ A1 = algebraMap K L (M.sem c) := by
    have h0 := (GPoly.isZero_iff M _).mp hbez
    have h1 : ε M θ (GPoly.sub O (GPoly.add O (GPoly.mul O u A0) (GPoly.mul O v A1)) [c]) = 0 := by
      rw [ε, h0, map_zero]
    simp only [ε_sub, ε_add, ε_mul, ε_cons, ε_nil, mul_zero, add_zero] at h1
    exact sub_eq_zero.mp h1
  have ha1 : ε M θ A1 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul, add_zero] at hrel
    rw [h0, hrel, mul_zero, mul_zero, add_zero] at hb
    exact hc' ((algebraMap K L).injective (by rw [← hb, map_zero]))
  have hθtr : Transcendental K θ := by
    intro halg
    have hA : Algebra.IsAlgebraic K K⟮θ⟯ := isAlgebraic_adjoin_simple halg.isIntegral
    have hmem : ∀ p : GPoly α, ε M θ p ∈ K⟮θ⟯ := fun p ↦ by
      rw [ε, aeval_eq_sum_range]
      exact sum_mem fun i _ ↦
        (K⟮θ⟯).toSubalgebra.smul_mem (pow_mem (mem_adjoin_simple_self K θ) i) _
    have htm : t ∈ K⟮θ⟯ := by
      have : t = -ε M θ A0 / ε M θ A1 := by
        rw [eq_div_iff ha1]
        linear_combination hrel
      rw [this]
      exact div_mem (neg_mem (hmem A0)) (hmem A1)
    have h1 : IsAlgebraic K (⟨t, htm⟩ : K⟮θ⟯) := Algebra.IsAlgebraic.isAlgebraic _
    exact htr ((isAlgebraic_algebraMap_iff (algebraMap K⟮θ⟯ L).injective).mpr h1)
  have hinj : ∀ p : GPoly α, GPoly.isZero O p = false → ε M θ p ≠ 0 := fun p hp h0 ↦ by
    have : GPoly.toPoly M p = 0 := (transcendental_iff.mp hθtr) _ h0
    rw [(GPoly.isZero_iff M p).mpr this] at hp
    cases hp
  refine ⟨ha1, hrel, hinj, hinj _ hgd, ?_⟩
  have hd := congrArg (fun z : L ↦ z′) hrel
  simp only [map_add, Derivation.leibniz, smul_eq_mul, map_zero] at hd
  rw [deriv_ε hcomm M θ A0, deriv_ε hcomm M θ A1, ht, τ_two M t wl hwl] at hd
  simp only [gd, gn, ε_sub, ε_add, ε_mul, ε_neg, ε_cons, ε_nil, mul_zero, add_zero]
  linear_combination ε M θ A1 * hd -
    (ε M θ (GPoly.mapD O A1) + ε M θ (GPoly.derivX O A1) * θ′ +
      ε M θ A1 * algebraMap K L (M.sem (wl.getD 1 O.zero))) * hrel

include hcomm in
/-- **The check is sound**:
`Nu(θ)/De(θ) = Hn(θ)/Hd(θ) + ∑ c U(θ)′/U(θ) + ∑ (Wn(θ)/Wd(θ))′`. -/
theorem lin_eq (htr : Transcendental K t) (wl A0 A1 : GPoly α)
    (ht : t′ = τ M t wl) (hrel : ε M θ A0 + ε M θ A1 * t = 0)
    (Nu De Hn Hd : List (GPoly α × GPoly α)) (logs : List (ℚ × List (GPoly α × GPoly α)))
    (ders : List (List (GPoly α × GPoly α) × List (GPoly α × GPoly α)))
    (hchk : linChk O wl A0 A1 Nu De Hn Hd logs ders = true) :
    valY M θ t Nu / valY M θ t De =
      valY M θ t Hn / valY M θ t Hd + (logsS M θ t logs + dersS M θ t ders) := by
  unfold linChk at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hwl, hc⟩, hbez⟩, hgd⟩, hDe⟩, hHd⟩, hW⟩, hR1⟩, hR2⟩ := hchk
  have H := hyp_of_chk hcomm M θ t htr wl A0 A1 ht hrel hwl _ _ _ hc hbez hgd
  have hR2' := H.inj _ hR2
  unfold linRes at hR1 hR2'
  obtain ⟨h3, e3⟩ := subDers_spec hcomm M θ t H ders _
    (fun W hW' ↦ H.inj _ (hW W hW')) hR2'
  obtain ⟨h4, e4⟩ := subLogs_spec hcomm M θ t H logs _ h3
  have h4' : ε M θ (yfr O A0 A1 Nu).2 * ε M θ (yfr O A0 A1 De).1 *
      (ε M θ (yfr O A0 A1 Hn).2 * ε M θ (yfr O A0 A1 Hd).1) ≠ 0 := by
    simpa only [fsub, fdiv, ε_mul] using h4
  have hNu := left_ne_zero_of_mul (left_ne_zero_of_mul h4')
  have hHn := left_ne_zero_of_mul (right_ne_zero_of_mul h4')
  have hF : ε M θ (fdiv O (yfr O A0 A1 Nu) (yfr O A0 A1 De)).2 ≠ 0 := by
    simpa only [fdiv, ε_mul] using left_ne_zero_of_mul h4'
  have hH : ε M θ (fdiv O (yfr O A0 A1 Hn) (yfr O A0 A1 Hd)).2 ≠ 0 := by
    simpa only [fdiv, ε_mul] using right_ne_zero_of_mul h4'
  have hz : V M θ (ders.foldl (subDer O (gd O A0 A1) (gn O wl A0 A1) A0 A1)
      (logs.foldl (subLog O (gd O A0 A1) (gn O wl A0 A1) A0 A1)
        (fsub O (fdiv O (yfr O A0 A1 Nu) (yfr O A0 A1 De))
          (fdiv O (yfr O A0 A1 Hn) (yfr O A0 A1 Hd))))) = 0 := by
    rw [V, ε, (GPoly.isZero_iff M _).mp hR1, map_zero, zero_div]
  rw [V_fsub M θ _ _ hF hH, V_fdiv, V_fdiv, V_yfr M θ t H Nu hNu,
    V_yfr M θ t H De (H.inj _ hDe), V_yfr M θ t H Hn hHn, V_yfr M θ t H Hd (H.inj _ hHd), e3,
    hz] at e4
  linear_combination e4

end Sem

end L223

section Tower

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- **The check over a tower**, for the curve `∑ pᵢ(t) Yⁱ` with every `pᵢ` of degree at most
one in the top generator `t`. -/
def exLin (m : ℕ) (Pp : List (GPoly (LC m))) (Nu De Hn Hd : GPoly (LC (m + 1)))
    (logs : List (ℚ × GPoly (LC (m + 1))))
    (ders : List (GPoly (LC (m + 1)) × GPoly (LC (m + 1)))) : Bool :=
  let O := MOr Fc ks m
  Pp.all (fun p ↦ decide (p.length ≤ 2)) &&
    L223.linChk O (wKC (MO Fc ks m) (ks m)) (Pp.map fun p ↦ p.getD 0 O.zero)
      (Pp.map fun p ↦ p.getD 1 O.zero) Nu De Hn Hd logs ders

end Tower

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

lemma toPoly_MPr223 (m : ℕ) (h : T.Tr m) (p : GPoly (LC m)) :
    GPoly.toPoly (T.MPr m h) p = GPoly.toPoly (T.MP m h) p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [GPoly.toPoly_cons, GPoly.toPoly_cons, ih, MPr_sem]

lemma τ_MPr (m : ℕ) (h : T.Tr m) (p : GPoly (LC m)) :
    L223.τ (T.MPr m h) (T.ts m) p = T.evP m p := by
  rw [L223.τ, T.toPoly_MPr223, T.aeval_toPoly (T.MP m h) (T.sem_MP m h)]

lemma cval_MPr (m : ℕ) (h1 : T.Tr (m + 1)) (c : LC (m + 1)) :
    L223.cval (T.MPr m h1.of_succ) (T.ts m) c = T.ev (m + 1) c := by
  unfold L223.cval
  rw [T.τ_MPr, T.τ_MPr]
  rfl

lemma valY_MPr (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (l : GPoly (LC (m + 1))) :
    L223.valY (T.MPr m h1.of_succ) θ (T.ts m) l = T.evθ m h1 θ l := by
  induction l with
  | nil => exact (by simp [evθ] : (0 : L) = T.evθ m h1 θ [])
  | cons a l ih =>
    have e : T.evθ m h1 θ (a :: l) = ((T.MPr (m + 1) h1).sem a : L) + θ * T.evθ m h1 θ l := by
      simp [evθ, GPoly.toPoly_cons]
    rw [e, ← ih]
    change L223.cval (T.MPr m h1.of_succ) (T.ts m) a +
      θ * L223.valY (T.MPr m h1.of_succ) θ (T.ts m) l = _
    rw [T.cval_MPr m h1 a, T.coe_sem_MPr]

lemma evP_two (m : ℕ) (h : T.Tr m) (p : GPoly (LC m)) (hp : p.length ≤ 2) :
    T.evP m p = T.ev m (p.getD 0 (MOr Fc ks m).zero) +
      T.ev m (p.getD 1 (MOr Fc ks m).zero) * T.ts m := by
  have h0 : T.ev m (MOr Fc ks m).zero = 0 := by
    rw [← T.coe_sem_MPr m h, (T.MPr m h).sem_zero]; rfl
  match p, hp with
  | [], _ => simp [evP, evPL, h0]
  | [a], _ => simp [evP, evPL, h0]
  | [a, b], _ => simp [evP, evPL, mul_comm]
  | _ :: _ :: _ :: _, hp => simp at hp

lemma lin_rel (m : ℕ) (h : T.Tr m) (θ : L) :
    ∀ Pp : List (GPoly (LC m)), (∀ p ∈ Pp, p.length ≤ 2) →
      L223.ε (T.MPr m h) θ (Pp.map fun p ↦ p.getD 0 (MOr Fc ks m).zero) +
        L223.ε (T.MPr m h) θ (Pp.map fun p ↦ p.getD 1 (MOr Fc ks m).zero) * T.ts m =
      ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i
  | [], _ => by
    simp only [List.map_nil, L223.ε_nil, zero_mul, add_zero, List.length_nil,
      Finset.range_zero, Finset.sum_empty]
  | p :: Pp, hp => by
    have ih := lin_rel m h θ Pp fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)
    have e2 := T.evP_two m h p (hp p List.mem_cons_self)
    rw [← T.coe_sem_MPr m h, ← T.coe_sem_MPr m h] at e2
    simp only [List.map_cons, L223.ε_cons, List.length_cons]
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [e2]
    have e3 : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * (θ ^ i * θ) =
        θ * ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e3]
    have a1 : (algebraMap (T.F m) L) ((T.MPr m h).sem (p.getD 0 (MOr Fc ks m).zero)) =
        (((T.MPr m h).sem (p.getD 0 (MOr Fc ks m).zero) : T.F m) : L) := rfl
    have a2 : (algebraMap (T.F m) L) ((T.MPr m h).sem (p.getD 1 (MOr Fc ks m).zero)) =
        (((T.MPr m h).sem (p.getD 1 (MOr Fc ks m).zero) : T.F m) : L) := rfl
    rw [a1, a2]
    linear_combination θ * ih

/-- **The checked identity on a curve of degree one in the top generator**:
`Nu(θ)/De(θ) = Hn(θ)/Hd(θ) + ∑ c U(θ)′/U(θ) + ∑ (Wn(θ)/Wd(θ))′` for every root `θ` of the curve
`∑ pᵢ(t) Yⁱ`. -/
theorem lin_eq (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (Pp : List (GPoly (LC m)))
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (Nu De Hn Hd : GPoly (LC (m + 1))) (logs : List (ℚ × GPoly (LC (m + 1))))
    (ders : List (GPoly (LC (m + 1)) × GPoly (LC (m + 1))))
    (hchk : exLin Fc ks m Pp Nu De Hn Hd logs ders = true) :
    T.evθ m h1 θ Nu / T.evθ m h1 θ De =
      T.evθ m h1 θ Hn / T.evθ m h1 θ Hd + (T.logsV m h1 θ logs + T.dersV m h1 θ ders) := by
  unfold exLin at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hlen, hchk⟩ := hchk
  have htr : Transcendental (T.F m) (T.ts m) := h1 m (Nat.lt_succ_self m)
  have ht : (T.ts m)′ = L223.τ (T.MPr m h1.of_succ) (T.ts m) (wKC (MO Fc ks m) (ks m)) := by
    rw [L223.τ, T.toPoly_MPr223, T.toPoly_wKC m h1.of_succ (T.lt_of_transcendental htr)]
    exact T.deriv_ts_aeval m
  have hrel := (T.lin_rel m h1.of_succ θ Pp hlen).trans hθ
  have key := L223.lin_eq (fun _ ↦ rfl) (T.MPr m h1.of_succ) θ (T.ts m) htr _ _ _ ht hrel
    Nu De Hn Hd logs ders hchk
  rw [T.valY_MPr m h1, T.valY_MPr m h1, T.valY_MPr m h1, T.valY_MPr m h1] at key
  rw [key, logsV, dersV]
  unfold L223.logsS L223.dersS
  congr 2
  · congr 1
    exact List.map_congr_left fun cU _ ↦
      congrArg (fun z ↦ (cU.1 : L) * logDeriv z) (T.valY_MPr m h1 θ cU.2)
  · congr 1
    exact List.map_congr_left fun W _ ↦
      congrArg₂ (fun a b : L ↦ (a / b)′) (T.valY_MPr m h1 θ W.1) (T.valY_MPr m h1 θ W.2)

/-- The identity without a remainder: the antiderivative. -/
theorem lin_eq0 (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (Pp : List (GPoly (LC m)))
    (hθ : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (Nu De : GPoly (LC (m + 1))) (logs : List (ℚ × GPoly (LC (m + 1))))
    (ders : List (GPoly (LC (m + 1)) × GPoly (LC (m + 1))))
    (hchk : exLin Fc ks m Pp Nu De [] [(MOr Fc ks (m + 1)).one] logs ders = true) :
    T.evθ m h1 θ Nu / T.evθ m h1 θ De = T.logsV m h1 θ logs + T.dersV m h1 θ ders := by
  have key := T.lin_eq m h1 θ Pp hθ Nu De [] [(MOr Fc ks (m + 1)).one] logs ders hchk
  have h0 : T.evθ m h1 θ [] = 0 := by simp [evθ]
  rw [key, h0, zero_div, zero_add]

end MTower

end Curves.MT
