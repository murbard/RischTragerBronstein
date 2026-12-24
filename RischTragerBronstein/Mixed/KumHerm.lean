import RischTragerBronstein.Mixed.KumSeriesPole

/-!
# A root over an exponential: the Hermite shift of a component (a220)

`θⁿ = A(t)`, `t = exp g` on top of a certified tower, a component `f = (B/D) θʲ` with any
denominator `D ∈ Fₘ[t]`. For `y = N/E` in `Fₘ(t)`,
`(y θʲ)′ = (y′ + (j/n)(A′/A) y) θʲ`, so with

`B/D − B₂/D₂ = y′ + (j/n)(A′/A) y`  (an identity of polynomials in `t`, `krShiftNum`)

`∫ (B/D) θʲ` is elementary iff `∫ (B₂/D₂) θʲ` is (`MTower.krShift_hei`): **no condition on
`gcd(n, deg A)`, on `gcd(j, n)`, on `A(0)`, on the shape of `D`**. `N`, `E`, `B₂`, `D₂` are
proposed by untrusted code (`krHPropose`: Hermite steps at a moving pole `t = τ` of any order, at
the zeros of `A` for any multiplicity and any `deg A`, then the polynomial part from the top
coefficient down by Risch equations one level down) and the identity is checked exactly. Then

* `B₂ = 0`: the integral is elementary (`y θʲ` is an antiderivative) — the **E side without
  `gcd(n, deg A) = 1`**, poles of order `≥ 3` at the zeros of `A`, towers of any height;
* `D₂ = (t − τ) D₁`: a213's residue criterion (`krPole_correct`) on the shifted component — the
  **poles of order `≥ 2` at a moving pole**.

When `D = c tᵏ Aˡ`, `gcd(n, deg A) = 1` and the residual of the proposal is `B₁/A ≠ 0`, the
proposal goes to a187's checker `krCert` (`krCert_correct`: either answer) when `l ≤ cl`, a
bound given by the caller: the proposer of a187 stopped at `l = 2`, `deg A = 1`, two levels.

The proposer reduces its codes by the unchecked candidate of `Mixed/MTRedFast.lean` (`rFU`):
with `redL` the second Hermite step of `1/(eˣ + log x)^{5/2}` took 21 s, with it 0.7 s.
Nothing in the statements depends on the proposer: `krHAuto_correct` holds for any `j`
(`j = 0` included), any `n > 0` with the cyclotomic hypothesis of a182.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX IntermediateField

universe u

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- **The numerator of the shift identity** `B/D − B₂/D₂ = (N/E)′ + (j/n)(A′/A)(N/E)` over
`D D₂ E² A`: `(B D₂ − B₂ D) E² A − D D₂ ((N′ E − N E′) A + (j/n) A′ N E)`; straight-line
polynomial arithmetic in `t`. -/
def krShiftNum (m n j : ℕ) (A B D B2 D2 N E : GPoly (LC m)) : GPoly (LC m) :=
  let O := MO Fc ks m
  let w := wKC (MO Fc ks m) (ks m)
  GPoly.sub O
    (GPoly.mul O (GPoly.sub O (GPoly.mul O B D2) (GPoly.mul O B2 D))
      (GPoly.mul O (GPoly.mul O E E) A))
    (GPoly.mul O (GPoly.mul O D D2)
      (GPoly.add O
        (GPoly.mul O (GPoly.sub O (GPoly.mul O (GPoly.derivT O w N) E)
          (GPoly.mul O N (GPoly.derivT O w E))) A)
        (GPoly.smul O (mcst Fc ks m ((j : ℚ) / n))
          (GPoly.mul O (GPoly.derivT O w A) (GPoly.mul O N E)))))

/-- **The checker of the shift**: `D`, `D₂`, `E` non-zero and the identity
`B/D − B₂/D₂ = (N/E)′ + (j/n)(A′/A)(N/E)`. -/
def krShift (m n j : ℕ) (A B D B2 D2 N E : GPoly (LC m)) : Bool :=
  let O := MO Fc ks m
  decide (0 < n) && !GPoly.isZero O D && !GPoly.isZero O D2 && !GPoly.isZero O E &&
    GPoly.isZero O (krShiftNum Fc ks m n j A B D B2 D2 N E)

/-! ### The proposer (untrusted) -/

/-- The reduction of the codes used by the proposer (untrusted): the candidate of `RFP`
(`redFastCand`: one fraction of multivariate polynomials, reduced by a gcd), unchecked — the
proposal is checked as a whole by `krShift`. The reduction `redL` by the executable Euclid over
the nested fractions took 21 s on the second Hermite step of `1/(eˣ + log x)^{5/2}`. -/
def rFU : (m : ℕ) → LC m → LC m
  | 0, q => q
  | m + 1, q => redFastCand Fc ks m q

/-- A polynomial with the coefficients reduced by `rFU` (untrusted). -/
def rPF (m : ℕ) (P : GPoly (LC m)) : GPoly (LC m) :=
  GPoly.trim (MO Fc ks m) (P.map (rFU Fc ks m))

/-- `lNumU` with the reduction `rFU` (untrusted): the numerator over `tᵏ Aˢ⁺¹` of
`(N/(tᵏ Aˢ))′ + (j/n)(A′/A) N/(tᵏ Aˢ)`. -/
def lNumH (m n j : ℕ) (g : LC m) (A : GPoly (LC m)) (k s : ℕ) (N : GPoly (LC m)) :
    GPoly (LC m) :=
  let O := MO Fc ks m
  rPF Fc ks m (GPoly.add O (GPoly.mul O (rPF Fc ks m (dPolyU Fc ks m g k N)) A)
    (GPoly.smul O (mcst Fc ks m ((j : ℚ) / n - (s : ℚ))) (GPoly.mul O (dPolyU Fc ks m g 0 A) N)))

/-- **Division with reduced coefficients** (untrusted): the state `(Q, P)`, quotient so far and
remainder so far; each step reduces the codes (`GPoly.divMod` does not, and the unreduced
coefficients over a tower grow at every step: 20 s for two Hermite steps on
`1/(eˣ + log x)^{5/2}`). -/
def divModRU (m : ℕ) (A : GPoly (LC m)) :
    ℕ → GPoly (LC m) × GPoly (LC m) → GPoly (LC m) × GPoly (LC m)
  | 0, st => st
  | f + 1, (Q, P) =>
    let O := MO Fc ks m
    if GPoly.isZero O P || decide (degG O P < degG O A) then (Q, P) else
    let c := rFU Fc ks m (O.mul (P.getD (degG O P) O.zero) (O.inv (A.getD (degG O A) O.zero)))
    let M := GPoly.monomial O (degG O P - degG O A) c
    divModRU m A f (rPF Fc ks m (GPoly.add O Q M), rPF Fc ks m (GPoly.sub O P (GPoly.mul O M A)))

/-- Quotient and remainder with reduced coefficients (untrusted). -/
def divModR (m : ℕ) (P A : GPoly (LC m)) : GPoly (LC m) × GPoly (LC m) :=
  divModRU Fc ks m A (P.length + 1) ([], rPF Fc ks m P)

/-- The extended Euclidean loop modulo `A` (untrusted): the state `(r₀, s₀, r₁, s₁)` with
`sᵢ P ≡ rᵢ` modulo `A`. -/
def egcdHU (m : ℕ) (A : GPoly (LC m)) :
    ℕ → GPoly (LC m) × GPoly (LC m) × GPoly (LC m) × GPoly (LC m) → GPoly (LC m) × GPoly (LC m)
  | 0, st => (st.1, st.2.1)
  | f + 1, (r0, s0, r1, s1) =>
    let O := MO Fc ks m
    if GPoly.isZero O r1 then (r0, s0) else
    let qr := divModR Fc ks m r0 r1
    egcdHU m A f (r1, s1, qr.2,
      (divModR Fc ks m (GPoly.sub O s0 (GPoly.mul O qr.1 s1)) A).2)

/-- `R / P` modulo `A` (untrusted; `P` prime to `A`). -/
def divModHU (m : ℕ) (A R P : GPoly (LC m)) : GPoly (LC m) :=
  let O := MO Fc ks m
  let e := egcdHU Fc ks m A (A.length + 2) (A, [], (divModR Fc ks m P A).2, [O.one])
  let ci := rFU Fc ks m (O.inv (e.1.getD 0 O.one))
  (divModR Fc ks m (GPoly.mul O (divModR Fc ks m R A).2 (rPF Fc ks m (e.2.map (O.mul ci)))) A).2

/-- **Hermite steps at the zeros of `A`** (untrusted), any `deg A`: the state is `(R, Y)`, the
residual `R/(tᵏ Aˢ⁺²)` and the certificate `Y/(tᵏ A^{lm1})`; a term `N/(tᵏ Aˢ⁺¹)`, `deg N < deg A`,
removes the pole of order `s + 2` (`(j/n − (s+1)) A′ N ≡ R` modulo `A`). -/
def krHermH (m n j : ℕ) (g : LC m) (A : GPoly (LC m)) (kt lm1 : ℕ) :
    ℕ → GPoly (LC m) × GPoly (LC m) → GPoly (LC m) × GPoly (LC m)
  | 0, st => st
  | s + 1, (R, Y) =>
    let O := MO Fc ks m
    let dA := GPoly.smul O (mcst Fc ks m ((j : ℚ) / n - ((s + 1 : ℕ) : ℚ))) (dPolyU Fc ks m g 0 A)
    let N := divModHU Fc ks m A R dA
    let R' := (divModR Fc ks m (GPoly.sub O R (lNumH Fc ks m n j g A kt (s + 1) N)) A).1
    krHermH m n j g A kt lm1 s
      (R', rPF Fc ks m (GPoly.add O Y (GPoly.mul O N (powG O A (lm1 - (s + 1))))))

/-- **The polynomial part** (untrusted), over `tᵏ`: while the residual is `R/(tᵏ A)` with
`deg R ≥ deg A`, the top coefficient by a Risch equation one level down, of potential
`((deg R − deg A − k) + j deg A/n) g′ + (j/n) a′/a`. -/
def krPeelH (m n j : ℕ) (g : LC m) (A : GPoly (LC m)) (kt lm1 : ℕ) :
    ℕ → GPoly (LC m) × GPoly (LC m) → GPoly (LC m) × GPoly (LC m)
  | 0, st => st
  | fuel + 1, (R, Y) =>
    let O := MO Fc ks m
    if GPoly.isZero O R || decide (degG O R < degG O A) then (R, Y) else
    let fr : FRep (LC m) :=
      ⟨O.mul (mcst Fc ks m (((degG O R : ℚ) - (degG O A : ℚ) - (kt : ℚ)) +
          (j : ℚ) * (degG O A : ℚ) / n)) g,
        [(mcst Fc ks m ((j : ℚ) / n), A.getD (degG O A) O.zero)]⟩
    match rdeSolFr Fc ks lv m fr (topRhs Fc ks m A R) with
    | none => (R, Y)
    | some u =>
      let Pm := GPoly.monomial O (degG O R - degG O A) (rFU Fc ks m u)
      let R' := rPF Fc ks m (GPoly.sub O R (lNumH Fc ks m n j g A kt 0 Pm))
      if decide (degG O R ≤ degG O R') && !GPoly.isZero O R' then (R, Y)
      else krPeelH m n j g A kt lm1 fuel
        (R', rPF Fc ks m (GPoly.add O Y (GPoly.mul O Pm (powG O A lm1))))

/-- **The certificate at the zeros of `A` and at infinity** (untrusted) for `B/(tᵏ Aˡ)`: the
numerator `Y` of `y₀ = Y/(tᵏ A^{l−1})` and the numerator `R` of the residual `R/(tᵏ A)`. -/
def krHY (m n j : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) :
    GPoly (LC m) × GPoly (LC m) :=
  let O := MO Fc ks m
  let R0 := rPF Fc ks m (if l = 0 then GPoly.mul O B A else B)
  let st := krHermH Fc ks m n j g A kt (l - 1) (l - 1) (R0, [])
  let st' := krPeelH Fc ks lv m n j g A kt (l - 1) (degG O st.1 + 2) st
  (st'.2, st'.1)

/-- **Hermite steps at a moving pole `t = τ`** (untrusted): the state is `(R, Y, λ)`, the
residual `R/(tᵏ (t − τ)ˢ⁺² A^λ)` and the certificate `Y/(t − τ)^{rm1}`; a term `c/(t − τ)ˢ⁺¹`,
`c` one level down, removes the pole of order `s + 2`
(`−(s + 1)(g′ τ − τ′) c = R(τ)/(τᵏ A(τ)^λ)`). -/
def krTauH (m n j : ℕ) (g : LC m) (A : GPoly (LC m)) (τ : LC m) (kt rm1 : ℕ) :
    ℕ → GPoly (LC m) × GPoly (LC m) × ℕ → GPoly (LC m) × GPoly (LC m) × ℕ
  | 0, st => st
  | s + 1, (R, Y, lam) =>
    let O := MO Fc ks m
    let lam' := max lam 1
    let a := rFU Fc ks m (subC O (O.mul (O.deriv g) τ) (O.deriv τ))
    let Aτ := rFU Fc ks m (evalGC Fc ks m A τ)
    let c := rFU Fc ks m (O.neg (O.mul (rFU Fc ks m (evalGC Fc ks m R τ))
      (O.inv (O.mul (O.mul (mcst Fc ks m ((s + 1 : ℕ) : ℚ)) a)
        (O.mul (powC O τ kt) (powC O Aτ lam))))))
    let lin := linG Fc ks m τ
    let Tk := monoG Fc ks m kt
    let Apow := powG O A (lam' - 1)
    let p1 : GPoly (LC m) := GPoly.sub O (GPoly.smul O (O.deriv c) lin)
      (GPoly.smul O (O.mul (mcst Fc ks m ((s + 1 : ℕ) : ℚ)) c) [O.neg (O.deriv τ), O.deriv g])
    let num := GPoly.mul O Tk (GPoly.add O (GPoly.mul O p1 (GPoly.mul O A Apow))
      (GPoly.smul O (O.mul (mcst Fc ks m ((j : ℚ) / n)) c)
        (GPoly.mul O (dPolyU Fc ks m g 0 A) (GPoly.mul O lin Apow))))
    let R' := (divModR Fc ks m (GPoly.sub O (GPoly.mul O R (powG O A (lam' - lam))) num) lin).1
    krTauH m n j g A τ kt rm1 s
      (R', rPF Fc ks m (GPoly.add O Y (GPoly.smul O c (powG O lin (rm1 - (s + 1))))), lam')

/-- The proposal of `krHPropose`: the certificate `N/E`, the shifted component `B₂/D₂`, and for
a remaining simple pole `D₂ = (t − τ) D₁` the pole `τ` and the cofactor `D₁`. -/
structure HProp (m : ℕ) where
  /-- the numerator of the certificate -/
  N : GPoly (LC m)
  /-- the denominator of the certificate -/
  E : GPoly (LC m)
  /-- the numerator of the shifted component (empty: zero) -/
  B2 : GPoly (LC m)
  /-- the denominator of the shifted component -/
  D2 : GPoly (LC m)
  /-- the cofactor of `t − τ` in `D₂` -/
  D1 : GPoly (LC m)
  /-- the pole -/
  τ : LC m
  /-- whether a proposal was made -/
  ok : Bool
  /-- a certificate for a187's checker `krCert` instead: `D = c tᵏ Aˡ`, `N` the numerator `Y`
  of `y₀`, `B2` the numerator `B₁` of the residual `B₁/A` -/
  cert : Bool := false
  /-- the constant `c` of `D = c tᵏ Aˡ` -/
  lc : LC m
  /-- the exponent of `t` in `D` -/
  kt : ℕ := 0
  /-- the exponent of `A` in `D` -/
  l : ℕ := 0
  /-- the numerator of the component in lower terms -/
  Br : GPoly (LC m) := []
  /-- the denominator of the component in lower terms -/
  Dr : GPoly (LC m) := []

/-- **The proposer** (untrusted) for `B/D`: `D = c tᵏ Aˡ (t − τ)ʳ` (`r = 0`, or `r ≥ 1` with one
moving pole `τ` one level down; for `r = 1` no step at `τ`). The Hermite steps at `τ` leave a simple pole there: with a
non-zero residue the proposal is that shifted component (for the residue criterion); otherwise
the Hermite steps at the zeros of `A` and the polynomial part, and the proposal is made when the
residual vanishes (`B₂ = 0`). -/
def krHPropose (m n j : ℕ) (g : LC m) (A B D : GPoly (LC m)) : HProp m :=
  let O := MO Fc ks m
  let fail : HProp m := ⟨[], [], [], [], [], O.zero, false, false, O.zero, 0, 0, [], []⟩
  let sA := Front.stripG O A D.length D
  let sT := Front.stripG O (tX Fc ks m) sA.1.length sA.1
  let D0 := rPF Fc ks m sT.1
  let d0 := degG O D0
  let kt := sT.2
  let Tk := monoG Fc ks m kt
  let lc := D0.getD d0 O.zero
  if O.isZero lc then fail else
  -- the common powers of `A` removed
  let sB := Front.stripG O A sA.2 B
  let l := sA.2 - sB.2
  let B0 := rPF Fc ks m (sB.1.map (O.mul (O.inv lc)))
  if d0 = 0 then
    let Dr := denC Fc ks m kt l A
    let yr := krHY Fc ks lv m n j g A B0 kt l
    if GPoly.isZero O yr.2 then
      ⟨yr.1, GPoly.mul O Tk (powG O A (l - 1)), [], [O.one], [], O.zero, true, false, O.one, kt, l,
        B0, Dr⟩
    else ⟨yr.1, [], yr.2, [], [], O.zero, true, true, O.one, kt, l, B0, Dr⟩
  else
    let τ := rFU Fc ks m (O.neg (O.mul (D0.getD (d0 - 1) O.zero)
      (O.inv (O.mul (mcst Fc ks m (d0 : ℚ)) lc))))
    let lin := linG Fc ks m τ
    if (Front.stripG O lin (d0 + 1) D0).2 ≠ d0 then fail else
    let Dr := GPoly.mul O (powG O lin d0) (denC Fc ks m kt l A)
    let st := krTauH Fc ks m n j g A τ kt (d0 - 1) (d0 - 1) (B0, [], l)
    let E1 := powG O lin (d0 - 1)
    if !O.isZero (rFU Fc ks m (evalGC Fc ks m st.1 τ)) then
      let D1 := GPoly.mul O Tk (powG O A st.2.2)
      ⟨st.2.1, E1, st.1, GPoly.mul O lin D1, D1, τ, true, false, O.one, kt, l, B0, Dr⟩
    else
      let R1 := (divModR Fc ks m st.1 lin).1
      let lam := st.2.2
      let yr := krHY Fc ks lv m n j g A R1 kt lam
      if GPoly.isZero O yr.2 then
        let E2 := GPoly.mul O Tk (powG O A (lam - 1))
        ⟨rPF Fc ks m (GPoly.add O (GPoly.mul O st.2.1 E2) (GPoly.mul O yr.1 E1)),
          GPoly.mul O E1 E2, [], [O.one], [], O.zero, true, false, O.one, kt, l, B0, Dr⟩
      else fail

/-- **The decision of `∫ (B/D) θʲ` by a Hermite shift**: the proposal checked by `krShift`;
"elementary" when the shifted component is `0`, "not elementary" by the residue criterion
`krPoleTry` on the shifted component with a simple pole at `t = τ`. When `D = c tᵏ Aˡ`, `n` is
prime to `deg A` and the residual of the proposal is not `0`: a187's checker `krCert` on the
proposal (either answer), when `l ≤ cl` (the checker is slow on poles of order `≥ 3`: 9 s on
`1/(eˣ + log x)^{5/2}`, which a190's criterion refutes in 0.4 s). The component is first put in lower terms `Bᵣ/Dᵣ` (proposed,
`B Dᵣ = Bᵣ D` checked). -/
def krHAuto (cl m n j : ℕ) (g : LC m) (A B D : GPoly (LC m)) : Option Bool :=
  let O := MO Fc ks m
  let p := krHPropose Fc ks lv m n j g A B D
  if !p.ok then none
  -- the component in lower terms: `B/D = Bᵣ/Dᵣ`
  else if !(!GPoly.isZero O D && !GPoly.isZero O p.Dr &&
      GPoly.isZero O (GPoly.sub O (GPoly.mul O B p.Dr) (GPoly.mul O p.Br D))) then none
  else if p.cert then
    if p.l ≤ cl ∧ Nat.Coprime n (degG O A) ∧ O.isZero p.lc = false ∧
        GPoly.isZero O (GPoly.sub O p.Dr (GPoly.smul O p.lc (denC Fc ks m p.kt p.l A))) = true then
      krCert Fc ks lv m n j g A (p.Br.map (O.mul (O.inv p.lc))) p.kt p.l p.N p.B2
    else none
  else if GPoly.isZero O p.B2 then
    if krShift Fc ks m n j A p.Br p.Dr [] [O.one] p.N p.E then some true else none
  else if krShift Fc ks m n j A p.Br p.Dr p.B2 p.D2 p.N p.E then
    krPoleTry Fc ks m n j g A p.B2 p.D2 p.D1 p.τ
  else none

namespace MTower

variable {Fc} {ks} {lv}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L)

/-- A non-zero polynomial code has a non-zero value. -/
lemma evP_ne_zero_of_isZero (m : ℕ) (h : T.Tr (m + 1)) (hmn : m < T.n) (a : GPoly (LC m))
    (ha : GPoly.isZero (MO Fc ks m) a = false) : T.evP m a ≠ 0 := by
  have hm : T.Tr m := h.of_succ
  rw [← T.aeval_toPoly (T.MP m hm) (T.sem_MP m hm) a]
  intro h0
  have htr : Transcendental (T.F m) (T.ts m) := h m (by omega)
  have h1 := transcendental_iff.mp htr _ h0
  rw [← GPoly.isZero_iff (T.MP m hm)] at h1
  rw [h1] at ha
  exact Bool.noConfusion ha

/-- The value of the numerator of the shift identity. -/
lemma evP_krShiftNum (m : ℕ) (h : T.Tr (m + 1)) (n j : ℕ) (A B D B2 D2 N E : GPoly (LC m)) :
    T.evP m (krShiftNum Fc ks m n j A B D B2 D2 N E) =
      (T.evP m B * T.evP m D2 - T.evP m B2 * T.evP m D) *
          (T.evP m E * T.evP m E * T.evP m A) -
        T.evP m D * T.evP m D2 *
          (((T.evP m N)′ * T.evP m E - T.evP m N * (T.evP m E)′) * T.evP m A +
            ((j : ℚ) / n : L) * ((T.evP m A)′ * (T.evP m N * T.evP m E))) := by
  have hm : T.Tr m := h.of_succ
  have e := T.aeval_toPolyR m hm
  have hc : algebraMap (T.F m) L ((T.MP m hm).sem (mcst Fc ks m ((j : ℚ) / n))) =
      ((j : ℚ) / n : L) := by
    change (((T.MP m hm).sem (mcst Fc ks m ((j : ℚ) / n)) : T.F m) : L) = _
    rw [T.sem_mcst m hm]
    push_cast
    rfl
  rw [T.deriv_evP m h, T.deriv_evP m h, T.deriv_evP m h, ← e (krShiftNum Fc ks m n j A B D B2 D2 N E),
    ← hc]
  unfold krShiftNum
  simp only [GPoly.toPoly_sub, GPoly.toPoly_add, GPoly.toPoly_mul, GPoly.toPoly_smul,
    map_sub, map_add, map_mul, aeval_C, e]

/-- **The Hermite shift**: when `krShift` accepts `(N, E, B₂, D₂)`, `∫ (B/D) θʲ` is elementary
iff `∫ (B₂/D₂) θʲ` is; `(N/E) θʲ` is an antiderivative of the difference. No condition on
`gcd(n, deg A)` or `gcd(j, n)`. -/
theorem krShift_hei (m : ℕ) (hTr : T.Tr (m + 1)) (hmn : m < T.n) (n j : ℕ)
    (A : GPoly (LC m)) (θ : L) (hθ : θ ^ n = T.evP m A) (hA0 : T.evP m A ≠ 0)
    (B D B2 D2 N E : GPoly (LC m)) (h : krShift Fc ks m n j A B D B2 D2 N E = true) :
    HasElementaryIntegral (T.evP m B / T.evP m D * θ ^ j) ↔
      HasElementaryIntegral (T.evP m B2 / T.evP m D2 * θ ^ j) := by
  unfold krShift at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hn0, hD⟩, hD2⟩, hE⟩, hnum⟩ := h
  have hTm : T.Tr m := hTr.of_succ
  have hDv := T.evP_ne_zero_of_isZero m hTr hmn D hD
  have hD2v := T.evP_ne_zero_of_isZero m hTr hmn D2 hD2
  have hEv := T.evP_ne_zero_of_isZero m hTr hmn E hE
  have hval : T.evP m (krShiftNum Fc ks m n j A B D B2 D2 N E) = 0 := by
    rw [← T.aeval_toPolyR m hTm, (GPoly.isZero_iff (T.MP m hTm) _).mp hnum, map_zero]
  rw [T.evP_krShiftNum m hTr] at hval
  set y : L := T.evP m N / T.evP m E with hy
  have h1 := deriv_mul_radical θ (T.evP m A) n hn0 hθ hA0 y j
  have h2 : (y * T.evP m E)′ = (T.evP m N)′ := by rw [hy, div_mul_cancel₀ _ hEv]
  rw [Derivation.leibniz] at h2
  simp only [smul_eq_mul] at h2
  have hyE : y * T.evP m E = T.evP m N := by rw [hy, div_mul_cancel₀ _ hEv]
  have hkey : T.evP m B / T.evP m D * θ ^ j =
      T.evP m B2 / T.evP m D2 * θ ^ j + (y * θ ^ j)′ := by
    rw [h1, Differential.logDeriv]
    generalize y′ = dy at h2 ⊢
    generalize (T.evP m N)′ = dN at h2 hval
    generalize (T.evP m E)′ = dE at h2 hval
    generalize (T.evP m A)′ = dA at hval ⊢
    generalize T.evP m N = Nv at hyE h2 hval
    generalize T.evP m E = Ev at hyE h2 hval hEv
    generalize T.evP m A = Av at hval hA0 ⊢
    generalize T.evP m B = Bv at hval ⊢
    generalize T.evP m D = Dv at hval hDv ⊢
    generalize T.evP m B2 = B2v at hval ⊢
    generalize T.evP m D2 = D2v at hval hD2v ⊢
    generalize ((j : ℚ) / n : L) = c at hval ⊢
    subst hyE
    have hdy : Ev * dy = dN - y * dE := by linear_combination h2
    have hmain : Bv / Dv - B2v / D2v = dy + c * (dA / Av) * y := by
      have hE2 : Ev * Ev * Av ≠ 0 := mul_ne_zero (mul_ne_zero hEv hEv) hA0
      rw [div_sub_div _ _ hDv hD2v, div_eq_iff (mul_ne_zero hDv hD2v)]
      apply mul_right_cancel₀ hE2
      have e1 : (dy + c * (dA / Av) * y) * (Dv * D2v) * (Ev * Ev * Av) =
          Dv * D2v * ((Ev * dy) * Ev * Av + c * dA * (y * Ev) * Ev * (Av / Av)) := by
        field_simp
      rw [e1, div_self hA0, hdy]
      linear_combination hval
    linear_combination θ ^ j * hmain
  constructor
  · intro hf
    have : T.evP m B2 / T.evP m D2 * θ ^ j = T.evP m B / T.evP m D * θ ^ j - (y * θ ^ j)′ := by
      rw [hkey]; ring
    rw [this]
    exact hf.sub (hasElementaryIntegral_of_deriv _)
  · intro hf
    rw [hkey]
    exact hf.add (hasElementaryIntegral_of_deriv _)

/-- **The E side of the shift**: a certificate `N/E` with
`B/D = (N/E)′ + (j/n)(A′/A)(N/E)` gives the antiderivative `(N/E) θʲ`. -/
theorem krShift_elem (m : ℕ) (hTr : T.Tr (m + 1)) (hmn : m < T.n) (n j : ℕ)
    (A : GPoly (LC m)) (θ : L) (hθ : θ ^ n = T.evP m A) (hA0 : T.evP m A ≠ 0)
    (B D D2 N E : GPoly (LC m)) (h : krShift Fc ks m n j A B D [] D2 N E = true) :
    HasElementaryIntegral (T.evP m B / T.evP m D * θ ^ j) := by
  rw [T.krShift_hei m hTr hmn n j A θ hθ hA0 B D [] D2 N E h]
  have h0 : T.evP m ([] : GPoly (LC m)) = 0 := by simp [evP, evPL]
  rw [h0, zero_div, zero_mul]
  simpa using hasElementaryIntegral_of_deriv (0 : L)

/-- **`krHAuto` is correct**: its answer is the decision of `∫ (B/D) θʲ`, for every realization
of the tower and every `n`-th root `θ` of `A` generating the field. -/
theorem krHAuto_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g) (n j : ℕ)
    [Fact (Irreducible (toPoly (cycK Fc m n)))]
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B D : GPoly (LC m)) (b : Bool)
    (cl : ℕ) (hdec : krHAuto Fc ks lv cl m n j g A B D = some b) :
    HasElementaryIntegral (T.evP m B / T.evP m D * θ ^ j) ↔ b = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hA0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
  unfold krHAuto at hdec
  simp only at hdec
  set p := krHPropose Fc ks lv m n j g A B D with hp
  have hTm : T.Tr m := hTr.of_succ
  split_ifs at hdec with h1 hlow hcert hcc h2 h3 h4
  all_goals
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hlow
    obtain ⟨⟨hD, hDr⟩, hBD⟩ := hlow
    have hDv := T.evP_ne_zero_of_isZero m hTr (by omega) D hD
    have hDrv := T.evP_ne_zero_of_isZero m hTr (by omega) p.Dr hDr
    have hlowv : T.evP m B / T.evP m D = T.evP m p.Br / T.evP m p.Dr := by
      have h5 := congrArg (aeval (T.ts m)) ((GPoly.isZero_iff (T.MP m hTm) _).mp hBD)
      simp only [GPoly.toPoly_sub, GPoly.toPoly_mul, map_sub, map_mul, map_zero,
        T.aeval_toPolyR m hTm] at h5
      rw [div_eq_div_iff hDv hDrv]
      linear_combination h5
    rw [hlowv]
  · -- a187's checker
    obtain ⟨-, hcop, hlc, hDz⟩ := hcc
    have hlcv : T.ev m p.lc ≠ 0 := by
      intro h0
      have : (T.MP m hTm).sem p.lc = 0 := Subtype.ext (by rw [T.sem_MP m hTm]; exact h0)
      rw [← (T.MP m hTm).isZero_iff] at this
      rw [this] at hlc; exact Bool.noConfusion hlc
    have hDv' : T.evP m p.Dr = T.ev m p.lc * (T.ts m ^ p.kt * T.evP m A ^ p.l) := by
      have h5 := congrArg (aeval (T.ts m)) ((GPoly.isZero_iff (T.MP m hTm) _).mp hDz)
      simp only [GPoly.toPoly_sub, GPoly.toPoly_smul, map_sub, map_mul, map_zero, aeval_C,
        T.aeval_toPolyR m hTm, T.evP_denC m hTm, IntermediateField.algebraMap_apply,
        T.sem_MP m hTm] at h5
      linear_combination h5
    have hBv : T.evP m (p.Br.map ((MO Fc ks m).mul ((MO Fc ks m).inv p.lc))) =
        (T.ev m p.lc)⁻¹ * T.evP m p.Br := by
      rw [T.evP_mapMul m hTm, ← T.sem_MP m hTm, (T.MP m hTm).sem_inv, IntermediateField.coe_inv,
        T.sem_MP m hTm]
    have hdec' := T.krCert_correct hmon hdeg m hn hc hk n j A hsqc hdegpos hcop θ hθ hgen _ _ _ _ _
      b hdec
    rw [hBv] at hdec'
    rw [hDv', ← hdec']
    have : T.evP m p.Br / (T.ev m p.lc * (T.ts m ^ p.kt * T.evP m A ^ p.l)) =
        (T.ev m p.lc)⁻¹ * T.evP m p.Br / (T.ts m ^ p.kt * T.evP m A ^ p.l) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [this]
  · obtain rfl := (Option.some.inj hdec).symm
    exact ⟨fun _ ↦ rfl, fun _ ↦ T.krShift_elem m hTr (by omega) n j A θ hθ hA0 _ _ _ _ _ h3⟩
  · rw [T.krShift_hei m hTr (by omega) n j A θ hθ hA0 _ _ _ _ _ _ h4]
    unfold krPoleTry at hdec
    split at hdec
    · cases hdec
    · split at hdec
      · cases hdec
      · split_ifs at hdec with hchk
        obtain rfl := (Option.some.inj hdec).symm
        exact ⟨fun hf ↦ absurd hf (T.krPole_correct hmon hdeg m hn hc hk n j A hsqc hdegpos θ hθ
          hgen _ _ _ _ _ hchk), fun h ↦ Bool.noConfusion h⟩

end MTower

end Curves.MT
