import RischTragerBronstein.Mixed.AsinQRCore
import RischTragerBronstein.Mixed.UnifiedAsinRS
import RischTragerBronstein.Mixed.UnifiedCstGen

/-!
# A quadratic pole in the top arcsine over a logarithm and two conics (#1233)

`(−x log(x + 1) − x log 2 + √(4 − x²) asin(x/2) − log(x + 1) − log 2)/(x √(4 − x²) asin(x/3)² +
√(4 − x²) asin(x/2)²)`: after the real branch of `√(4 − x²) = 2√(1 − x²/4)` (`brFind`), the first
conic read on a line and the second radical normalized (`asnDC`, `RNG.rnRun`, `dzRun`), the integrand
is `P(t) + (β₁ t + β₀)/(t² + a)` over `F(ℓ)(b)`, `F = ℚ(w, y)`, `ℓ = log g + c₀` (`g ∈ ℚ(w)`, `c₀` a
constant expression such as `log 2`), `b`, `t` the two arctangents.

* **The reading** (untrusted): an inverted subterm `Z = D⁻¹` with `D = c₂ (t² + a)` (`c₂ ∈ F`,
  `a ∈ F[ℓ, b]`); `e = U + W Z` syntactically (`linZ`, `linZ_val`, no hypothesis), `W = c₂ (β₁ t + β₀)`,
  `U` a polynomial in `t`; the logarithm node read as `ℓ`, the constant logarithms as `0` (the zero
  tests decide whether that was right). `N = 2η_t a β₁ + a′β₀` and `Δ = 4η_t² a + a′²` as polynomials in
  `b` and `ℓ` (`lder`).
* **The checks** (`qrCore`): the data of `tx2Core` for the curve and the two arcsines, `ℓ′ = g′/g =
  N_ℓ/L` and `θ_e′ = N_e/L` over one squarefree `L` with two coefficients not proportional; the reading
  by zero tests (`zeroTK`), `c₂ ≠ 0`; `N ≡ ∑ n_k bᵏ`, `Δ ≡ ∑ d_k bᵏ` with `D_t = dUE t`, `a′ = dUE a`; a
  power `k₀` of `N` absent from `Δ`, with a nonzero coefficient, and a power of `Δ` with one.
* **`qrCore_spec`**: then `∫ e` is not elementary (`QRC.qr_not_elem`).
* `qrD`, `qrD₁ = asnDC (RNG.rnRun (dzRun qrD))`, `qrB` (the real branch of `brFind`): `qrB_spec`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace QR

open UE TP XP TX CPoly RS

/-! ### `e = U + W Z` -/

/-- `Z` occurs in `e` outside the nodes. -/
def hasZ (Z : UE) : UE → Bool
  | .add a b => decide (UE.add a b = Z) || hasZ Z a || hasZ Z b
  | .mul a b => decide (UE.mul a b = Z) || hasZ Z a || hasZ Z b
  | .neg a => decide (UE.neg a = Z) || hasZ Z a
  | .inv a => decide (UE.inv a = Z) || hasZ Z a
  | e => decide (e = Z)

/-- `e = U + W Z` with `Z` a fixed subterm, syntactically. -/
def linZ (Z : UE) (e : UE) : Option (UE × UE) :=
  if e = Z then some (.cst 0, .cst 1) else
  if !hasZ Z e then some (e, .cst 0) else
  match e with
  | .add a b => do
    let r ← linZ Z a
    let s ← linZ Z b
    pure (.add r.1 s.1, .add r.2 s.2)
  | .mul a b => do
    let r ← linZ Z a
    let s ← linZ Z b
    if r.2 = .cst 0 then pure (.mul r.1 s.1, .mul r.1 s.2)
    else if s.2 = .cst 0 then pure (.mul r.1 s.1, .mul r.2 s.1) else none
  | .neg a => do
    let r ← linZ Z a
    pure (.neg r.1, .neg r.2)
  | e => some (e, .cst 0)

lemma linZ_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (Z : UE) :
    ∀ (e U W : UE), linZ Z e = some (U, W) →
      UE.val x ρ e = UE.val x ρ U + UE.val x ρ W * UE.val x ρ Z := by
  intro e
  induction e with
  | add a b iha ihb =>
    intro U W h
    unfold linZ at h
    split_ifs at h with hZ hZ'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [← hZ]; simp [UE.val]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [UE.val]
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [UE.val]
      rw [iha r.1 r.2 hr, ihb s.1 s.2 hs]
      ring
  | mul a b iha ihb =>
    intro U W h
    unfold linZ at h
    split_ifs at h with hZ hZ'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [← hZ]; simp [UE.val]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [UE.val]
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
      have e1 := iha r.1 r.2 hr
      have e2 := ihb s.1 s.2 hs
      by_cases h1 : r.2 = .cst 0
      · simp only [h1, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [h1] at e1
        simp only [UE.val, Rat.cast_zero, zero_mul, add_zero] at e1 ⊢
        rw [e1, e2]
        ring
      · by_cases h2 : s.2 = .cst 0
        · simp only [h1, h2, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          rw [h2] at e2
          simp only [UE.val, Rat.cast_zero, zero_mul, add_zero] at e2 ⊢
          rw [e1, e2]
          ring
        · simp only [h1, h2, ↓reduceIte] at h
          cases h
  | neg a iha =>
    intro U W h
    unfold linZ at h
    split_ifs at h with hZ hZ'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [← hZ]; simp [UE.val]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [UE.val]
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [UE.val]
      rw [iha r.1 r.2 hr]
      ring
  | x | cst _ | inv _ _ | root _ _ _ | exp _ _ | log _ _ | atan _ _ =>
    intro U W h
    unfold linZ at h
    split_ifs at h with hZ hZ'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [← hZ]; simp [UE.val]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [UE.val]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [UE.val]

/-! ### Polynomials in `b`, `t`, `ℓ` over `F` (untrusted) -/

/-- The value of an expression: `((i, j), k)` for `bⁱ tʲ ℓᵏ`; inverses only of elements of `F`; the
logarithm node `L` read as `ℓ`, the constant logarithms as `0`. -/
def qev (P : CPoly ℚ) (yN bN tN LN : UE) : UE → Option XPol
  | .x => some [(((0, 0), 0), (([0, 1], [1]), rfC 0))]
  | .cst q => some (if q = 0 then [] else [(((0, 0), 0), feC q)])
  | .add a b => do
    let r ← qev P yN bN tN LN a
    let s ← qev P yN bN tN LN b
    pure (xadd r s)
  | .mul a b => do
    let r ← qev P yN bN tN LN a
    let s ← qev P yN bN tN LN b
    pure (xmul P r s)
  | .neg a => (qev P yN bN tN LN a).map xneg
  | .inv a => do
    let r ← qev P yN bN tN LN a
    match r with
    | [(((0, 0), 0), c)] => do
      let i ← feInv P c
      pure [(((0, 0), 0), i)]
    | _ => none
  | .root n a => if UE.root n a = yN then some [(((0, 0), 0), (rfC 0, rfC 1))] else none
  | .atan a =>
    if UE.atan a = bN then some [(((1, 0), 0), feC 1)]
    else if UE.atan a = tN then some [(((0, 1), 0), feC 1)] else none
  | .exp _ => none
  | .log a => if UE.log a = LN then some [(((0, 0), 1), feC 1)]
    else if cstX (UE.log a) then some [] else none

/-- The derivative: `b′ = η_b`, `t′ = η_t`, `ℓ′ = η_ℓ`. -/
def lder (P : CPoly ℚ) (ηb ηt ηl : FE) (R : XPol) : XPol :=
  R.foldl (fun (acc : XPol) (t : ((ℕ × ℕ) × ℤ) × FE) ↦
    let i := t.1.1.1
    let j := t.1.1.2
    let k := t.1.2
    let acc := xadd1 acc t.1 (feDer P t.2)
    let acc := if k = 0 then acc else xadd1 acc ((i, j), k - 1) (feMul P (feSc (k : ℚ) t.2) ηl)
    let acc := if i = 0 then acc else
      xadd1 acc ((i - 1, j), k) (feMul P (feSc i t.2) ηb)
    if j = 0 then acc else xadd1 acc ((i, j - 1), k) (feMul P (feSc j t.2) ηt)) []

/-- The terms of `t`-degree `j`, the `t`-degree set to `0`. -/
def tPartQ (R : XPol) (j : ℕ) : XPol :=
  (R.filter fun t ↦ t.1.1.2 == j).map fun t ↦ (((t.1.1.1, 0), t.1.2), t.2)

def tDegQ (R : XPol) : ℕ := R.foldl (fun m t ↦ max m t.1.1.2) 0

def xsc (P : CPoly ℚ) (c : FE) (R : XPol) : XPol := R.filterMap fun t ↦
  let v := feMul P c t.2
  if feZ v then none else some (t.1, v)

/-- The groups by the power of `b`, the coefficients polynomials in `ℓ`. -/
def bGroups (N : XPol) : List (ℕ × List (ℕ × FE)) :=
  (N.map (·.1.1.1)).eraseDups.map fun i ↦
    (i, (N.filter fun t ↦ t.1.1.1 == i).map fun t ↦ (t.1.2.toNat, t.2))

/-- `∑ c bⁱ tʲ ℓᵏ` as an expression. -/
def qUE (yN bN tN ℓx : UE) (R : XPol) : UE :=
  R.foldl (fun acc t ↦ .add acc (.mul (feUE yN t.2)
    (.mul (.mul (powUE bN t.1.1.1) (powUE tN t.1.1.2)) (powUE ℓx t.1.2.toNat)))) (.cst 0)

/-! ### The data -/

/-- The nodes `√P`, `atan u_e`, `atan u_o`, `log g`; the derivatives; the even certificate. -/
structure QRD where
  P : CPoly ℚ
  a : UE
  ue : UE
  uo : UE
  g : UE
  ηe : FE
  ηo : FE
  Gn : CPoly ℚ
  Gd : CPoly ℚ
  Lq : CPoly ℚ
  Ne : CPoly ℚ
  Nl : CPoly ℚ
  i1 : ℕ
  i2 : ℕ

def cfq (p : CPoly ℚ) (i : ℕ) : ℚ := p.getD i 0

/-- Two coefficients `i, j` with `A_i B_j ≠ A_j B_i`. -/
def witness (A B : CPoly ℚ) : Option (ℕ × ℕ) :=
  let n := max A.length B.length
  ((List.range n).flatMap fun i ↦ (List.range n).map fun j ↦ (i, j)).find? fun ij ↦
    cfq A ij.1 * cfq B ij.2 != cfq A ij.2 * cfq B ij.1

def findQR (e : UE) : Option QRD := do
  let ns := e.nodes.eraseDups.filter fun n ↦ !cstX n
  if ns.length ≠ 4 then none else
  let a ← ns.findSome? fun n ↦ match n with
    | .root 2 a => some a
    | _ => none
  let g ← ns.findSome? fun n ↦ match n with
    | .log g => some g
    | _ => none
  let atans := ns.filter fun n ↦ match n with
    | .atan _ => true
    | _ => false
  if atans.length ≠ 2 then none else
  let u1 ← match atans.head? with
    | some (.atan u) => some u
    | _ => none
  let u2 ← match atans.getLast? with
    | some (.atan u) => some u
    | _ => none
  let P ← polyOf a
  if pdeg P < 3 then none else
  let yN := UE.root 2 a
  let η1 ← atanEta P yN u1
  let η2 ← atanEta P yN u2
  let r ← if rfZ η1.2 && rfZ η2.1 && !rfZ η1.1 && !rfZ η2.2 then some (u1, u2, η1, η2)
    else if rfZ η2.2 && rfZ η1.1 && !rfZ η2.1 && !rfZ η1.2 then some (u2, u1, η2, η1) else none
  let gr ← ratOf g
  let G := rfN (sub (mul (deriv gr.1) gr.2) (mul gr.1 (deriv gr.2)), mul gr.1 gr.2)
  if rfZ G then none else
  let se := r.2.2.1.1.2
  let re := r.2.2.1.1.1
  let Lq := pquo (mul se G.2) (pgcd se G.2)
  let Ne := mul re (pquo Lq se)
  let Nl := mul G.1 (pquo Lq G.2)
  let ij ← witness Ne Nl
  pure ⟨P, a, r.1, r.2.1, g, r.2.2.1, r.2.2.2, G.1, G.2, Lq, Ne, Nl, ij.1, ij.2⟩

/-! ### The checks -/

/-- `g′/g = G_n/G_d`. -/
def lChk (g : UE) (Gn Gd : CPoly ℚ) : Bool :=
  match ratOf g with
  | some gr => beq (mul Gn (mul gr.1 gr.2)) (mul Gd (sub (mul (deriv gr.1) gr.2)
      (mul gr.1 (deriv gr.2))))
  | none => false

/-- A nonzero element `r₀` or `r₁ y` of `F`. -/
def c2NZ (c : FE) : Bool :=
  (rfZ c.2 && !isZero c.1.1 && !isZero c.1.2) || (rfZ c.1 && !isZero c.2.1 && !isZero c.2.2)

/-- A node of a coefficient: `y`, `b` (when allowed), the logarithm, or a constant node of `e`. -/
def okN (e yN bN LN : UE) (allowB : Bool) (m : UE) : Bool :=
  decide (m = yN) || (allowB && decide (m = bN)) || decide (m = LN) ||
    (cstX m && decide (m ∈ e.nodes))

/-- The groups of a polynomial in `b` (coefficients in `ℓ`): distinct keys, coefficients with nodes
`y` and those of `ℓ`. -/
def grOK (e yN bN LN ℓx : UE) (G : List (ℕ × List (ℕ × FE))) : Bool :=
  (G.map (·.1)).Nodup && G.all fun t ↦ (t.2.map (·.1)).Nodup &&
    (lUE yN ℓx t.2).nodes.all (okN e yN bN LN false)

/-- The polynomial part: distinct keys, coefficients polynomials in `ℓ`. -/
def pgOK (e yN bN LN ℓx : UE) (G : List ((ℕ × ℕ) × List (ℕ × FE))) : Bool :=
  (G.map (·.1)).Nodup && G.all fun t ↦ (t.2.map (·.1)).Nodup &&
    (lUE yN ℓx t.2).nodes.all (okN e yN bN LN false)

/-- `2 D_t a β₁ + a′ β₀ − N`. -/
def nIdUE (Dt ax β1x β0x dA Nx : UE) : UE :=
  .add (.add (.mul (.mul (.mul (.cst 2) Dt) ax) β1x) (.mul dA β0x)) (.neg Nx)

/-- `4 D_t² a + a′² − Δ`. -/
def dIdUE (Dt ax dA Dx : UE) : UE :=
  .add (.add (.mul (.mul (.mul (.cst 4) Dt) Dt) ax) (.mul dA dA)) (.neg Dx)

/-- **The checks of the answer *not elementary*** (right-nested). -/
def qrCore (d : QRD) (ev : Bool) (e c0x DEN U W : UE) (c2 : FE) (ax β1x β0x : UE)
    (PG : List ((ℕ × ℕ) × List (ℕ × FE))) (Dt dA : UE)
    (NL DL : List (ℕ × List (ℕ × FE))) (k0 k1 : ℕ) : Bool :=
  let yN := UE.root 2 d.a
  let LN := UE.log d.g
  let ℓx := UE.add LN c0x
  let bN := if ev then UE.atan d.ue else UE.atan d.uo
  let tN := if ev then UE.atan d.uo else UE.atan d.ue
  let re := d.ηe.1.1
  let se := d.ηe.1.2
  let od := oData d.ηo.2 d.P
  let fl := AX.fList e 2
  e.nodes.all (fun m ↦ decide (m = yN ∨ m = UE.atan d.ue ∨ m = UE.atan d.uo ∨ m = LN) || cstX m) &&
  (cstX c0x &&
  (c0x.nodes.all (fun m ↦ cstX m && decide (m ∈ e.nodes)) &&
  (decide (polyOf d.a = some d.P) &&
  (squarefreeCheck d.P &&
  (decide (1 < (trim d.P).length) &&
  (primChk true d.ue re se &&
  (!isZero se &&
  (decide (UE.atan d.ue ∈ e.nodes) &&
  (decide (UE.atan d.uo ∈ e.nodes) &&
  (decide (yN ∈ e.nodes) &&
  (decide (LN ∈ e.nodes) &&
  (tpChkG fl e (.mul (rfUE (od.1, mul od.2.1 od.2.2)) (.inv yN)) (.atan d.uo) (.cst 0) &&
  (!isZero od.1 &&
  (squarefreeCheck od.2.1 &&
  (decide (1 < (trim od.2.1).length) &&
  (Tower.Tower2Spec.coprimeCheck od.2.1 od.2.2 &&
  (Tower.Tower2Spec.coprimeCheck od.2.1 od.1 &&
  (Tower.Tower2Spec.coprimeCheck od.2.1 d.P &&
  (!isZero od.2.2 &&
  (lChk d.g d.Gn d.Gd &&
  (!isZero d.Gd &&
  (beq (mul d.Ne se) (mul re d.Lq) &&
  (beq (mul d.Nl d.Gd) (mul d.Gn d.Lq) &&
  (squarefreeCheck d.Lq &&
  (decide ((trim d.Ne).length < (trim d.Lq).length) &&
  (decide ((trim d.Nl).length < (trim d.Lq).length) &&
  (decide (cfq d.Ne d.i1 * cfq d.Nl d.i2 ≠ cfq d.Ne d.i2 * cfq d.Nl d.i1) &&
  (decide (linZ (.inv DEN) e = some (U, W)) &&
  (c2NZ c2 &&
  (zeroTK 2 e (.add DEN (.neg (.mul (feUE yN c2) (.add (.mul tN tN) ax)))) &&
  (zeroTK 2 e (.add W (.neg (.mul (feUE yN c2) (.add (.mul β1x tN) β0x)))) &&
  (zeroTK 2 e (.add U (.neg (TX.gUE yN bN tN ℓx 0 PG))) &&
  (pgOK e yN bN LN ℓx PG &&
  (ax.nodes.all (okN e yN bN LN true) &&
  (β1x.nodes.all (okN e yN bN LN true) &&
  (β0x.nodes.all (okN e yN bN LN true) &&
  (ax.nodes.all (fun m ↦ decide (m ∈ e.nodes)) &&
  (decide (dUE tN = some Dt) &&
  (decide (dUE ax = some dA) &&
  (zeroTK 2 e (nIdUE Dt ax β1x β0x dA (nUE yN bN ℓx 0 NL)) &&
  (zeroTK 2 e (dIdUE Dt ax dA (nUE yN bN ℓx 0 DL)) &&
  (grOK e yN bN LN ℓx NL &&
  (grOK e yN bN LN ℓx DL &&
  (decide (k0 ∈ NL.map (·.1)) &&
  (decide (k0 ∉ DL.map (·.1)) &&
  (((lgetL NL k0).map (·.1)).Nodup &&
  ((lgetL NL k0).any (fun t ↦ fNZ t.2) &&
  (decide (k1 ∈ DL.map (·.1)) &&
  (((lgetL DL k1).map (·.1)).Nodup &&
  (lgetL DL k1).any fun t ↦ fNZ t.2)))))))))))))))))))))))))))))))))))))))))))))))))

/-! ### Correctness of the checks -/

set_option maxHeartbeats 8000000 in
/-- **The answer *not elementary* is correct**, by `QRC.qr_not_elem`. -/
theorem qrCore_spec (d : QRD) (ev : Bool) (e c0x DEN U W : UE) (c2 : FE) (ax β1x β0x : UE)
    (PG : List ((ℕ × ℕ) × List (ℕ × FE))) (Dt dA : UE)
    (NL DL : List (ℕ × List (ℕ × FE))) (k0 k1 : ℕ)
    (h : qrCore d ev e c0x DEN U W c2 ax β1x β0x PG Dt dA NL DL k0 k1 = true)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ¬HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold qrCore at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    Bool.or_eq_true, List.any_eq_true] at h
  obtain ⟨hnodes, hc0c, hc0n, hPa, hPsq, hPlen, hpc, hse0, hmemE, hmemO, hmemY, hmemL, hchkO,
    hqn0, hmqsq, hmqlen, hc1, hc2, hc3, hMq0, hlchk, hGd0, hNe, hNl, hLsq, hdNe, hdNl, hwit,
    hlin, hc2nz, hz1, hz2, hz3, hpg, han, hb1n, hb0n, hane, hDt, hdA, hz4, hz5, hgrN, hgrD,
    hk0, hk0d, hL0nd, ⟨tk, htk, hkey⟩, hk1, hL1nd, ⟨tk1, htk1, hkey1⟩⟩ := h
  set y := ρ (UE.root 2 d.a) with hydef
  set θe := ρ (UE.atan d.ue) with hθedef
  set θo := ρ (UE.atan d.uo) with hθodef
  set Lv := ρ (UE.log d.g) with hLvdef
  set c0 := UE.val x ρ c0x with hc0def
  set ℓ := Lv + c0 with hℓdef
  set re := d.ηe.1.1 with hredef
  set se := d.ηe.1.2 with hsedef
  set qn := (oData d.ηo.2 d.P).1 with hqndef
  set mq := (oData d.ηo.2 d.P).2.1 with hmqdef
  set Mq := (oData d.ηo.2 d.P).2.2 with hMqdef
  have hnzE : ∀ q : CPoly ℚ, isZero q = false → aeval x (toPoly q) ≠ 0 :=
    fun q hq ↦ Curves.MT.Front.P_ne_zero hC x hx q hq
  have hnzQ : ∀ q : CPoly ℚ, toPoly q ≠ 0 → isZero q = false := fun q hq ↦ by
    rcases h0 : isZero q
    · rfl
    · exact absurd ((isZero_iff q).mp h0) hq
  have hnz0 : ∀ q : CPoly ℚ, isZero q = false → toPoly q ≠ 0 := fun q hq h0 ↦ by
    rw [(isZero_iff q).mpr h0] at hq
    cases hq
  have hdeg0 : ∀ m : CPoly ℚ, 1 < (trim m).length → 0 < (toPoly m).natDegree := fun m hm ↦ by
    have htr : trim m ≠ [] := fun h0 ↦ by rw [h0] at hm; simp at hm
    have hL := length_trim htr
    omega
  have hsqP := squarefreeCheck_sound hPsq
  -- the constants
  have hc0d : c0′ = 0 := cstX_deriv x ρ e hR c0x hc0c fun n hn ↦ (hc0n n hn).2
  have hcst : ∀ m ∈ e.nodes, cstX m = true → ρ m ∈ Set.range (algebraMap Kc E) := by
    intro m hm hcm
    refine hconst _ ?_
    rw [← UE.val_of_node x ρ e m hm]
    exact cstX_deriv x ρ e hR m hcm fun n hn ↦ nodes_sub e m hm n hn
  have hc0r : c0 ∈ Set.range (algebraMap Kc E) := hconst c0 hc0d
  have hrangeM : ∀ (M : IntermediateField Kc E) (z : E), z ∈ Set.range (algebraMap Kc E) →
      z ∈ M := fun M z ⟨k, hk⟩ ↦ hk ▸ M.algebraMap_mem k
  -- the radical
  have hy : y ^ 2 = aeval x (toPoly d.P) := (hR.1 2 d.a hmemY).trans (polyOf_val x ρ d.a d.P hPa)
  have hP0 : aeval x (toPoly d.P) ≠ 0 := hnzE d.P (hnzQ d.P hsqP.ne_zero)
  have hy0 : y ≠ 0 := fun h0 ↦ hP0 (by rw [← hy, h0]; ring)
  -- `θ_e`
  have hθe0 : θe′ = aeval x (toPoly re) / aeval x (toPoly se) :=
    prim_deriv true d.ue re se hpc hC x ρ hx e hR hmemE
  have hLsq' := squarefreeCheck_sound hLsq
  have hLq0 : aeval x (toPoly d.Lq) ≠ 0 := hnzE d.Lq (hnzQ d.Lq hLsq'.ne_zero)
  have hse0' : aeval x (toPoly se) ≠ 0 := hnzE se hse0
  have hθe : θe′ = aeval x (toPoly d.Ne) / aeval x (toPoly d.Lq) := by
    have h1 := congrArg (aeval x) ((beq_iff _ _).mp hNe)
    simp only [toPoly_mul, map_mul] at h1
    rw [hθe0, div_eq_div_iff hse0' hLq0]
    linear_combination -h1
  -- `θ_o`
  have hmqsq' := squarefreeCheck_sound hmqsq
  have hmqMq : aeval x (toPoly mq * toPoly Mq) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (hnzE mq (hnzQ mq hmqsq'.ne_zero)) (hnzE Mq hMq0)
  obtain ⟨q, hq⟩ := tpChkG_val x ρ _ e _ _ _ hR hx (AX.fList_ok x ρ e hR hx 2) hchkO
  simp only [UE.val, val_rfUE, toPoly_mul, Rat.cast_zero, add_zero] at hq
  rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul] at hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, zero_mul] at hq
    exact mul_ne_zero (div_ne_zero (hnzE qn hqn0) hmqMq) (inv_ne_zero hy0) hq
  have hθo : θo′ = ((q⁻¹ : ℚ) : E) * (aeval x (toPoly qn) / aeval x (toPoly mq * toPoly Mq)) / y := by
    have hq' : (q : E) ≠ 0 := Rat.cast_ne_zero.mpr hq0
    rw [← hθodef, ← hydef] at hq
    rw [map_mul]
    calc θo′ = ((q : E))⁻¹ * ((q : E) * θo′) := by rw [← mul_assoc, inv_mul_cancel₀ hq', one_mul]
      _ = ((q : E))⁻¹ * (aeval x (toPoly qn) / (aeval x (toPoly mq) * aeval x (toPoly Mq)) *
          y⁻¹) := by rw [← hq, map_mul]
      _ = _ := by rw [Rat.cast_inv]; ring
  -- `ℓ`
  obtain ⟨hL1, hL0⟩ := hR.2.2.1 d.g hmemL
  have hℓ : ℓ′ = aeval x (toPoly d.Nl) / aeval x (toPoly d.Lq) := by
    have hGd0' := hnzE _ hGd0
    have hGl : Lv′ = aeval x (toPoly d.Gn) / aeval x (toPoly d.Gd) := by
      unfold lChk at hlchk
      split at hlchk
      · next gr hgr =>
        have hu := ratOf_val x ρ (fun q hq ↦ hnzE q hq) d.g gr hgr
        have hD0 : aeval x (toPoly gr.2) ≠ 0 := hnzE _ (ratOf_den d.g gr hgr)
        have hN0 : aeval x (toPoly gr.1) ≠ 0 := by
          intro h0
          apply hL0
          rw [hu]
          change aeval x (toPoly gr.1) / aeval x (toPoly gr.2) = 0
          rw [h0, zero_div]
        have hdN : (aeval x (toPoly gr.1))′ = aeval x (toPoly (CPoly.deriv gr.1)) := by
          rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
        have hdD : (aeval x (toPoly gr.2))′ = aeval x (toPoly (CPoly.deriv gr.2)) := by
          rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
        have h1 := congrArg (aeval x) ((beq_iff _ _).mp hlchk)
        simp only [toPoly_mul, toPoly_sub, map_mul, map_sub] at h1
        rw [hL1, hu]
        change (aeval x (toPoly gr.1) / aeval x (toPoly gr.2))′ /
          (aeval x (toPoly gr.1) / aeval x (toPoly gr.2)) = _
        rw [Derivation.leibniz_div, hdN, hdD]
        simp only [smul_eq_mul]
        rw [eq_div_iff hGd0']
        field_simp
        first
        | linear_combination -h1
        | linear_combination h1
      · cases hlchk
    have h1 := congrArg (aeval x) ((beq_iff _ _).mp hNl)
    simp only [toPoly_mul, map_mul] at h1
    rw [hℓdef, Derivation.map_add, hc0d, add_zero, hGl, div_eq_div_iff hGd0' hLq0]
    linear_combination -h1
  -- the names of the nodes
  set yN := UE.root 2 d.a with hyN
  set LN := UE.log d.g with hLN
  set ℓx := UE.add LN c0x with hℓx
  set bN := if ev then UE.atan d.ue else UE.atan d.uo with hbN
  set tN := if ev then UE.atan d.uo else UE.atan d.ue with htN
  have hbv : UE.val x ρ bN = if ev then θe else θo := by rw [hbN]; cases ev <;> rfl
  have htv : UE.val x ρ tN = if ev then θo else θe := by rw [htN]; cases ev <;> rfl
  have hℓv : UE.val x ρ ℓx = ℓ := rfl
  have hbρ : ρ bN = if ev then θe else θo := by rw [hbN]; cases ev <;> rfl
  -- the field
  have hLM : ∀ (M : IntermediateField Kc E), ℓ ∈ M → Lv ∈ M := fun M hℓM ↦ by
    have : Lv = ℓ - c0 := by rw [hℓdef]; ring
    rw [this]
    exact sub_mem hℓM (hrangeM M c0 hc0r)
  have hgen : ∀ z : E, z ∈ adjoin Kc ({x, y, θe, θo, ℓ} : Set E) := fun z ↦ by
    refine adjoin_le_iff.mpr ?_ (hG z)
    rintro w (rfl | ⟨m, hm, rfl⟩)
    · exact subset_adjoin Kc _ (by simp)
    · rcases hnodes m hm with (rfl | rfl | rfl | rfl) | hcm
      · exact subset_adjoin Kc _ (by simp [hydef])
      · exact subset_adjoin Kc _ (by simp [hθedef])
      · exact subset_adjoin Kc _ (by simp [hθodef])
      · exact hLM _ (subset_adjoin Kc _ (by simp))
      · exact hrangeM _ _ (hcst m hm hcm)
  have hokM : ∀ (M : IntermediateField Kc E) (allowB : Bool), y ∈ M → ℓ ∈ M →
      (allowB = true → ρ bN ∈ M) → ∀ m, okN e yN bN LN allowB m = true → ρ m ∈ M := by
    intro M allowB hyM hℓM hbM m hm
    unfold okN at hm
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hm
    rcases hm with ((rfl | ⟨hab, rfl⟩) | rfl) | ⟨hcm, hme⟩
    · exact hyM
    · exact hbM hab
    · exact hLM M hℓM
    · exact hrangeM _ _ (hcst m hme hcm)
  set M : IntermediateField Kc E := adjoin Kc ({x, y, ℓ} : Set E) with hMdef
  have hxM : x ∈ M := subset_adjoin Kc _ (by simp)
  have hyM : y ∈ M := subset_adjoin Kc _ (by simp)
  have hℓM : ℓ ∈ M := subset_adjoin Kc _ (by simp)
  set Mb : IntermediateField Kc E :=
    adjoin Kc ({x, y, ℓ, if ev then θe else θo} : Set E) with hMbdef
  have hxMb : x ∈ Mb := subset_adjoin Kc _ (by simp)
  have hyMb : y ∈ Mb := subset_adjoin Kc _ (by simp)
  have hℓMb : ℓ ∈ Mb := subset_adjoin Kc _ (by simp)
  have hbMb : ρ bN ∈ Mb := by rw [hbρ]; exact subset_adjoin Kc _ (by simp)
  have hmemb : ∀ m : UE, (∀ n ∈ m.nodes, okN e yN bN LN true n = true) → UE.val x ρ m ∈ Mb :=
    fun m hm ↦ UE.val_mem_of_nodes x ρ Mb hxMb _ fun n hn ↦
      hokM Mb true hyMb hℓMb (fun _ ↦ hbMb) n (hm n hn)
  have hmemL : ∀ L : List (ℕ × FE), (lUE yN ℓx L).nodes.all (okN e yN bN LN false) = true →
      UE.val x ρ (lUE yN ℓx L) ∈ M := fun L hL ↦ by
    simp only [List.all_eq_true] at hL
    exact UE.val_mem_of_nodes x ρ M hxM _ fun n hn ↦
      hokM M false hyM hℓM (fun h ↦ by cases h) n (hL n hn)
  -- the reading `e = P + (β₁ t + β₀)/(t² + a)`
  have hv0 := linZ_val x ρ (.inv DEN) e U W hlin
  have hv1 := zeroTK_val x ρ 2 e _ hR hx hz1
  have hv2 := zeroTK_val x ρ 2 e _ hR hx hz2
  have hv3 := zeroTK_val x ρ 2 e _ hR hx hz3
  simp only [UE.val] at hv0 hv1 hv2 hv3
  set c2v := UE.val x ρ (feUE yN c2) with hc2v
  have hc2v0 : c2v ≠ 0 := by
    rw [hc2v, val_feUE]
    unfold c2NZ at hc2nz
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hc2nz
    rcases hc2nz with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · rw [val_rfUE_of_zero x ρ h1, zero_mul, add_zero, val_rfUE]
      exact div_ne_zero (hnzE _ h2) (hnzE _ h3)
    · rw [val_rfUE_of_zero x ρ h1, zero_add, val_rfUE]
      exact mul_ne_zero (div_ne_zero (hnzE _ h2) (hnzE _ h3)) hy0
  unfold pgOK at hpg
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpg
  obtain ⟨hndG, hpgc⟩ := hpg
  set S := (PG.map (·.1)).toFinset with hSdef
  set c : ℕ × ℕ → E := fun k ↦ UE.val x ρ (lUE yN ℓx (TX.gget PG k)) * (ℓ ^ 0)⁻¹ with hcdef
  have hvalP : UE.val x ρ (TX.gUE yN bN tN ℓx 0 PG) =
      ∑ k ∈ S, c k * (if ev then θe else θo) ^ k.1 * (if ev then θo else θe) ^ k.2 := by
    rw [TX.val_gUE, TX.sum_keysG (fun k L ↦ UE.val x ρ (lUE yN ℓx L) * (UE.val x ρ ℓx ^ 0)⁻¹ *
      (UE.val x ρ bN ^ k.1 * UE.val x ρ tN ^ k.2)) PG hndG]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hbv, htv, hℓv]
    simp only [hcdef]
    ring
  have hc : ∀ k ∈ S, c k ∈ adjoin Kc ({x, y, ℓ} : Set E) := fun k hk ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    rw [hcdef]
    dsimp only
    rw [TX.gget_of_mem PG hndG t ht, pow_zero, inv_one, mul_one]
    exact hmemL _ (by simpa [List.all_eq_true] using (hpgc t ht).2)
  have hval : UE.val x ρ e =
      ∑ k ∈ S, c k * (if ev then θe else θo) ^ k.1 * (if ev then θo else θe) ^ k.2 +
        (UE.val x ρ β1x * (if ev then θo else θe) + UE.val x ρ β0x) /
          ((if ev then θo else θe) ^ 2 + UE.val x ρ ax) := by
    rw [← hvalP, ← htv]
    have eD : UE.val x ρ DEN = c2v * (UE.val x ρ tN * UE.val x ρ tN + UE.val x ρ ax) := by
      linear_combination hv1
    have eW : UE.val x ρ W = c2v * (UE.val x ρ β1x * UE.val x ρ tN + UE.val x ρ β0x) := by
      linear_combination hv2
    have eU : UE.val x ρ U = UE.val x ρ (TX.gUE yN bN tN ℓx 0 PG) := by
      linear_combination hv3
    rw [hv0, eD, eW, eU, mul_inv, pow_two]
    field_simp
  -- `η_t`, `a′`, `N`, `Δ`
  have htNn : ∀ n ∈ tN.nodes, n ∈ e.nodes := fun n hn ↦ by
    rw [htN] at hn
    cases ev
    · exact nodes_sub e _ hmemE n (by simpa using hn)
    · exact nodes_sub e _ hmemO n (by simpa using hn)
  have hDtv : UE.val x ρ Dt = ((if ev then θo else θe))′ := by
    rw [dUE_val x ρ hR hx tN Dt htNn hDt, htv]
  have hdAv : UE.val x ρ dA = (UE.val x ρ ax)′ := dUE_val x ρ hR hx ax dA hane hdA
  unfold grOK at hgrN hgrD
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hgrN hgrD
  obtain ⟨hNnd, hNg⟩ := hgrN
  obtain ⟨hDnd, hDg⟩ := hgrD
  set Tn := (NL.map (·.1)).toFinset with hTndef
  set Td := (DL.map (·.1)).toFinset with hTddef
  set nk : ℕ → E := fun k ↦ UE.val x ρ (lUE yN ℓx (lgetL NL k)) * (ℓ ^ 0)⁻¹ with hnkdef
  set dk : ℕ → E := fun k ↦ UE.val x ρ (lUE yN ℓx (lgetL DL k)) * (ℓ ^ 0)⁻¹ with hdkdef
  have hv4 := zeroTK_val x ρ 2 e _ hR hx hz4
  have hv5 := zeroTK_val x ρ 2 e _ hR hx hz5
  simp only [nIdUE, dIdUE, UE.val] at hv4 hv5
  rw [hDtv, hdAv, val_nUE, hℓv] at hv4
  rw [hDtv, hdAv, val_nUE, hℓv] at hv5
  rw [sum_keysL (fun k L ↦ UE.val x ρ (lUE yN ℓx L) * (ℓ ^ 0)⁻¹ *
    UE.val x ρ bN ^ k) NL hNnd, hbv] at hv4
  rw [sum_keysL (fun k L ↦ UE.val x ρ (lUE yN ℓx L) * (ℓ ^ 0)⁻¹ *
    UE.val x ρ bN ^ k) DL hDnd, hbv] at hv5
  have hN : 2 * ((if ev then θo else θe))′ * UE.val x ρ ax * UE.val x ρ β1x +
      (UE.val x ρ ax)′ * UE.val x ρ β0x = ∑ k ∈ Tn, nk k * (if ev then θe else θo) ^ k := by
    have e1 : ∑ k ∈ Tn, nk k * (if ev then θe else θo) ^ k = ∑ k ∈ Tn,
        UE.val x ρ (lUE yN ℓx (lgetL NL k)) * (ℓ ^ 0)⁻¹ * (if ev then θe else θo) ^ k := rfl
    rw [e1]
    push_cast at hv4
    linear_combination hv4
  have hD : 4 * ((if ev then θo else θe))′ ^ 2 * UE.val x ρ ax + (UE.val x ρ ax)′ ^ 2 =
      ∑ k ∈ Td, dk k * (if ev then θe else θo) ^ k := by
    have e1 : ∑ k ∈ Td, dk k * (if ev then θe else θo) ^ k = ∑ k ∈ Td,
        UE.val x ρ (lUE yN ℓx (lgetL DL k)) * (ℓ ^ 0)⁻¹ * (if ev then θe else θo) ^ k := rfl
    rw [e1]
    push_cast at hv5
    linear_combination hv5
  have hnk : ∀ k ∈ Tn, nk k ∈ adjoin Kc ({x, y, ℓ} : Set E) := fun k hk ↦ by
    have hmem := lgetL_mem NL k (List.mem_toFinset.mp hk)
    simp only [hnkdef, pow_zero, inv_one, mul_one]
    exact hmemL _ (by simpa [List.all_eq_true] using (hNg _ hmem).2)
  have hdk : ∀ k ∈ Td, dk k ∈ adjoin Kc ({x, y, ℓ} : Set E) := fun k hk ↦ by
    have hmem := lgetL_mem DL k (List.mem_toFinset.mp hk)
    simp only [hdkdef, pow_zero, inv_one, mul_one]
    exact hmemL _ (by simpa [List.all_eq_true] using (hDg _ hmem).2)
  -- the coefficients `n_{k₀}`, `d_{k₁}`
  have hcoefL : ∀ (L0 : List (ℕ × FE)), (L0.map (·.1)).Nodup →
      UE.val x ρ (lUE yN ℓx L0) * (ℓ ^ 0)⁻¹ = ∑ m ∈ (L0.map (·.1)).toFinset,
        (UE.val x ρ (rfUE (lgetN L0 m).1) + UE.val x ρ (rfUE (lgetN L0 m).2) * y) * ℓ ^ m := by
    intro L0 hnd
    rw [pow_zero, inv_one, mul_one, val_lUE, sum_keysN (fun k cf ↦ UE.val x ρ (feUE yN cf) *
      UE.val x ρ ℓx ^ k) L0 hnd]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [val_feUE, hℓv]
    rfl
  have hbm : ∀ (L0 : List (ℕ × FE)), ∀ m ∈ (L0.map (·.1)).toFinset,
      UE.val x ρ (rfUE (lgetN L0 m).1) ∈ adjoin Kc ({x} : Set E) ∧
      UE.val x ρ (rfUE (lgetN L0 m).2) ∈ adjoin Kc ({x} : Set E) := fun L0 m _ ↦ by
    simp only [val_rfUE]
    exact ⟨div_mem (aeval_mem_adj x _) (aeval_mem_adj x _),
      div_mem (aeval_mem_adj x _) (aeval_mem_adj x _)⟩
  have hnzF : ∀ (L0 : List (ℕ × FE)), (L0.map (·.1)).Nodup → ∀ t ∈ L0, fNZ t.2 = true →
      UE.val x ρ (rfUE (lgetN L0 t.1).1) ≠ 0 ∨ UE.val x ρ (rfUE (lgetN L0 t.1).2) ≠ 0 := by
    intro L0 hnd t ht hk
    have hget : lgetN L0 t.1 = t.2 := lgetN_of_mem L0 hnd t ht
    unfold fNZ at hk
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hk
    rw [hget]
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [val_rfUE]
      exact div_ne_zero (hnzE _ h1) (hnzE _ h2)
    · right
      rw [val_rfUE]
      exact div_ne_zero (hnzE _ h1) (hnzE _ h2)
  rw [hval]
  exact QRC.qr_not_elem hC x y θe θo ℓ hx d.P hPsq hPlen hy (toPoly d.Lq) (toPoly d.Ne)
    (toPoly d.Nl) hθe hℓ hLsq' (degree_lt_of_trim_length_lt hdNe)
    (degree_lt_of_trim_length_lt hdNl) d.i1 d.i2
    (by simpa only [coeff_toPoly, cfq] using hwit)
    (toPoly qn) (toPoly mq) (toPoly Mq) q⁻¹ (inv_ne_zero hq0) hθo (hdeg0 mq hmqlen) hmqsq'
    (Tower.coprimeCheck_sound hc1) (Tower.coprimeCheck_sound hc2) (Tower.coprimeCheck_sound hc3)
    (hnz0 Mq hMq0) hgen ev S c hc (UE.val x ρ ax) (UE.val x ρ β1x) (UE.val x ρ β0x)
    (((if ev then θo else θe))′) (hmemb ax han) (hmemb β1x hb1n) (hmemb β0x hb0n) rfl
    Td dk hdk hD Tn nk hnk hN
    k1 (List.mem_toFinset.mpr hk1) _ _ _ (hbm (lgetL DL k1)) (by
      simp only [hdkdef]; exact hcoefL _ hL1nd) tk1.1
    (List.mem_toFinset.mpr (List.mem_map_of_mem htk1)) (hnzF _ hL1nd tk1 htk1 hkey1)
    k0 (List.mem_toFinset.mpr hk0) (fun h' ↦ hk0d (List.mem_toFinset.mp h')) _ _ _
    (hbm (lgetL NL k0)) (by simp only [hnkdef]; exact hcoefL _ hL0nd) tk.1
    (List.mem_toFinset.mpr (List.mem_map_of_mem htk)) (hnzF _ hL0nd tk htk hkey)

/-! ### The deciders -/

/-- The candidate denominators: inverted subterms containing the top arctangent. -/
def invCands (tN : UE) : UE → List UE
  | .inv a => (if tN ∈ a.nodes then [a] else []) ++ invCands tN a
  | .add a b => invCands tN a ++ invCands tN b
  | .mul a b => invCands tN a ++ invCands tN b
  | .neg a => invCands tN a
  | _ => []

/-- The untrusted data for one denominator `D` and one constant `c₀`. -/
def prep (d : QRD) (ev : Bool) (e c0x DEN : UE) :
    Option (UE × UE × FE × UE × UE × UE × List ((ℕ × ℕ) × List (ℕ × FE)) × UE × UE ×
      List (ℕ × List (ℕ × FE)) × List (ℕ × List (ℕ × FE)) × ℕ × ℕ) := do
  let yN := UE.root 2 d.a
  let LN := UE.log d.g
  let ℓx := UE.add LN c0x
  let bN := if ev then UE.atan d.ue else UE.atan d.uo
  let tN := if ev then UE.atan d.uo else UE.atan d.ue
  let ηb := if ev then d.ηe else d.ηo
  let ηt := if ev then d.ηo else d.ηe
  let ηl : FE := ((d.Gn, d.Gd), rfC 0)
  let RD ← qev d.P yN bN tN LN DEN
  if tDegQ RD ≠ 2 then none else
  if !(tPartQ RD 1).isEmpty then none else
  let c2 ← match tPartQ RD 2 with
    | [(((0, 0), 0), c)] => some c
    | _ => none
  let ic2 ← feInv d.P c2
  let Ra := xsc d.P ic2 (tPartQ RD 0)
  let UW ← linZ (.inv DEN) e
  let RW ← qev d.P yN bN tN LN UW.2
  if 1 < tDegQ RW then none else
  let Rb1 := xsc d.P ic2 (tPartQ RW 1)
  let Rb0 := xsc d.P ic2 (tPartQ RW 0)
  let RU ← qev d.P yN bN tN LN UW.1
  let PG := RU.map (·.1.1) |>.eraseDups |>.map fun ij ↦
    (ij, (RU.filter fun t ↦ t.1.1 == ij).map fun t ↦ (t.1.2.toNat, t.2))
  let da := lder d.P ηb ηt ηl Ra
  let ηtX : XPol := [(((0, 0), 0), ηt)]
  let N := xadd (xmul d.P (xmul d.P (xmul d.P [(((0, 0), 0), feC 2)] ηtX) Ra) Rb1) (xmul d.P da Rb0)
  let Δ := xadd (xmul d.P (xmul d.P (xmul d.P [(((0, 0), 0), feC 4)] ηtX) ηtX) Ra) (xmul d.P da da)
  let NL := bGroups N
  let DL := bGroups Δ
  let k0 ← (NL.find? fun t ↦ !(DL.any fun s ↦ s.1 == t.1) && t.2.any fun c ↦ fNZ c.2).map (·.1)
  let k1 ← (DL.find? fun t ↦ t.2.any fun c ↦ fNZ c.2).map (·.1)
  let ax := qUE yN bN tN ℓx Ra
  let β1x := qUE yN bN tN ℓx Rb1
  let β0x := qUE yN bN tN ℓx Rb0
  let Dt ← dUE tN
  let dA ← dUE ax
  pure (UW.1, UW.2, c2, ax, β1x, β0x, PG, Dt, dA, NL, DL, k0, k1)

/-- One denominator and one constant: the data checked by `qrCore`. -/
def qrTry (d : QRD) (ev : Bool) (e c0x DEN : UE) : Option Bool :=
  match prep d ev e c0x DEN with
  | some (U, W, c2, ax, β1x, β0x, PG, Dt, dA, NL, DL, k0, k1) =>
    if qrCore d ev e c0x DEN U W c2 ax β1x β0x PG Dt dA NL DL k0 k1 then some false else none
  | none => none

/-- The constants `c₀`: `0` and the constant logarithms of `e`. -/
def c0Cands (e : UE) : List UE :=
  .cst 0 :: (e.nodes.eraseDups.filter fun n ↦ match n with
    | .log _ => cstX n
    | _ => false)

/-- **One order of the arctangents**: the denominators (at most three) and the constants. -/
def qrAt (d : QRD) (ev : Bool) (e : UE) : Option Bool :=
  let tN := if ev then UE.atan d.uo else UE.atan d.ue
  ((invCands tN e).eraseDups.take 3).findSome? fun DEN ↦
    (c0Cands e).findSome? fun c0x ↦ qrTry d ev e c0x DEN

/-- **Both orders.** -/
def qrD (e : UE) : Option Bool :=
  (findQR e).bind fun d ↦ (qrAt d true e).orElse fun _ ↦ qrAt d false e

/-- `qrD` after the first conic on a line and the second radical normalized. -/
def qrD₁ (e : UE) : Option Bool := asnDC (RNG.rnRun (dzRun qrD)) e

/-- **`qrD₁` after the real branch** of the plan of `brFind`, else directly. -/
def qrB (e : UE) : Option Bool :=
  match brFind e with
  | some pl => brRun qrD₁ pl e
  | none => qrD₁ e

/-! ### Correctness of the deciders -/

lemma qrTry_ok (d : QRD) (ev : Bool) (c0x DEN : UE) : UOK (fun e ↦ qrTry d ev e c0x DEN) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  simp only [qrTry] at h
  split at h
  · split_ifs at h with hc
    obtain rfl := (Option.some.inj h).symm
    simp only [Bool.false_eq_true, false_iff]
    exact qrCore_spec d ev e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hC hconst x ρ hx hR hG
  · cases h

lemma qrAt_ok (d : QRD) (ev : Bool) : UOK (qrAt d ev) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  simp only [qrAt] at h
  obtain ⟨DEN, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨c0x, -, h⟩ := List.exists_of_findSome?_eq_some h
  exact qrTry_ok d ev c0x DEN e ans h K' F' hC hconst x ρ hx hR hG

lemma qrD_ok : UOK qrD := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold qrD at h
  obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.mp h
  rcases res_orElse_some _ _ _ h with h1 | h1
  · exact qrAt_ok d true e ans h1 K' F' hC hconst x ρ hx hR hG
  · exact qrAt_ok d false e ans h1 K' F' hC hconst x ρ hx hR hG

lemma qrD₁_ok : UOK qrD₁ := asnDC_ok _ (RNG.rnRun_ok _ (dzRun_ok _ qrD_ok))

/-- **`qrB` is correct**, under `RealBranch` for the plan of `brFind`. -/
theorem qrB_spec (e : UE) (ans : Bool) (h : qrB e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB1 : ∀ pl, brFind e = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold qrB at h
  split at h
  next pl hpl => exact brRun_spec _ qrD₁_ok pl e ans h hC hconst x ρ hx hR hG (hB1 pl hpl)
  next => exact qrD₁_ok e ans h K' F' hC hconst x ρ hx hR hG

/-- **When to try `qrB`** (the tool's choice): an inverted sum with the squares of two arctangents
of expressions with a square root (arcsines), a logarithm, and no exponential. -/
def qrGate (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  let asn : UE → Bool := fun n ↦ match n with
    | .atan a => a.nodes.any fun m ↦ match m with
      | .root 2 _ => true
      | _ => false
    | _ => false
  decide (2 ≤ (ns.filter asn).length) &&
  (ns.any fun n ↦ match n with
    | .log _ => !cstX n
    | _ => false) &&
  !(ns.any fun n ↦ match n with
    | .exp _ => true
    | _ => false) &&
  invSq e
where
  /-- A square `θ·θ` of an arctangent node. -/
  sqAt : UE → Bool
    | .mul a b => (decide (a = b) && match a with
        | .atan _ => true
        | _ => false) || sqAt a || sqAt b
    | .add a b => sqAt a || sqAt b
    | .neg a => sqAt a
    | _ => false
  /-- An inverted sum containing such a square. -/
  invSq : UE → Bool
    | .inv a => (match a with
        | .add _ _ => sqAt a
        | _ => false) || invSq a
    | .add a b => invSq a || invSq b
    | .mul a b => invSq a || invSq b
    | .neg a => invSq a
    | _ => false

end QR

end Uni
