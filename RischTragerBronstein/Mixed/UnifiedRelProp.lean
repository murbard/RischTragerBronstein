import RischTragerBronstein.Mixed.UnifiedRel
import RischTragerBronstein.Mixed.PellFast

/-!
# Relation cases on `θ² = A(x, t)`, `t = exp(b)`: the proposal, and the decider

For `e = e₁ θ` with `e₁ ∈ ℚ(x)(t)` whose poles `t = cⱼ` are rational constants with ordinates
`βⱼ = √A(cⱼ) ∈ ℚ(x)`: the family `U = (θ − h)/(θ + h)`, `h ∈ ℚ(x)[t]` interpolating
`(cⱼ, ±βⱼ)` (and possibly the point above `t = 0`). Then

    U′/U = W θ,   W = (A′ h − 2 A h′)/(A (A − h²)),

and `c` is the constant for which `e₁ − c W` has no pole at `c₁`. The proposal is accepted (by
this untrusted code) when `(e₁ − c W) A` has no pole at a finite `t ≠ 0`; it returns the
logarithmic terms `c log(θ − h) − c log(θ + h)` and the remainder `(e₁ − c W) A / θ` in lowest
terms.

Everything here up to `relProp` is **untrusted**: the proposal is checked by `REL.relCheck`.

`uDecideRel`: `relE` or `relRun` with the deciders `uDecideS` (search `srch`) and `uDecideTw` on
the remainder; **`uDecideRel_spec`** (the shape of `uDecideS_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace RelP

open PellManin.Fast UE

/-! ### `ℚ(x)[t]` and `ℚ(x)(t)` (untrusted arithmetic) -/

/-- A polynomial in `t` over `ℚ(x)`, constant coefficient first, no trailing zero. -/
abbrev KP := List FR

def fz (a : FR) : Bool := a.1.size == 0
def fone : FR := (#[1], #[1])
def fdiv (a b : FR) : FR := fmul a (finv b)
def fQ (q : ℚ) : FR := (ofQ [q] [1]).getD zero

def ktrim (p : KP) : KP := (p.reverse.dropWhile fz).reverse

def kaddR : KP → KP → KP
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => fadd a b :: kaddR p q

def kadd (p q : KP) : KP := ktrim (kaddR p q)
def kscale (c : FR) (p : KP) : KP := if fz c then [] else p.map (fmul c)
def kneg (p : KP) : KP := p.map fneg
def ksub (p q : KP) : KP := kadd p (kneg q)

def kmul : KP → KP → KP
  | [], _ => []
  | a :: p, q =>
    let r := kmul p q
    kadd (kscale a q) (if r.isEmpty then [] else zero :: r)

def kdivLoop (b : KP) (lb : FR) : ℕ → KP → KP → KP × KP
  | 0, q, r => (q, r)
  | n + 1, q, r =>
    if r.length < b.length then (q, r) else
      let c := fdiv (r.getLastD zero) lb
      let m : KP := List.replicate (r.length - b.length) zero ++ [c]
      kdivLoop b lb n (kadd q m) (ksub r (kmul m b))

/-- Quotient and remainder by `b ≠ 0`. -/
def kdivmod (a b : KP) : KP × KP := kdivLoop b (b.getLastD fone) (a.length + 1) [] a

def kmonic (p : KP) : KP := p.map (fmul (finv (p.getLastD fone)))

def kgcdLoop : ℕ → KP → KP → KP
  | 0, a, _ => a
  | n + 1, a, b => if b.isEmpty then a else kgcdLoop n b (kdivmod a b).2

def kgcd (a b : KP) : KP := kmonic (kgcdLoop (a.length + b.length + 2) a b)

/-- The value at `c`. -/
def keval (p : KP) (c : FR) : FR := p.foldr (fun a acc ↦ fadd a (fmul c acc)) zero

def kDaux (b' : FR) : ℕ → KP → KP
  | _, [] => []
  | k, a :: p => fadd (fderiv a) (fmul (fmul (fQ k) b') a) :: kDaux b' (k + 1) p

/-- The derivation `d/dx` with `t′ = b′ t`. -/
def kD (b' : FR) (p : KP) : KP := ktrim (kDaux b' 0 p)

/-- A fraction in lowest terms, the denominator monic. -/
abbrev Kt := KP × KP

def tz : Kt := ([], [fone])
def tone : Kt := ([fone], [fone])
def tOfK (p : KP) : Kt := (p, [fone])

def tmk (n d : KP) : Kt :=
  if n.isEmpty then tz else
  let g := kgcd n d
  let n' := (kdivmod n g).1
  let d' := (kdivmod d g).1
  let l := finv (d'.getLastD fone)
  (kscale l n', kscale l d')

def tadd (a b : Kt) : Kt := tmk (kadd (kmul a.1 b.2) (kmul b.1 a.2)) (kmul a.2 b.2)
def tmul (a b : Kt) : Kt := tmk (kmul a.1 b.1) (kmul a.2 b.2)
def tneg (a : Kt) : Kt := (kneg a.1, a.2)
def tinv (a : Kt) : Option Kt := if a.1.isEmpty then none else some (tmk a.2 a.1)

/-- `u + v θ` for an expression over `x`, the exponential node `T` and the root node `R`
(`θ² = A`). -/
def ev2 (T R : UE) (A : KP) : UE → Option (Kt × Kt)
  | .x => some (tOfK [(#[0, 1], #[1])], tz)
  | .cst q => some (if q = 0 then tz else tOfK [fQ q], tz)
  | .add a b => do
    let p ← ev2 T R A a
    let q ← ev2 T R A b
    pure (tadd p.1 q.1, tadd p.2 q.2)
  | .mul a b => do
    let p ← ev2 T R A a
    let q ← ev2 T R A b
    pure (tadd (tmul p.1 q.1) (tmul (tOfK A) (tmul p.2 q.2)),
      tadd (tmul p.1 q.2) (tmul p.2 q.1))
  | .neg a => (ev2 T R A a).map fun p ↦ (tneg p.1, tneg p.2)
  | .inv a => do
    let p ← ev2 T R A a
    let ni ← tinv (tadd (tmul p.1 p.1) (tneg (tmul (tOfK A) (tmul p.2 p.2))))
    pure (tmul p.1 ni, tneg (tmul p.2 ni))
  | .exp a => if UE.exp a = T then some (tOfK [zero, fone], tz) else none
  | .root n a => if UE.root n a = R then some (tz, tone) else none
  | _ => none

/-! ### Rational roots, square roots -/

def isCst (a : FR) : Bool := a.1.size ≤ 1 && a.2.size == 1

def cstOf (a : FR) : ℚ := ((a.1.getD 0 0 : Int) : ℚ) / ((a.2.getD 0 1 : Int) : ℚ)

def divisors (n : ℕ) : List ℕ := (List.range (min n 3000 + 1)).filter fun d ↦ 0 < d && n % d == 0

/-- The nonzero rational constants `c` with `p(c) = 0`: the common roots of the coefficients
of the powers of `x`, among the rational roots of one of them. -/
def ratRoots (p : KP) : List ℚ :=
  let ps := kscale (sclFR p) p
  let m := ps.foldl (fun a c ↦ max a c.1.size) 0
  let slices : List (List Int) := (List.range m).map fun i ↦ ps.map fun c ↦ c.1.getD i 0
  match slices.find? fun sl ↦ sl.any (· != 0) with
  | none => []
  | some sl =>
    let zs := ((sl.dropWhile (· == 0)).reverse.dropWhile (· == 0)).reverse
    let a0 := (zs.headD 0).natAbs
    let an := (zs.getLastD 0).natAbs
    let cands := ((divisors a0).flatMap fun n ↦ (divisors an).flatMap fun d ↦
      [(n : ℚ) / d, -((n : ℚ) / d)]).eraseDups
    cands.filter fun c ↦ fz (keval p (fQ c))

def sqrtLoop (f : Array ℚ) (m : ℕ) (s0 : ℚ) : ℕ → ℕ → Array ℚ → Array ℚ
  | 0, _, sd => sd
  | n + 1, i, sd =>
    let conv := (List.range (i - 1)).foldl
      (fun acc j ↦ acc + sd.getD (j + 1) 0 * sd.getD (i - 1 - j) 0) 0
    sqrtLoop f m s0 n (i + 1) (sd.push ((f.getD (2 * m - i) 0 - conv) / (2 * s0)))

/-- A square root in `ℚ(x)`. -/
def fsqrt (v : FR) : Option FR :=
  if fz v then some zero else
  let f := (mul v.1 v.2).toList.map fun c ↦ (c : ℚ)
  if f.length % 2 = 0 then none else
  let m := (f.length - 1) / 2
  (RTX.RTS.ratSqrt (f.getLastD 0)).bind fun s0 ↦
    let sd := sqrtLoop f.toArray m s0 m 1 #[s0]
    (ofQ sd.toList.reverse [1]).bind fun s ↦
      let r := fmul s (finv (v.2, #[1]))
      if fz (fadd (fmul r r) (fneg v)) then some r else none

/-- The interpolation polynomial through the points `(cⱼ, vⱼ)`. -/
def interp (pts : List (ℚ × FR)) : KP :=
  pts.foldl (fun acc p ↦
    let others := (pts.filter fun q ↦ q.1 != p.1).map (·.1)
    let num : KP := others.foldl (fun (P : KP) c ↦ kmul P [fQ (-c), fone]) [fone]
    let den : ℚ := others.foldl (fun d c ↦ d * (p.1 - c)) 1
    kadd acc (kscale (fmul p.2 (fQ den⁻¹)) num)) []

/-- The sign patterns of a list of ordinates, the first positive. -/
def signs : List (ℚ × FR) → List (List (ℚ × FR))
  | [] => [[]]
  | p :: ps => (signs ps).flatMap fun l ↦ [p :: l, (p.1, fneg p.2) :: l]

/-! ### Expressions -/

def powU (T : UE) : ℕ → UE
  | 0 => .cst 1
  | 1 => T
  | k + 1 => .mul (powU T k) T

/-- An integer polynomial in `x`. -/
def ipU (p : IP) : UE :=
  let ts := (p.toList.zip (List.range p.size)).filter fun a ↦ a.1 != 0
  match ts.map fun a ↦ (if a.2 = 0 then UE.cst a.1 else
      if a.1 = 1 then powU .x a.2 else UE.mul (.cst a.1) (powU .x a.2)) with
  | [] => .cst 0
  | t :: ts => ts.foldl .add t

def frU (a : FR) : UE := if a.2 == #[1] then ipU a.1 else .mul (ipU a.1) (.inv (ipU a.2))

/-- A polynomial in `T` with coefficients in `ℚ(x)`. -/
def kpU (T : UE) (p : KP) : UE :=
  let ts := (p.zip (List.range p.length)).filter fun a ↦ !fz a.1
  match ts.map fun a ↦ (if a.2 = 0 then frU a.1 else
      if a.1 == fone then powU T a.2 else UE.mul (frU a.1) (powU T a.2)) with
  | [] => .cst 0
  | t :: ts => ts.foldl .add t

/-- Numerator and denominator with coefficients in `ℤ[x]`, as an expression. -/
def ktU (T : UE) (r : Kt) : UE :=
  let s := sclFR (r.1 ++ r.2)
  let n := kscale s r.1
  let d := kscale s r.2
  if d == [fone] then kpU T n else .mul (kpU T n) (.inv (kpU T d))

/-! ### The proposal -/

/-- `p` without its factors `t − c`. -/
def stripRoot (c : FR) : ℕ → KP → KP
  | 0, p => p
  | n + 1, p =>
    let qr := kdivmod p [fneg c, fone]
    if qr.2.isEmpty then stripRoot c n qr.1 else p

/-- One candidate `h`: the constant `c` and the remainder `(e₁ − c W) A`. -/
def tryH (b' : FR) (A : KP) (e1 : Kt) (cs : List ℚ) (h : KP) : Option (ℚ × Kt) := do
  let D := ksub A (kmul h h)
  if D.isEmpty then none
  -- `A − h²` vanishes at the poles and at `t = 0` only (another zero is a zero or a pole of
  -- `U`, hence a pole of the remainder): tested first, by divisions by `t − c` alone
  if 1 < ((0 :: cs).foldl (fun p c ↦ stripRoot (fQ c) p.length p) D).length then none
  let Wn := ksub (kmul (kD b' A) h) (kscale (fQ 2) (kmul A (kD b' h)))
  if Wn.isEmpty then none
  let W := tmk Wn (kmul A D)
  let rho := tmul e1 (← tinv W)
  let c1 ← cs.head?
  let dv := keval rho.2 (fQ c1)
  if fz dv then none
  let cv := fdiv (keval rho.1 (fQ c1)) dv
  if !isCst cv || fz cv then none
  let c := cstOf cv
  let Rm := tadd e1 (tneg (tmul (tOfK [fQ c]) W))
  if cs.any fun cj ↦ fz (keval Rm.2 (fQ cj)) then none
  let G := tmul Rm (tOfK A)
  -- no pole left at a finite `t ≠ 0`
  if !(G.2.dropLast.all fz) then none
  pure (c, G)

/-- **The proposal** (untrusted): the logarithmic terms and the remainder. -/
def relProp (e : UE) : Option (List (ℚ × UE) × UE) := do
  let nd := e.nodes.eraseDups
  if nd.length ≠ 2 then none
  let R ← nd.find? fun n ↦ match n with
    | .root 2 _ => true
    | _ => false
  let T ← nd.find? fun n ↦ match n with
    | .exp _ => true
    | _ => false
  let aU ← match R with
    | .root _ a => some a
    | _ => none
  let b ← match T with
    | .exp b => some b
    | _ => none
  let bp ← polyOf b
  let b' ← ofQ ((bp.drop 1).zip (List.range bp.length) |>.map fun a ↦ a.1 * (a.2 + 1)) [1]
  let Ae ← ev2 T .x [] aU
  if !(Ae.1.2 == [fone]) then none
  let A := Ae.1.1
  if A.length < 4 then none
  let ev ← ev2 T R A e
  if !ev.1.1.isEmpty then none
  let e1 := ev.2
  let cs := ratRoots e1.2
  if cs.isEmpty || 3 < cs.length then none
  let pts ← cs.mapM fun c ↦ (fsqrt (keval A (fQ c))).map fun β ↦ (c, β)
  let pat := match pts with
    | [] => []
    | p :: ps => (signs ps).map fun l ↦ p :: l
  let pat0 := match fsqrt (keval A zero) with
    | some β0 => pat.flatMap fun l ↦ [l ++ [((0 : ℚ), β0)], l ++ [((0 : ℚ), fneg β0)]]
    | none => []
  let (h, c, Rm) ← (pat ++ pat0).findSome? fun l ↦
    let h := interp l
    (tryH b' A e1 cs h).map fun r ↦ (h, r)
  let hU := kpU T h
  let Ls : List (ℚ × UE) := [(c, .add R (.neg hU)), (-c, .add R hU)]
  if Rm.1.isEmpty then pure (Ls, .cst 0)
  else pure (Ls, .mul (ktU T Rm) (.inv R))

/-- **A gate for the tool**: a proposal exists. -/
def relGate (e : UE) : Bool := (relProp e).isSome

end RelP

/-! ### The decider -/

open REL

/-- **The relation case**: the proposal of `relProp`, checked; *elementary* when the remainder
is `0`, else the decision of `uDecideS` (search `srch`) or `uDecideTw` on the remainder. -/
def uDecideRel (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) :
    Option Bool :=
  (RelP.relProp e).bind fun p ↦
    (relE p.1 e).orElse fun _ ↦
      relRun (fun e' ↦ (uDecideS (srch e') e').orElse fun _ ↦ uDecideTw e') p.1 p.2 e

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideRel` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideRel_spec (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : uDecideRel srch e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideRel at h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.mp h
  cases h1 : relE p.1 e with
  | some b =>
    rw [h1] at h
    cases h
    exact relE_spec p.1 e ans h1 x ρ hx hR
  | none =>
    rw [h1] at h
    simp only [Option.orElse_none] at h
    refine relRun_spec (Kc := Kc) _ p.1 p.2 e ans h x ρ hx hR hG fun h' hR' hG' ↦ ?_
    cases h2 : uDecideS (srch p.2) p.2 with
    | some b =>
      rw [h2] at h'
      cases h'
      exact uDecideS_spec _ _ ans h2 hC hconst x ρ hx hR' hG'
    | none =>
      rw [h2] at h'
      simp only [Option.orElse_none] at h'
      exact uDecideTw_spec _ ans h' hC hconst x ρ hx hR' hG'

end Uni
