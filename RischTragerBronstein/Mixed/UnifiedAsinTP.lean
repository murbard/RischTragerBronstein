import RischTragerBronstein.Mixed.UnifiedAsin2
import RischTragerBronstein.Mixed.AsinTPCore

/-!
# Two arcsines over a curve of genus 1: integration by parts, checked

`asin(x) asin(2x)`, `acos(x) acos(2x)`, `x² asin(x) asin(2x)`: after the reading of the first
conic on a line `w` (`asnDC`) and the normalization of the second radical (`RNG.rnRun`), the
integrand is a polynomial in two arctangents `θ_b`, `θ_t` with coefficients in
`F = ℚ(w, y)`, `y² = P(w)` (a curve of genus `1`), one arctangent with a derivative in `ℚ(w)`,
the other with a derivative in `ℚ(w) y`.

* **The reduction** (`TP.reduce`, untrusted): the leading term `a θ_b^i θ_t^j` (the degree in
  `θ_t` first) is removed by `a = h′ + δ_b η_b (+ δ_t η_t when i = 0)`, `h ∈ F` (the linear
  system of an ansatz `h = N/D`, the even and the odd part in `y` apart), so that
  `e = H′ + R`, `H, R ∈ F[θ_b, θ_t]`.
* **The check** (`tpChk`, `tpChk_val`): `e − R ≡ q H′` in the normal forms of `UnifiedAsinEx`
  (`dnf`, `nfF`, `propG`), so `e = (q H)′ + R` in every differential field realizing the nodes.
* **Remainder in `F`** (`tp1`, `tp1_ok`): `R = g` has no arctangent; `∫ e` is elementary iff
  `∫ g` is, decided by `D₀` in the field of `g`, the nodes of `e` put back (`zsum_spec`).
-/

open Polynomial Differential IntermediateField

namespace Uni

open UE

namespace TP

open CPoly

/-! ### Rational functions of `w`, elements of `ℚ(w, y)`, polynomials in two arctangents
(all untrusted) -/

/-- A rational function: numerator, denominator. -/
abbrev RF := CPoly ℚ × CPoly ℚ

/-- The monic greatest common divisor (`[1]` for zero arguments). -/
def pgcd (p q : CPoly ℚ) : CPoly ℚ :=
  let g := trim (egcd p q).1
  if g.isEmpty then [1] else smul (1 / lead g) g

/-- The (exact) quotient. -/
def pquo (p d : CPoly ℚ) : CPoly ℚ := trim (divMod p d).1

/-- The degree (`0` for `0`). -/
def pdeg (p : CPoly ℚ) : ℕ := (trim p).length - 1

/-- Reduced, with a monic denominator. -/
def rfN (r : RF) : RF :=
  let n := trim r.1
  let d := trim r.2
  if n.isEmpty || d.isEmpty then ([], [1]) else
  let g := pgcd n d
  let n' := pquo n g
  let d' := pquo d g
  let c := lead d'
  (smul (1 / c) n', smul (1 / c) d')

def rfAdd (a b : RF) : RF := rfN (add (mul a.1 b.2) (mul b.1 a.2), mul a.2 b.2)
def rfMul (a b : RF) : RF := rfN (mul a.1 b.1, mul a.2 b.2)
def rfNeg (a : RF) : RF := (neg a.1, a.2)
def rfSub (a b : RF) : RF := rfAdd a (rfNeg b)
def rfInv (a : RF) : RF := rfN (a.2, a.1)
def rfDer (a : RF) : RF :=
  rfN (sub (mul (deriv a.1) a.2) (mul a.1 (deriv a.2)), mul a.2 a.2)
def rfC (q : ℚ) : RF := ([q], [1])
def rfP (p : CPoly ℚ) : RF := rfN (p, [1])
def rfZ (a : RF) : Bool := isZero a.1

/-- An element `a₀ + a₁ y` of `ℚ(w, y)`, `y² = P`. -/
abbrev FE := RF × RF

def feZ (a : FE) : Bool := rfZ a.1 && rfZ a.2
def feAdd (a b : FE) : FE := (rfAdd a.1 b.1, rfAdd a.2 b.2)
def feNeg (a : FE) : FE := (rfNeg a.1, rfNeg a.2)
def feSub (a b : FE) : FE := feAdd a (feNeg b)
def feMul (P : CPoly ℚ) (a b : FE) : FE :=
  (rfAdd (rfMul a.1 b.1) (rfMul (rfMul a.2 b.2) (rfP P)),
    rfAdd (rfMul a.1 b.2) (rfMul a.2 b.1))
def feSc (q : ℚ) (a : FE) : FE := (rfMul (rfC q) a.1, rfMul (rfC q) a.2)
def feInv (P : CPoly ℚ) (a : FE) : Option FE :=
  let N := rfSub (rfMul a.1 a.1) (rfMul (rfMul a.2 a.2) (rfP P))
  if rfZ N then none else some (rfMul a.1 (rfInv N), rfNeg (rfMul a.2 (rfInv N)))
/-- `(a₀ + a₁ y)′ = a₀′ + (a₁′ + a₁ P′/(2P)) y`. -/
def feDer (P : CPoly ℚ) (a : FE) : FE :=
  (rfDer a.1, rfAdd (rfDer a.2) (rfMul a.2 (rfN (deriv P, smul 2 P))))
def feC (q : ℚ) : FE := (rfC q, rfC 0)

/-- A polynomial in `θ_b`, `θ_t`: `((i, j), c)` for `c θ_b^i θ_t^j`. -/
abbrev TPol := List ((ℕ × ℕ) × FE)

def tget (R : TPol) (k : ℕ × ℕ) : FE :=
  ((R.find? fun t ↦ t.1 == k).map (·.2)).getD (feC 0)

/-- Add a term. -/
def tadd1 (R : TPol) (k : ℕ × ℕ) (c : FE) : TPol :=
  if R.any (fun t ↦ t.1 == k) then
    (R.map fun t ↦ if t.1 == k then (t.1, feAdd t.2 c) else t).filter fun t ↦ !feZ t.2
  else if feZ c then R else R ++ [(k, c)]

def tadd (R S : TPol) : TPol := S.foldl (fun acc t ↦ tadd1 acc t.1 t.2) R
def tneg (R : TPol) : TPol := R.map fun t ↦ (t.1, feNeg t.2)
def tsub (R S : TPol) : TPol := tadd R (tneg S)
def tmul (P : CPoly ℚ) (R S : TPol) : TPol :=
  R.foldl (fun acc a ↦ S.foldl (fun acc b ↦
    tadd1 acc (a.1.1 + b.1.1, a.1.2 + b.1.2) (feMul P a.2 b.2)) acc) []

/-- The derivative, `θ_b′ = η_b`, `θ_t′ = η_t`. -/
def tder (P : CPoly ℚ) (ηb ηt : FE) (R : TPol) : TPol :=
  R.foldl (fun acc t ↦
    let acc := tadd1 acc t.1 (feDer P t.2)
    let acc := if t.1.1 = 0 then acc else
      tadd1 acc (t.1.1 - 1, t.1.2) (feMul P (feSc t.1.1 t.2) ηb)
    if t.1.2 = 0 then acc else
      tadd1 acc (t.1.1, t.1.2 - 1) (feMul P (feSc t.1.2 t.2) ηt)) []

/-! ### Reading an expression -/

/-- The value of an expression in `F[θ_b, θ_t]`: `y` the node `yN`, `θ_b`, `θ_t` the nodes `bN`,
`tN`; inverses only of elements of `F`. -/
def tev (P : CPoly ℚ) (yN bN tN : UE) : UE → Option TPol
  | .x => some [((0, 0), (([0, 1], [1]), rfC 0))]
  | .cst q => some (if q = 0 then [] else [((0, 0), feC q)])
  | .add a b => do
    let r ← tev P yN bN tN a
    let s ← tev P yN bN tN b
    pure (tadd r s)
  | .mul a b => do
    let r ← tev P yN bN tN a
    let s ← tev P yN bN tN b
    pure (tmul P r s)
  | .neg a => (tev P yN bN tN a).map tneg
  | .inv a => do
    let r ← tev P yN bN tN a
    if r.all (fun t ↦ t.1 == (0, 0)) then
      let i ← feInv P (tget r (0, 0))
      pure [((0, 0), i)]
    else none
  | .root n a => if UE.root n a = yN then some [((0, 0), (rfC 0, rfC 1))] else none
  | .atan a =>
    if UE.atan a = bN then some [((1, 0), feC 1)]
    else if UE.atan a = tN then some [((0, 1), feC 1)] else none
  | .exp _ => none
  | .log _ => none

/-- The element of `F` of an expression without arctangents. -/
def fev (P : CPoly ℚ) (yN : UE) (a : UE) : Option FE := do
  let r ← tev P yN (.cst 0) (.cst 0) a
  if r.all (fun t ↦ t.1 == (0, 0)) then pure (tget r (0, 0)) else none

/-! ### Limited integration in `F`, by an ansatz (untrusted) -/

/-- `x^i`. -/
def xpow (i : ℕ) : CPoly ℚ := List.replicate i 0 ++ [1]

def prodL (l : List (CPoly ℚ)) : CPoly ℚ := l.foldl mul [1]

/-- Solve `∑ xₖ colsₖ = tgt` over `ℚ`. -/
def solveCols (cols : List (CPoly ℚ)) (tgt : CPoly ℚ) : Option (List ℚ) :=
  let n := cols.length
  let len := (tgt :: cols).foldl (fun m c ↦ max m c.length) 0
  let rows := (List.range len).map fun i ↦ cols.map (fun c ↦ c.getD i 0) ++ [tgt.getD i 0]
  match EXS.solveLin n rows with
  | some xs =>
    if isZero (sub (List.zipWith smul xs cols |>.foldl add []) tgt) then some xs else none
  | none => none

/-- `z = h′ + ∑ δₖ ηₖ` (`odd = false`), or `z = h′ + h P′/(2P) + ∑ δₖ ηₖ` (`odd = true`), with
`h ∈ ℚ(w)`, `δₖ ∈ ℚ`. -/
def liRat (P : CPoly ℚ) (odd : Bool) (z : RF) (etas : List RF) : Option (RF × List ℚ) :=
  let dz := trim z.2
  let D := pgcd dz (deriv dz)
  let dks := etas.map fun e ↦ trim e.2
  let Pi := prodL dks
  let degz : Int := (pdeg z.1 : Int) - (pdeg dz : Int)
  let m := pdeg D + (if degz + 1 < 0 then 0 else (degz + 1).toNat) + (if odd then 3 else 2)
  let P2 := if odd then smul 2 P else [1]
  let colN := (List.range (m + 1)).map fun i ↦
    let N := xpow i
    let base := sub (mul (deriv N) D) (mul N (deriv D))
    let t := if odd then add (mul P2 base) (mul (mul N D) (deriv P)) else base
    mul t (mul dz Pi)
  let colD := (List.range etas.length).map fun k ↦
    let others := prodL ((dks.eraseIdx k))
    mul (mul P2 ((etas.getD k (rfC 0)).1)) (mul (mul D D) (mul dz others))
  let tgt := mul (mul P2 z.1) (mul (mul D D) Pi)
  match solveCols (colN ++ colD) tgt with
  | some xs =>
    let N := (List.range (m + 1)).foldl (fun acc i ↦ add acc (smul (xs.getD i 0) (xpow i))) []
    some (rfN (N, D), (List.range etas.length).map fun k ↦ xs.getD (m + 1 + k) 0)
  | none => none

/-- `a = h′ + ∑ δₖ ηₖ` in `F`, each `ηₖ` even (in `ℚ(w)`) or odd (in `ℚ(w) y`). -/
def liF (P : CPoly ℚ) (a : FE) (etas : List FE) : Option (FE × List ℚ) := do
  let ev := etas.filter fun e ↦ rfZ e.2
  let od := etas.filter fun e ↦ rfZ e.1
  if ev.length + od.length ≠ etas.length then none else
  let r0 ← if rfZ a.1 && ev.isEmpty then some (rfC 0, []) else liRat P false a.1 (ev.map (·.1))
  let r1 ← if rfZ a.2 && od.isEmpty then some (rfC 0, []) else liRat P true a.2 (od.map (·.2))
  -- the multipliers in the order of `etas`
  let ds := (etas.foldl (fun (acc : List ℚ × ℕ × ℕ) e ↦
    if rfZ e.2 then (acc.1 ++ [r0.2.getD acc.2.1 0], acc.2.1 + 1, acc.2.2)
    else (acc.1 ++ [r1.2.getD acc.2.2 0], acc.2.1, acc.2.2 + 1)) ([], 0, 0)).1
  pure ((r0.1, r1.1), ds)

/-! ### The reduction (untrusted) -/

/-- The leading key: largest degree in `θ_t`, then in `θ_b`. -/
def lstep (acc : Option ((ℕ × ℕ) × FE)) (t : (ℕ × ℕ) × FE) : Option ((ℕ × ℕ) × FE) :=
  if feZ t.2 then acc else
  match acc with
  | none => some t
  | some s => if t.1.2 > s.1.2 ∨ (t.1.2 = s.1.2 ∧ t.1.1 > s.1.1) then some t else some s

def lead2 (R : TPol) : Option ((ℕ × ℕ) × FE) := R.foldl lstep none

/-- The outcome: the antiderivative part `H` and the remainder `R`, with `stuck` when the
leading coefficient of `R` has no limited integral. -/
structure Red where
  H : TPol
  R : TPol
  stuck : Bool

/-- **The reduction**: `e = H′ + R`. -/
def reduce (P : CPoly ℚ) (ηb ηt : FE) : ℕ → TPol → TPol → Red
  | 0, H, R => ⟨H, R, true⟩
  | fuel + 1, H, R =>
    match lead2 R with
    | none => ⟨H, R, false⟩
    | some ((i, j), a) =>
      if i = 0 ∧ j = 0 then ⟨H, R, false⟩ else
      let etas := if i = 0 then [ηb, ηt] else [ηb]
      match liF P a etas with
      | none =>
        -- stuck: the leading coefficient reduced to `δ_t η_t` when possible
        match liF P a [ηb, ηt] with
        | some (h, ds) =>
          let Hn : TPol := tadd [((i, j), h)] [((i + 1, j), feC (ds.getD 0 0 / (i + 1 : ℚ)))]
          ⟨tadd H Hn, tsub R (tder P ηb ηt Hn), true⟩
        | none => ⟨H, R, true⟩
      | some (h, ds) =>
        let δb := ds.getD 0 0
        let δt := ds.getD 1 0
        let Hn : TPol := tadd (tadd [((i, j), h)] [((i + 1, j), feC (δb / (i + 1 : ℚ)))])
          (if i = 0 then [((0, j + 1), feC (δt / (j + 1 : ℚ)))] else [])
        reduce P ηb ηt fuel (tadd H Hn) (tsub R (tder P ηb ηt Hn))

/-! ### Back to expressions -/

/-- Horner form. -/
def polyUE (p : CPoly ℚ) : UE := p.foldr (fun c acc ↦ .add (.cst c) (.mul .x acc)) (.cst 0)

def rfUE (r : RF) : UE :=
  if trim r.2 = [1] then polyUE r.1 else .mul (polyUE r.1) (.inv (polyUE r.2))

def feUE (yN : UE) (a : FE) : UE :=
  if rfZ a.2 then rfUE a.1
  else if rfZ a.1 then .mul (rfUE a.2) yN
  else .add (rfUE a.1) (.mul (rfUE a.2) yN)

def powUE (b : UE) : ℕ → UE
  | 0 => .cst 1
  | 1 => b
  | n + 1 => .mul (powUE b n) b

def tUE (yN bN tN : UE) (R : TPol) : UE :=
  R.foldl (fun acc t ↦ .add acc (.mul (feUE yN t.2)
    (.mul (powUE bN t.1.1) (powUE tN t.1.2)))) (.cst 0)

/-! ### Finding the nodes -/

/-- The radicand of a square root as a polynomial. -/
def rootPoly (P? : UE) : Option (CPoly ℚ) := do
  let r ← ratOf P?
  let d := trim r.2
  if d.length = 1 then pure (smul (1 / lead d) (trim r.1)) else none

/-- The data of an expression: `P`, the root node, the arctangent nodes with their derivatives
(the one with a derivative in `ℚ(w)` first). -/
structure Data where
  P : CPoly ℚ
  yN : UE
  eN : UE
  oN : UE
  ηe : FE
  ηo : FE

/-- The derivative of `atan u`: `u′/(1 + u²)`. -/
def atanEta (P : CPoly ℚ) (yN u : UE) : Option FE := do
  let v ← fev P yN u
  let d ← feInv P (feAdd (feC 1) (feMul P v v))
  pure (feMul P (feDer P v) d)

def findData (e : UE) : Option Data := do
  let ns := e.nodes.eraseDups
  let roots := ns.filter fun n ↦ match n with
    | .root _ _ => true
    | _ => false
  let atans := ns.filter fun n ↦ match n with
    | .atan _ => true
    | _ => false
  if roots.length ≠ 1 ∨ atans.length ≠ 2 ∨ ns.length ≠ 3 then none else
  let yN ← roots.head?
  let P ← match yN with
    | .root 2 a => rootPoly a
    | _ => none
  if pdeg P < 3 then none else
  let a1 ← atans.head?
  let a2 ← atans.getLast?
  let u1 ← match a1 with
    | .atan u => some u
    | _ => none
  let u2 ← match a2 with
    | .atan u => some u
    | _ => none
  let η1 ← atanEta P yN u1
  let η2 ← atanEta P yN u2
  if rfZ η1.2 && rfZ η2.1 && !rfZ η1.1 && !rfZ η2.2 then
    pure ⟨P, yN, a1, a2, η1, η2⟩
  else if rfZ η2.2 && rfZ η1.1 && !rfZ η2.1 && !rfZ η1.2 then
    pure ⟨P, yN, a2, a1, η2, η1⟩
  else none

/-- The reduction with the bottom arctangent `even = true`: the one with a derivative in `ℚ(w)`. -/
def runRed (d : Data) (evenBottom : Bool) (e : UE) : Option (UE × UE × UE × Red) := do
  let (bN, tN, ηb, ηt) :=
    if evenBottom then (d.eN, d.oN, d.ηe, d.ηo) else (d.oN, d.eN, d.ηo, d.ηe)
  let R0 ← tev d.P d.yN bN tN e
  pure (bN, tN, d.yN, reduce d.P ηb ηt 40 [] R0)

end TP

/-! ### The check `e − R ≡ q H′` -/

namespace TP

open AX LD

/-- **The check**: `H`, `R` with nodes among those of `e`, and `e − R ≡ q H′` in the reduced
normal forms (as `axCheckF`, without the logarithmic and arctangent sums). -/
def tpChkG (fl : List Bool) (e lhs H R : UE) : Bool :=
  H.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && R.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    match dnf (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e)
        (nzT e (fun j ↦ fl.getD j false) 1) (smE e (fun j ↦ fl.getD j false)) H with
    | none => false
    | some rs =>
      match nfF fl e (sInv (.add lhs (.neg R))) with
      | some r => propG (clE e) r rs.2
      | none => false

def tpChk (fl : List Bool) (e H R : UE) : Bool := tpChkG fl e e H R

theorem tpChkG_val {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (fl : List Bool) (e lhs H R : UE) (hR : Realizes x ρ e) (hx : x′ = 1)
    (hfl : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0)
    (h : tpChkG fl e lhs H R = true) :
    ∃ q : ℚ, UE.val x ρ lhs = ((q : E) * UE.val x ρ H)′ + UE.val x ρ R := by
  unfold tpChkG at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hH, hRn⟩, hm⟩ := h
  have hcl := pev_clE x ρ e hR hx
  have hX := nzT_ne x ρ e hR hx _ hfl 1
  split at hm
  · simp at hm
  · next rr hd =>
    split at hm
    · next r hr =>
      have hsm := smE_ok x ρ e hR hx _ hfl
      obtain ⟨-, ⟨n₂, q₂⟩, -, hdv⟩ := dnf_val x ρ _ _ _ _ hfl hcl _ hsm e hR hx hX H rr hH hd
      obtain ⟨⟨n₁, q₁⟩, v₁⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
      rw [val_sInv] at v₁
      obtain ⟨q, hq⟩ := propG_val (clE e) _ hcl r rr.2 hm (mev_ne_zero _ _ _ hfl n₁) q₁
        (mev_ne_zero _ _ _ hfl n₂) q₂
      refine ⟨q, ?_⟩
      have h1 : UE.val x ρ lhs + -UE.val x ρ R = q * (UE.val x ρ H)′ := by
        have := v₁
        simp only [UE.val, AX.ev] at this
        rw [this, hq, hdv]
        rfl
      rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul]
      linear_combination h1
    · simp at hm

theorem tpChk_val {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (fl : List Bool) (e H R : UE) (hR : Realizes x ρ e) (hx : x′ = 1)
    (hfl : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0)
    (h : tpChk fl e H R = true) :
    ∃ q : ℚ, UE.val x ρ e = ((q : E) * UE.val x ρ H)′ + UE.val x ρ R :=
  tpChkG_val x ρ fl e e H R hR hx hfl h

/-! ### Remainder in `F`: decided by `D₀`, the nodes put back -/

/-- The nodes of `e` outside `g`, the outermost first (as `mrgR`). -/
def tpR (e g : UE) : List UE := (e.nodes.eraseDups.filter fun n ↦ !decide (n ∈ g.nodes)).reverse

/-- One order of the arctangents: the reduction, the check, `D₀` on the remainder. -/
def tp1At (D0 : UE → Option Bool) (d : Data) (ev : Bool) (e : UE) : Option Bool :=
  match runRed d ev e with
  | some (bN, tN, yN, r) =>
    if r.stuck || !(r.R.all fun t ↦ t.1 == (0, 0)) then none
    else if tpChk (AX.fList e 2) e (tUE yN bN tN r.H) (tUE yN bN tN r.R) &&
        zOK (tUE yN bN tN r.R) (tpR e (tUE yN bN tN r.R)) then D0 (tUE yN bN tN r.R)
    else none
  | none => none

/-- **Two arctangents, the remainder in `F`** (both answers). -/
def tp1 (D0 : UE → Option Bool) (e : UE) : Option Bool := do
  let d ← findData e
  (tp1At D0 d true e).orElse fun _ ↦ tp1At D0 d false e

/-- **The remainder decides**: `e = (q H)′ + g` (checked), and the decision for `g` in its field
is its decision in the field of `e` (`zsum_spec`). -/
lemma tpRem_ok (D0 : UE → Option Bool) (hD0 : UOK D0) (e H g : UE) (ans : Bool)
    (hchk : tpChk (AX.fList e 2) e H g = true) (hz : zOK g (tpR e g) = true)
    (h : D0 g = some ans) {K' F' : Type} [Field K'] [Field F'] [Algebra K' F'] [Differential K']
    [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  obtain ⟨q, hq⟩ := tpChk_val x ρ _ e H g hR hx (AX.fList_ok x ρ e hR hx 2) hchk
  have hgn : ∀ n ∈ g.nodes, n ∈ e.nodes := by
    unfold tpChk tpChkG at hchk
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
    exact hchk.1.2
  have hRn : ∀ n ∈ tpR e g, n ∈ e.nodes := fun n hn ↦ by
    simp only [tpR, List.mem_reverse, List.mem_filter] at hn
    exact List.mem_eraseDups.mp hn.1
  have hsub : ∀ s ∈ (UE.add g (zsum (tpR e g))).nodes, s ∈ e.nodes := by
    intro s hs
    simp only [UE.nodes, List.mem_append] at hs
    rcases hs with hs | hs
    · exact hgn s hs
    · obtain ⟨m, hm, hsm⟩ := zsum_nodes _ s hs
      exact nodes_sub e m (hRn m hm) s hsm
  have hR' : Realizes x ρ (UE.add g (zsum (tpR e g))) := realizes_mono hsub hR
  have hG' : Gen K' x ρ (UE.add g (zsum (tpR e g))) := gen_sub hG fun s hs ↦ by
    by_cases hsg : s ∈ g.nodes
    · simp only [UE.nodes, List.mem_append]
      exact Or.inl hsg
    · have hsR : s ∈ tpR e g := by
        simp only [tpR, List.mem_reverse, List.mem_filter, decide_eq_true_eq,
          Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨List.mem_eraseDups.mpr hs, hsg⟩
      simp only [UE.nodes, List.mem_append]
      exact Or.inr (nodes_zsum _ s hsR s (self_mem_nodesU e s hs))
  have key := zsum_spec g ans (hD0 g ans h) (tpR e g) hz K' F' hC hconst x ρ hx hR' hG'
  rw [key, hq]
  constructor
  · intro hg
    exact (hasElementaryIntegral_of_deriv _).add hg
  · intro he
    have := he.sub (hasElementaryIntegral_of_deriv (((q : F') * UE.val x ρ H)))
    rwa [add_sub_cancel_left] at this

lemma tp1At_ok (D0 : UE → Option Bool) (hD0 : UOK D0) (d : Data) (ev : Bool) :
    UOK (tp1At D0 d ev) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold tp1At at h
  split at h
  · split_ifs at h with h1 h2
    simp only [Bool.and_eq_true] at h2
    exact tpRem_ok D0 hD0 e _ _ ans h2.1 h2.2 h hC hconst x ρ hx hR hG
  · cases h

/-- **`tp1` is correct.** -/
lemma tp1_ok (D0 : UE → Option Bool) (hD0 : UOK D0) : UOK (tp1 D0) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold tp1 at h
  obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.mp h
  rcases res_orElse_some _ _ _ h with h1 | h1
  · exact tp1At_ok D0 hD0 d true e ans h1 K' F' hC hconst x ρ hx hR hG
  · exact tp1At_ok D0 hD0 d false e ans h1 K' F' hC hconst x ρ hx hR hG

end TP

/-! ### The leading coefficient refuted (both checked) -/

namespace TP

open AX LD CPoly

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma val_polyUE : ∀ p : CPoly ℚ, UE.val x ρ (polyUE p) = aeval x (toPoly p)
  | [] => by simp [polyUE, UE.val]
  | c :: cs => by
    have h : polyUE (c :: cs) = .add (.cst c) (.mul .x (polyUE cs)) := rfl
    rw [h]
    simp only [UE.val, val_polyUE cs, toPoly_cons, map_add, map_mul, aeval_C, aeval_X,
      eq_ratCast]

lemma val_rfUE (r : RF) : UE.val x ρ (rfUE r) = aeval x (toPoly r.1) / aeval x (toPoly r.2) := by
  unfold rfUE
  split_ifs with h
  · rw [val_polyUE, ← toPoly_trim r.2, h]
    simp
  · simp only [UE.val, val_polyUE, div_eq_mul_inv]

lemma val_rfUE_of_zero {r : RF} (h : rfZ r = true) : UE.val x ρ (rfUE r) = 0 := by
  rw [val_rfUE, (isZero_iff _).mp h, map_zero, zero_div]

lemma val_feUE (yN : UE) (a : FE) :
    UE.val x ρ (feUE yN a) = UE.val x ρ (rfUE a.1) + UE.val x ρ (rfUE a.2) * UE.val x ρ yN := by
  unfold feUE
  split_ifs with h1 h2
  · rw [val_rfUE_of_zero x ρ h1, zero_mul, add_zero]
  · rw [UE.val, val_rfUE_of_zero x ρ h2, zero_add]
  · rfl

lemma val_powUE (b : UE) : ∀ n, UE.val x ρ (powUE b n) = UE.val x ρ b ^ n
  | 0 => by simp [powUE, UE.val]
  | 1 => by simp [powUE]
  | n + 2 => by
    rw [show powUE b (n + 2) = .mul (powUE b (n + 1)) b from rfl, UE.val, val_powUE b (n + 1)]
    ring

lemma val_tUE_aux (yN bN tN : UE) : ∀ (R : TPol) (acc : UE),
    UE.val x ρ (R.foldl (fun acc t ↦ .add acc (.mul (feUE yN t.2)
      (.mul (powUE bN t.1.1) (powUE tN t.1.2)))) acc) =
    UE.val x ρ acc + (R.map fun t ↦ UE.val x ρ (feUE yN t.2) *
      (UE.val x ρ bN ^ t.1.1 * UE.val x ρ tN ^ t.1.2)).sum
  | [], acc => by simp
  | t :: R, acc => by
    rw [List.foldl_cons, val_tUE_aux yN bN tN R, List.map_cons, List.sum_cons]
    simp only [UE.val, val_powUE]
    ring

lemma val_tUE (yN bN tN : UE) (R : TPol) :
    UE.val x ρ (tUE yN bN tN R) = (R.map fun t ↦ UE.val x ρ (feUE yN t.2) *
      (UE.val x ρ bN ^ t.1.1 * UE.val x ρ tN ^ t.1.2)).sum := by
  rw [tUE, val_tUE_aux]
  simp [UE.val]

end Val

/-- With distinct keys, the sum over the list is the sum over its keys. -/
lemma sum_keys {M : Type*} [AddCommMonoid M] (g : ℕ × ℕ → FE → M) :
    ∀ R : TPol, (R.map (·.1)).Nodup →
      (R.map fun t ↦ g t.1 t.2).sum = ∑ k ∈ (R.map (·.1)).toFinset, g k (tget R k)
  | [], _ => by simp
  | t :: R, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, List.map_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hnd.1), sum_keys g R hnd.2]
    have h1 : tget (t :: R) t.1 = t.2 := by simp [tget]
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≠ t.1 := fun h ↦ hnd.1 (by rw [← h]; simpa using hk)
    have h2 : tget (t :: R) k = tget R k := by
      simp only [tget, List.find?_cons]
      rw [show (t.1 == k) = false from by simpa using Ne.symm hk']
    rw [h2]

/-! #### Polynomial helpers (untrusted) -/

/-- An antiderivative of a polynomial. -/
def pinteg (p : CPoly ℚ) : CPoly ℚ :=
  0 :: (List.range p.length).map fun i ↦ p.getD i 0 / (i + 1 : ℚ)

def plcm (a b : CPoly ℚ) : CPoly ℚ := pquo (mul a b) (pgcd a b)

/-- The product of the irreducible factors of multiplicity one (Yun). -/
def mult1 (M : CPoly ℚ) : CPoly ℚ :=
  let a0 := pgcd M (deriv M)
  let b1 := pquo M a0
  let c1 := pquo (deriv M) a0
  pgcd b1 (sub c1 (deriv b1))

/-- A pair `(i, j)` with `A_i N_j ≠ A_j N_i`. -/
def wit (A N : CPoly ℚ) : Option (ℕ × ℕ) :=
  let n := max A.length N.length
  (List.range n).findSome? fun i ↦ (List.range n).findSome? fun j ↦
    if A.getD i 0 * N.getD j 0 ≠ A.getD j 0 * N.getD i 0 then some (i, j) else none

/-- The even certificate: `(Q, A, L, N, i, j)`. -/
def evCert (a0 : RF) (re se : CPoly ℚ) : CPoly ℚ × CPoly ℚ × CPoly ℚ × CPoly ℚ × ℕ × ℕ :=
  let Lq := plcm (trim a0.2) (trim se)
  let qr := divMod a0.1 (trim a0.2)
  let A := mul qr.2 (pquo Lq (trim a0.2))
  let Ne := mul re (pquo Lq (trim se))
  let ij := (wit A Ne).getD (0, 0)
  (pinteg qr.1, A, Lq, Ne, ij.1, ij.2)

/-- The odd certificate `(N, m, M₁)` for `a₁ P`. -/
def odCert (a1 : RF) (P qd : CPoly ℚ) (withQ : Bool) : CPoly ℚ × CPoly ℚ × CPoly ℚ :=
  let z := rfMul a1 (rfP P)
  let m0 := mult1 (trim z.2)
  let m1 := pquo m0 (pgcd m0 P)
  let m := if withQ then pquo m1 (pgcd m1 qd) else m1
  (z.1, m, pquo (trim z.2) m)

/-- The data of `η_o = q_n/(q_d P) · y`: `(q_n, m_q, M_q)`, `q_d = m_q M_q`. -/
def oData (ηo1 : RF) (P : CPoly ℚ) : CPoly ℚ × CPoly ℚ × CPoly ℚ :=
  let q := rfMul ηo1 (rfP P)
  let m0 := mult1 (trim q.2)
  let mq := pquo m0 (pgcd m0 P)
  (q.1, mq, pquo (trim q.2) mq)

/-! #### The checks -/

/-- The even certificate checked, for the coefficient `n/d`. -/
def evChk (allowed : Bool) (n d re se : CPoly ℚ)
    (c : CPoly ℚ × CPoly ℚ × CPoly ℚ × CPoly ℚ × ℕ × ℕ) : Bool :=
  let (Q, A, Lq, Ne, i, j) := c
  !isZero d && !isZero Lq &&
    beq (mul n Lq) (mul (add (mul (deriv Q) Lq) A) d) && squarefreeCheck Lq &&
    decide ((trim A).length < (trim Lq).length) && decide ((trim Ne).length < (trim Lq).length) &&
    beq (mul re Lq) (mul Ne se) && !isZero A &&
    (!allowed || decide (A.getD i 0 * Ne.getD j 0 ≠ A.getD j 0 * Ne.getD i 0))

/-- The odd certificate checked, for the coefficient `n/d`. -/
def odChk (allowed : Bool) (n d P qd : CPoly ℚ) (c : CPoly ℚ × CPoly ℚ × CPoly ℚ) : Bool :=
  let (N, m, M1) := c
  !isZero d && beq (mul (mul n P) (mul m M1)) (mul N d) && decide (1 < (trim m).length) &&
    squarefreeCheck m && Tower.Tower2Spec.coprimeCheck m M1 &&
    Tower.Tower2Spec.coprimeCheck m N && Tower.Tower2Spec.coprimeCheck m P && !isZero M1 &&
    (!allowed || Tower.Tower2Spec.coprimeCheck m qd)

/-- The leading key and the keys below it. -/
def leadOK (R : TPol) (i0 j0 : ℕ) : Bool :=
  (R.map (·.1)).Nodup && decide ((i0, j0) ∈ R.map (·.1)) && decide ((i0, j0) ≠ (0, 0)) &&
    (R.map (·.1)).all fun k ↦ decide (k.2 < j0 ∨ (k.2 = j0 ∧ k.1 ≤ i0))

/-- The checks of one order (right-nested). -/
def tp2Core (P : CPoly ℚ) (a ue uo : UE) (d : Data) (ev : Bool) (e : UE) (r : Red) (i0 j0 : ℕ)
    (c : FE) : Bool :=
  let bN := if ev then UE.atan ue else UE.atan uo
  let tN := if ev then UE.atan uo else UE.atan ue
  let re := d.ηe.1.1
  let se := d.ηe.1.2
  let od := oData d.ηo.2 P
  let fl := AX.fList e 2
  let evA := ev || decide (i0 = 0)
  let odA := !ev || decide (i0 = 0)
  e.nodes.all (fun n ↦ decide (n = UE.root 2 a ∨ n = UE.atan ue ∨ n = UE.atan uo)) &&
  (squarefreeCheck P && (decide (1 < (trim P).length) &&
  (primChk true ue re se && (squarefreeCheck se && (!isZero re &&
  (decide ((trim re).length < (trim se).length) &&
  (decide (UE.atan ue ∈ e.nodes) && (decide (UE.atan uo ∈ e.nodes) &&
  (decide (UE.root 2 a ∈ e.nodes) &&
  (tpChkG fl e (.mul (rfUE (od.1, mul od.2.1 od.2.2)) (.inv (.root 2 a))) (.atan uo) (.cst 0) &&
  (!isZero od.1 && (squarefreeCheck od.2.1 && (decide (1 < (trim od.2.1).length) &&
  (Tower.Tower2Spec.coprimeCheck od.2.1 od.2.2 && (Tower.Tower2Spec.coprimeCheck od.2.1 od.1 &&
  (Tower.Tower2Spec.coprimeCheck od.2.1 P && (!isZero od.2.2 &&
  (tpChk fl e (tUE (.root 2 a) bN tN r.H) (tUE (.root 2 a) bN tN r.R) &&
  (leadOK r.R i0 j0 && ((r.R.all fun t ↦ !isZero t.2.1.2 && !isZero t.2.2.2) &&
  (evChk evA c.1.1 c.1.2 re se (evCert c.1 re se) ||
    odChk odA c.2.1 c.2.2 P (mul od.2.1 od.2.2) (odCert c.2 P (mul od.2.1 od.2.2) odA))))))))))))))))))))))

/-- **One order of the arctangents, the leading coefficient refuted.** The only answer is *not
elementary*. -/
def tp2At (d : Data) (ev : Bool) (e : UE) : Option Bool :=
  match d.yN, d.eN, d.oN with
  | .root 2 a, .atan ue, .atan uo =>
    match polyOf a, runRed d ev e with
    | some P, some (_, _, _, r) =>
      match lead2 r.R with
      | some ((i0, j0), c) =>
        if r.stuck && tp2Core P a ue uo d ev e r i0 j0 c then some false else none
      | none => none
    | _, _ => none
  | _, _, _ => none

lemma lstep_cases (acc : Option ((ℕ × ℕ) × FE)) (t : (ℕ × ℕ) × FE) :
    lstep acc t = acc ∨ lstep acc t = some t := by
  unfold lstep
  split_ifs
  · exact Or.inl rfl
  · rcases acc with _ | s
    · exact Or.inr rfl
    · simp only
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl

lemma lead2_mem (R : TPol) {t : (ℕ × ℕ) × FE} (h : lead2 R = some t) : t ∈ R := by
  have key : ∀ (L : TPol) (acc : Option ((ℕ × ℕ) × FE)), (∀ s, acc = some s → s ∈ R) →
      (∀ s ∈ L, s ∈ R) → ∀ s, L.foldl lstep acc = some s → s ∈ R := by
    intro L
    induction L with
    | nil => intro acc hacc _ s h; exact hacc s h
    | cons u L ih =>
      intro acc hacc hL s h
      rw [List.foldl_cons] at h
      refine ih _ ?_ (fun s hs ↦ hL s (List.mem_cons_of_mem _ hs)) s h
      intro s' hs'
      rcases lstep_cases acc u with h1 | h1 <;> rw [h1] at hs'
      · exact hacc s' hs'
      · cases hs'; exact hL u List.mem_cons_self
  exact key R none (by simp) (fun s hs ↦ hs) t h

lemma tget_of_mem : ∀ (R : TPol), (R.map (·.1)).Nodup → ∀ t ∈ R, tget R t.1 = t.2
  | [], _, t, h => by cases h
  | u :: R, hnd, t, ht => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [tget]
    · have hne : u.1 ≠ t.1 := fun h ↦ hnd.1 (by rw [h]; exact List.mem_map_of_mem ht)
      have h2 : tget (u :: R) t.1 = tget R t.1 := by
        simp only [tget, List.find?_cons]
        rw [show (u.1 == t.1) = false from by simpa using hne]
      rw [h2, tget_of_mem R hnd.2 t ht]

universe u in
lemma aeval_mem_adj {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [CharZero Kc]
    [CharZero E] (x : E) (r : ℚ[X]) : aeval x r ∈ adjoin Kc ({x} : Set E) := by
  rw [← aeval_map_algebraMap Kc]
  exact Algebra.adjoin_le (S := (adjoin Kc ({x} : Set E)).toSubalgebra)
    (Set.singleton_subset_iff.mpr (subset_adjoin Kc _ rfl))
    (Polynomial.aeval_mem_adjoin_singleton Kc x)

set_option maxHeartbeats 3200000 in
/-- **`tp2At` is correct**: an answer is *not elementary*, by `tp_not_elem`. -/
theorem tp2At_spec (d : Data) (ev : Bool) (e : UE) (ans : Bool) (h : tp2At d ev e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold tp2At at h
  split at h
  rotate_left
  · cases h
  rename_i a ue uo _ _ _
  split at h
  rotate_left
  · cases h
  rename_i P _ _ _ r hP _
  split at h
  rotate_left
  · cases h
  rename_i i0 j0 c hlead
  split_ifs at h with hchk
  obtain rfl := (Option.some.inj h).symm
  simp only [Bool.false_eq_true, false_iff]
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hstuck, hchk⟩ := hchk
  unfold tp2Core at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true] at hchk
  obtain ⟨hnodes, hPsq, hPlen, hpc, hsesq, hre0, hrese, hmemE, hmemO, hmemY, hchkO, hqn0, hmqsq,
    hmqlen, hc1, hc2, hc3, hMq0, hchkR, hlok, hden, hcert⟩ := hchk
  set y := ρ (UE.root 2 a) with hydef
  set θe := ρ (UE.atan ue) with hθedef
  set θo := ρ (UE.atan uo) with hθodef
  set re := d.ηe.1.1 with hredef
  set se := d.ηe.1.2 with hsedef
  set qn := (oData d.ηo.2 P).1 with hqndef
  set mq := (oData d.ηo.2 P).2.1 with hmqdef
  set Mq := (oData d.ηo.2 P).2.2 with hMqdef
  have hnzE : ∀ q : CPoly ℚ, isZero q = false → aeval x (toPoly q) ≠ 0 :=
    fun q hq ↦ Curves.MT.Front.P_ne_zero hC x hx q hq
  have hnzQ : ∀ q : CPoly ℚ, toPoly q ≠ 0 → isZero q = false := fun q hq ↦ by
    rcases h0 : isZero q
    · rfl
    · exact absurd ((isZero_iff q).mp h0) hq
  have hsqP := squarefreeCheck_sound hPsq
  -- the radical
  have hy : y ^ 2 = aeval x (toPoly P) := (hR.1 2 a hmemY).trans (polyOf_val x ρ a P hP)
  have hP0 : aeval x (toPoly P) ≠ 0 := hnzE P (hnzQ P hsqP.ne_zero)
  have hy0 : y ≠ 0 := fun h0 ↦ hP0 (by rw [← hy, h0]; ring)
  -- `θ_e`
  have hθe : θe′ = aeval x (toPoly re) / aeval x (toPoly se) :=
    prim_deriv true ue re se hpc hC x ρ hx e hR hmemE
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
  -- the field
  have hgen : ∀ z : E, z ∈ adjoin Kc ({x, y, θe, θo} : Set E) := fun z ↦ by
    refine adjoin_le_iff.mpr ?_ (hG z)
    rintro w (rfl | ⟨n, hn, rfl⟩)
    · exact subset_adjoin Kc _ (by simp)
    · rcases hnodes n hn with rfl | rfl | rfl
      · exact subset_adjoin Kc _ (by simp [hydef])
      · exact subset_adjoin Kc _ (by simp [hθedef])
      · exact subset_adjoin Kc _ (by simp [hθodef])
  -- the integrand and the remainder
  obtain ⟨q', hq'⟩ := tpChk_val x ρ _ e _ _ hR hx (AX.fList_ok x ρ e hR hx 2) hchkR
  simp only [leadOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hlok
  obtain ⟨⟨⟨hnd, hS⟩, h00⟩, hlead'⟩ := hlok
  set S := (r.R.map (·.1)).toFinset with hSdef
  set c0 : ℕ × ℕ → E := fun k ↦ UE.val x ρ (rfUE (tget r.R k).1) with hc0def
  set c1 : ℕ × ℕ → E := fun k ↦ UE.val x ρ (rfUE (tget r.R k).2) with hc1def
  have hvalR : UE.val x ρ (tUE (.root 2 a) (if ev then UE.atan ue else UE.atan uo)
      (if ev then UE.atan uo else UE.atan ue) r.R) =
      ∑ k ∈ S, (c0 k + c1 k * y) * (if ev then θe else θo) ^ k.1 *
        (if ev then θo else θe) ^ k.2 := by
    rw [val_tUE, sum_keys (fun k c ↦ UE.val x ρ (feUE (.root 2 a) c) *
      (UE.val x ρ (if ev then UE.atan ue else UE.atan uo) ^ k.1 *
        UE.val x ρ (if ev then UE.atan uo else UE.atan ue) ^ k.2)) r.R hnd]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [val_feUE]
    have e1 : UE.val x ρ (if ev then UE.atan ue else UE.atan uo) = if ev then θe else θo := by
      cases ev <;> rfl
    have e2 : UE.val x ρ (if ev then UE.atan uo else UE.atan ue) = if ev then θo else θe := by
      cases ev <;> rfl
    rw [e1, e2]
    simp only [hc0def, hc1def, UE.val]
    ring
  have hc : ∀ k ∈ S, c0 k ∈ adjoin Kc ({x} : Set E) ∧ c1 k ∈ adjoin Kc ({x} : Set E) :=
    fun k _ ↦ by
      simp only [hc0def, hc1def, val_rfUE]
      exact ⟨div_mem (aeval_mem_adj x _) (aeval_mem_adj x _),
        div_mem (aeval_mem_adj x _) (aeval_mem_adj x _)⟩
  have hcm : ((i0, j0), c) ∈ r.R := lead2_mem r.R hlead
  have hcget : tget r.R (i0, j0) = c := tget_of_mem r.R hnd _ hcm
  obtain ⟨hcd1, hcd2⟩ := hden _ hcm
  have hc0v : c0 (i0, j0) = aeval x (toPoly c.1.1) / aeval x (toPoly c.1.2) := by
    simp only [hc0def, hcget, val_rfUE]
  have hc1v : c1 (i0, j0) = aeval x (toPoly c.2.1) / aeval x (toPoly c.2.2) := by
    simp only [hc1def, hcget, val_rfUE]
  have hnz0 : ∀ q : CPoly ℚ, isZero q = false → toPoly q ≠ 0 := fun q hq h0 ↦ by
    rw [(isZero_iff q).mpr h0] at hq
    cases hq
  have hdeg0 : ∀ m : CPoly ℚ, 1 < (trim m).length → 0 < (toPoly m).natDegree := fun m hm ↦ by
    have htr : trim m ≠ [] := fun h0 ↦ by rw [h0] at hm; simp at hm
    have hL := length_trim htr
    omega
  -- the certificate, in the terms of `tp_not_elem`
  have hcert' : (∃ Q A Lq Ne : ℚ[X],
        c0 (i0, j0) = aeval x (derivative Q) + aeval x A / aeval x Lq ∧
        Squarefree Lq ∧ A.degree < Lq.degree ∧ Ne.degree < Lq.degree ∧
        toPoly re * Lq = Ne * toPoly se ∧
        A ≠ 0 ∧ ((ev = true ∨ i0 = 0) → ∃ i j, A.coeff i * Ne.coeff j ≠ A.coeff j * Ne.coeff i)) ∨
      (∃ N m M1 : ℚ[X], c1 (i0, j0) * aeval x (toPoly P) = aeval x N / aeval x (m * M1) ∧
        0 < m.natDegree ∧ Squarefree m ∧ IsCoprime m M1 ∧ IsCoprime m N ∧
        IsCoprime m (toPoly P) ∧ M1 ≠ 0 ∧
        ((ev = false ∨ i0 = 0) → IsCoprime m (toPoly mq * toPoly Mq))) := by
    rcases hcert with hev | hod
    · left
      generalize evCert c.1 re se = ec at hev
      obtain ⟨Q, A, Lq, Ne, i, j⟩ := ec
      simp only [evChk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        Bool.or_eq_true] at hev
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hev
      have h3' := (beq_iff _ _).mp h3
      simp only [toPoly_mul, toPoly_add, toPoly_deriv] at h3'
      have h7' := (beq_iff _ _).mp h7
      simp only [toPoly_mul] at h7'
      refine ⟨toPoly Q, toPoly A, toPoly Lq, toPoly Ne, ?_, squarefreeCheck_sound h4,
        degree_lt_of_trim_length_lt h5, degree_lt_of_trim_length_lt h6, h7', hnz0 A h8, ?_⟩
      · rw [hc0v]
        have hd0 := hnzE _ h1
        have hL0 := hnzE _ h2
        have h3a := congrArg (aeval x) h3'
        simp only [map_mul, map_add] at h3a
        field_simp
        linear_combination h3a
      · intro hall
        have hA : (ev || decide (i0 = 0)) = true := by
          rcases hall with h | h
          · rw [h]; rfl
          · simp [h]
        rcases h9 with h9 | h9
        · rw [hA] at h9; cases h9
        · exact ⟨i, j, by rw [coeff_toPoly, coeff_toPoly, coeff_toPoly, coeff_toPoly]; exact h9⟩
    · right
      generalize odCert c.2 P (mul mq Mq) (!ev || decide (i0 = 0)) = oc at hod
      obtain ⟨N, m, M1⟩ := oc
      simp only [odChk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        Bool.or_eq_true] at hod
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hod
      have h2' := (beq_iff _ _).mp h2
      simp only [toPoly_mul] at h2'
      refine ⟨toPoly N, toPoly m, toPoly M1, ?_, hdeg0 m h3, squarefreeCheck_sound h4,
        Tower.coprimeCheck_sound h5, Tower.coprimeCheck_sound h6, Tower.coprimeCheck_sound h7,
        hnz0 M1 h8, ?_⟩
      · rw [hc1v]
        have hd0 := hnzE _ h1
        have hm0 : aeval x (toPoly m) ≠ 0 :=
          hnzE _ (hnzQ m (squarefreeCheck_sound h4).ne_zero)
        have hM0 := hnzE _ h8
        have h2a := congrArg (aeval x) h2'
        simp only [map_mul] at h2a
        rw [map_mul]
        field_simp
        linear_combination h2a
      · intro hall
        have hA : (!ev || decide (i0 = 0)) = true := by
          rcases hall with h | h
          · rw [h]; rfl
          · simp [h]
        rcases h9 with h9 | h9
        · rw [hA] at h9; cases h9
        · have := Tower.coprimeCheck_sound h9
          rwa [toPoly_mul] at this
  intro hEl
  refine TPC.tp_not_elem hC x y θe θo hx P hPsq hPlen hy (toPoly re) (toPoly se) hθe
    (squarefreeCheck_sound hsesq) (degree_lt_of_trim_length_lt hrese) (hnz0 re hre0)
    (toPoly qn) (toPoly mq) (toPoly Mq) q⁻¹ (inv_ne_zero hq0) hθo (hdeg0 mq hmqlen) hmqsq'
    (Tower.coprimeCheck_sound hc1) (Tower.coprimeCheck_sound hc2) (Tower.coprimeCheck_sound hc3)
    (hnz0 Mq hMq0) hgen ev S c0 c1 hc i0 j0 (List.mem_toFinset.mpr hS)
    (fun k hk ↦ hlead' k (List.mem_toFinset.mp hk)) h00 hcert' ?_
  rw [← hvalR]
  have := hEl.sub (hasElementaryIntegral_of_deriv
    ((q' : E) * UE.val x ρ (tUE (.root 2 a) (if ev then UE.atan ue else UE.atan uo)
      (if ev then UE.atan uo else UE.atan ue) r.H)))
  rwa [hq', add_sub_cancel_left] at this

lemma tp2At_ok (d : Data) (ev : Bool) : UOK (tp2At d ev) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦ tp2At_spec d ev e ans h hC x ρ hx hR hG

/-- **Two arctangents, the leading coefficient refuted** (not elementary only). -/
def tp2 (e : UE) : Option Bool :=
  (findData e).bind fun d ↦ (tp2At d true e).orElse fun _ ↦ tp2At d false e

lemma tp2_ok : UOK tp2 := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold tp2 at h
  obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.mp h
  rcases res_orElse_some _ _ _ h with h1 | h1
  · exact tp2At_ok d true e ans h1 K' F' hC hconst x ρ hx hR hG
  · exact tp2At_ok d false e ans h1 K' F' hC hconst x ρ hx hR hG

/-- **Two arctangents over a curve of genus 1**: the remainder in `F` decided by `D₀`, or the
leading coefficient refuted. -/
def tpD (D0 : UE → Option Bool) (e : UE) : Option Bool := (tp1 D0 e).orElse fun _ ↦ tp2 e

lemma tpD_ok (D0 : UE → Option Bool) (hD0 : UOK D0) : UOK (tpD D0) :=
  (tp1_ok D0 hD0).orElse tp2_ok

end TP

/-- **Two arcsines over two conics of genus 1**: the first conic read on a line (`asnDC`), the
second radical normalized to a polynomial radicand (`RNG.rnRun`), the zero terms dropped, then
`TP.tpD` (integration by parts checked; the remainder decided by `D₀`, or the leading coefficient
refuted by `tp_not_elem`). -/
def asnTP (D0 : UE → Option Bool) (e : UE) : Option Bool :=
  asnDC (RNG.rnRun (dzRun (TP.tpD D0))) e

/-- **`asnTP` is correct**, for a correct `D₀`. -/
theorem asnTP_spec (D0 : UE → Option Bool) (hD0 : UOK D0) (e : UE) (ans : Bool)
    (h : asnTP D0 e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  asnDC_ok _ (RNG.rnRun_ok _ (dzRun_ok _ (TP.tpD_ok D0 hD0))) e ans h Kc E hC hconst x ρ hx hR hG

/-- `asnTP` with `uDecideS` for the remainder: **correct for every search**. -/
theorem asnTPS_spec (search : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : asnTP (fun g ↦ uDecideS (search g) g) e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  asnTP_spec _ (fun g ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uDecideS_spec (search g) g ans h hC hconst x ρ hx hR hG) e ans h hC hconst x ρ hx hR hG

/-- **When to try `asnTP`** (the tool's choice, no part of a theorem): two arctangents, the other
nodes square roots of polynomials of degree at most `2` in two classes whose compositum has genus
`1` (`a b/gcd(a, b)²` with more than two branch points). -/
def asnTPGate (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  decide ((ns.filter fun n ↦ match n with
    | .atan _ => true
    | _ => false).length = 2) &&
  (ns.all fun n ↦ match n with
    | .atan _ => true
    | .root 2 a => (radPoly? a).isSome
    | _ => false) &&
  match conClasses e with
  | [a, b] => decide (2 < branchN a b)
  | _ => false

end Uni
