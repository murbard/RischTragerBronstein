import RischTragerBronstein.Mixed.RelMumN
import RischTragerBronstein.Mixed.MumChainProp
import RischTragerBronstein.Mixed.UnifiedKappa

/-!
# The elementary side guided by the residues: torsion relations of any order (a122)

a109's `relPropMN` tries the multiplicity vectors `nₖ ∈ [−4, 4]` of total degree `≤ 12` on the
pole orbits `(Sₖ, ±Yₖ)` (`A ≡ Yₖ²` modulo `Sₖ`). Here the vector is read off the integrand: at a
simple pole orbit `Sₖ` the residue of `e₁ θ dx` on the sheet `θ = Yₖ` is
`num Yₖ / (b′ t (den/Sₖ) Sₖ′)` modulo `Sₖ`; when every one of them is a constant `cₖ ∈ ℚ`, an
elementary integral is `c log(U/Ū) + …` with `U` vanishing on `m ∑ nₖ (Sₖ, Yₖ)`, `n` the primitive
integer vector of the `cₖ` and `m` the order of the class of `D = ∑ nₖ (Sₖ, Yₖ) − (∑ |nₖ| deg Sₖ) ∞`.
The points above `t = 0` enter as an orbit when `e₁` is regular there and `A(0)` is a nonzero
square (`dx = dt/(b′ t)` gives them the residue `e₁(0) θ(0)/b′`). On a curve of odd degree the
order `m` is read at two good primes by Cantor's algorithm (a111's `orderOf`: the reduction is
injective on torsion); different orders mean no torsion and no search. On a curve of even degree
the multiples `m ≤ 6` are tried. Then a108's `searchM` with larger bounds (`searchMC`: at most 48
zeros and 52 unknowns) on the Mumford pair of `m n` (a109's `pairOf`), the norm
`U Ū = c₀ tʲ ∏ Sₖ^{eₖ}` factored, and the constant `c` and the remainder `e′` of a108's `tryUM`.

Everything up to `relPropT` and `kapCandsT` is **untrusted**. `RLT.relCheckT` checks
`(e − e′) U Ū = c (U′ Ū − Ū′ U)` and `U Ū = c₀ ∏ fs` in the normal forms of a108's `relCheck`,
every factor of `fs` known nonzero (`nzNF`): `U` is never inverted there (the normal forms of
`relCheck` need `U ≠ 0`, which their nonzero tests do not reach when the norm has more than nine
terms in `t`), and the denominators of `e` get 16 levels of the nonzero test (`zeroNFK 16`).
Then **`relCheckT_iff`**: `e` has an elementary integral iff `e′` has one. `uDecideRelT D`
answers *elementary* when `e′ = 0` and otherwise decides `e′` by `dF D` (**`uDecideRelT_ok`**);
`uDecideRelTK` first twists by a constant `κ` (a88's `kapRun`, **`uDecideRelTK_ok`**): on
`√(e⁵ˣ + 2e²ˣ − 1)/(e³ˣ + 2)` (a111's order-8 quintic) the residues lie in `i ℚ`, the class has
order 8 on the twist, and the remainder is the holomorphic `−(19t + 5) dt/(24 √g)`: *not
elementary*.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace RelPT

open PellManin.Fast UE RelP RelPE RelPM RelPMN

/-- A proposal: `e = c (U′/U − Ū′/Ū) + e′`, `U Ū = c₀ ∏ fs`, the remainder `e′` and, when
found, `F` with `F′ = e′`. -/
abbrev PT := ℚ × ℚ × UE × UE × List UE × UE × Option UE

/-- `p` divided by `S` as often as it divides, with the count. -/
def stripC (S : CPoly ℚ) : ℕ → CPoly ℚ → ℕ → CPoly ℚ × ℕ
  | 0, p, k => (p, k)
  | n + 1, p, k =>
    let qr := CPoly.divMod p S
    if (CPoly.trim qr.2).isEmpty then stripC S n (CPoly.trim qr.1) (k + 1) else (p, k)

/-- (`propUM` with the norm factored.) From the null vector `v`: `U = p + q θ`, the constants
`c` with remainder `0` (`tryUM`), and `N = p² − A q² = c₀ tʲ ∏ Sₖ^{eₖ}` over the factors `Ss`. -/
def propUT (Ss : List (CPoly ℚ)) (SK : KP) (T R : UE) (b' : FR) (A : KP) (e1 : Kt) (v : List FR)
    (dp : ℕ) : List PT :=
  let s := sclFR v
  let p := ktrim ((v.take (dp + 1)).map (fmul s))
  let q := ktrim ((v.drop (dp + 1)).map (fmul s))
  let sg := if lead (q.getLastD fone).1 < 0 then fQ (-1) else fone
  let p := kscale sg p
  let q := kscale sg q
  match qOfK (ksub (kmul p p) (kmul A (kmul q q))) with
  | none => []
  | some N =>
    let N := CPoly.trim N
    let (N1, j) := stripC [0, 1] N.length N 0
    let (Nr, fs) := Ss.foldl (fun (acc : CPoly ℚ × List (CPoly ℚ)) S ↦
      let (Q, k) := stripC S acc.1.length acc.1 0
      (Q, acc.2 ++ List.replicate k S)) (N1, [])
    if Nr.length ≠ 1 then [] else
    let c0 := Nr.headD 0
    let pU := kpU T p
    let qR := if q == [fone] then R else UE.mul (kpU T q) R
    let fsU : List UE := List.replicate j T ++ fs.map fun S ↦ kpU T (kOfQ S)
    (tryUM SK b' A e1 [] p q).map fun r ↦
      (r.1, c0, .add pU qR, .add pU (.neg qR), fsU,
        if r.2.1.1.isEmpty then UE.cst 0 else UE.mul (ktU T r.2.1) (.inv R),
        r.2.2.map fun B ↦ UE.mul (ktU T B) R)

/-- a108's `searchM` with the bounds as parameters: at most `maxM` zeros and `maxU` unknowns. -/
def searchMC (maxM maxU : ℕ) (Ss : List (CPoly ℚ)) (T R : UE) (b' : FR) (A : KP) (e1 : Kt)
    (S Y0 : CPoly ℚ) : List PT :=
  let dA : ℕ := A.length - 1
  let g : ℕ := dA / 2
  let s0 : Option FR := if dA % 2 = 0 then fsqrt (A.getLastD zero) else none
  let M : ℕ := (CPoly.trim S).length - 1
  let trySys : ℕ → ℕ → List (List FR) → List PT :=
    fun dp dq rows ↦
      if maxU < dp + dq + 2 then [] else
        (nullFR (dp + dq + 2) rows).flatMap fun v ↦ propUT Ss (kOfQ S) T R b' A e1 v dp
  let sys : List (Unit → List PT) :=
    if maxM < M then []
    else if dA % 2 = 1 then
      if M < dA then [] else
        [fun _ ↦ trySys (M / 2) ((M - dA) / 2) (rowsOrb S Y0 (M / 2) ((M - dA) / 2))]
    else
      let d0 := max g ((M + 1) / 2)
      [d0, d0 + 1].flatMap fun (d : ℕ) ↦
        let dq := d - g
        if 2 * d = M then [fun _ ↦ trySys d dq (rowsOrb S Y0 d dq)]
        else match s0 with
          | none => []
          | some s => [s, fneg s].map fun (sg : FR) ↦ fun _ ↦
            trySys d dq (rowsOrb S Y0 d dq ++ rowsInf A g d dq sg ((M : ℤ) - d + 1) d)
  (sys.foldl (fun (st : Option PT) (th : Unit → List PT) ↦
    if st.isSome then st else (th ()).head?) none).toList

/-- The residue of `num θ / (b′ t den)` at the roots of `S` on the sheet `θ = Y₀`, when `S` is a
simple factor of `den` and the residue is a constant. -/
def resConst (num den S Y0 : CPoly ℚ) (bq : ℚ) : Option ℚ := do
  let (rest, r0) := CPoly.divMod den S
  if !(CPoly.trim r0).isEmpty then none
  if (CPoly.trim (CPoly.divMod rest S).2).isEmpty then none
  let d := CPoly.mul (CPoly.smul bq [0, 1]) (CPoly.mul rest (CPoly.deriv S))
  let i ← invMod d S
  let r := CPoly.trim (CPoly.divMod (CPoly.mul (CPoly.mul num Y0) i) S).2
  if r.length ≤ 1 then some (r.headD 0) else none

/-- The primitive integer vector of rational numbers (not all zero). -/
def primVec (cs : List ℚ) : List ℤ :=
  let L : ℕ := cs.foldl (fun a c ↦ Nat.lcm a c.den) 1
  let ks : List ℤ := cs.map fun c ↦ c.num * ((L / c.den : ℕ) : ℤ)
  let g : ℕ := ks.foldl (fun a k ↦ Nat.gcd a k.natAbs) 0
  if g = 0 then ks else ks.map fun k ↦ k / (g : ℤ)

open Sup.Cantor in
/-- `a′` modulo `p`. -/
def derivN (p : ℕ) (a : MP) : MP :=
  Sup.Cantor.trim ((Array.range (a.size - 1)).map fun i ↦ (i + 1) * a[i + 1]! % p)

/-- The denominators of the coefficients prime to `p`. -/
def denOK (p : ℕ) (c : CPoly ℚ) : Bool := c.all fun a ↦ a.den % p != 0

open Sup.Cantor in
/-- **The order of the class of the Mumford pair `(U, Y)`** on `y² = A` (odd degree) at a good
prime `p` (untrusted): `A` keeps its degree and stays squarefree, `U` keeps its degree and is
prime to `A`; a111's reduction and `orderOf`. -/
def orderAt (A U Y : CPoly ℚ) (p : ℕ) : Option ℕ := do
  if !(denOK p A && denOK p U && denOK p Y) then none
  let fm := Sup.MP.polyN p A
  let um := Sup.MP.polyN p U
  if fm.size != A.length || um.size != (CPoly.trim U).length then none
  if (xgcd p fm (derivN p fm)).1.size != 1 then none
  if (xgcd p fm um).1.size != 1 then none
  let g := (fm.size - 2) / 2
  let vm := (divMod p (Sup.MP.polyN p Y) um).2
  Sup.MCP.orderOf p g fm (Sup.MCP.reduce p g fm (monic p um, vm))

/-- The candidate primes for the orders. -/
def ordPrimes : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113]

/-- The multiples `m` to try for the vector `n` (untrusted): on a curve of odd degree, the order
of the class at the first two good primes when they agree (none when they differ: no torsion);
on a curve of even degree, `1, …, 6` (total degree at most 24). -/
def mults (Aq : CPoly ℚ) (orbs : List (CPoly ℚ × CPoly ℚ)) (n : List ℤ) : List ℕ :=
  if Aq.length % 2 = 1 then (List.range 6).map (· + 1) else
  match pairOf Aq orbs n with
  | none => []
  | some (U, Y) =>
    match (ordPrimes.filterMap (orderAt Aq U Y)).take 2 with
    | [o1, o2] => if o1 = o2 then [o1] else []
    | _ => []

/-- **The proposals** (untrusted): the orbits of the denominator of `e₁ A` (rational poles
included, `t` left out) with a square root `Yₖ` of `A` modulo them and a constant residue `cₖ` on
the sheet `Yₖ` (every orbit, else nothing), the primitive vector `n` of the `cₖ`, the multiples
`m` of `mults`, the pair of `m n` (`pairOf`) and `searchMC 48 52` on it; the first `U` found. -/
def relPropT (e : UE) : List PT :=
  let nd := e.nodes.eraseDups
  if nd.length ≠ 2 then [] else
  match nd.find? (fun n ↦ match n with
    | .root 2 _ => true
    | _ => false), nd.find? (fun n ↦ match n with
    | .exp _ => true
    | _ => false) with
  | some (.root k aU), some (.exp b) =>
    let R := UE.root k aU
    let T := UE.exp b
    let r : Option (List PT) := do
      let bp ← polyOf b
      let b' ← ofQ ((bp.drop 1).zip (List.range bp.length) |>.map fun a ↦ a.1 * (a.2 + 1)) [1]
      if fz b' then none
      if !isCst b' then none
      let bq := cstOf b'
      let Ae ← ev2 T .x [] aU
      if !(Ae.1.2 == [fone]) then none
      let A := Ae.1.1
      if A.length < 4 then none
      let Aq ← qOfK A
      let ev ← ev2 T R A e
      if !ev.1.1.isEmpty || ev.2.1.isEmpty then none
      let e1 := ev.2
      let num ← qOfK e1.1
      let den ← qOfK e1.2
      let eA := tmul e1 (tOfK A)
      let denA ← qOfK eA.2
      let facs ← ZFB.factorZB (NFC.toZP (CPoly.trim denA))
      let facsQ : List (CPoly ℚ) := facs.map fun Fz ↦ CPoly.trim (Fz.map fun a : ℤ ↦ (a : ℚ))
      let facsQ := facsQ.filter fun S ↦ 2 ≤ S.length && decide (S ≠ [0, 1])
      if facsQ.isEmpty || 6 < facsQ.length then none
      let orbs ← facsQ.mapM fun S ↦ (sqrtMod S Aq).map fun Y0 ↦ (S, Y0)
      let cs ← orbs.mapM fun o ↦ resConst (CPoly.trim num) (CPoly.trim den) o.1 o.2 bq
      -- the points above `t = 0` (`dx = dt/(b′ t)`): the residue `e₁(0) θ(0)/b′`, when `e₁` is
      -- regular there and `A(0)` a nonzero rational square
      let n0 := (CPoly.trim num).headD 0
      let d0 := (CPoly.trim den).headD 0
      let a0 := Aq.headD 0
      let (orbs, cs) ← if n0 = 0 || d0 = 0 || a0 = 0 then pure (orbs, cs) else do
        let y0 ← sqrtMod [0, 1] Aq
        pure (orbs ++ [([0, 1], y0)], cs ++ [n0 * y0.headD 0 / (bq * d0)])
      if cs.all (· = 0) then none
      let n := primVec cs
      let tot : ℕ := ((n.zip orbs).map fun x ↦ x.1.natAbs * (x.2.1.length - 1)).sum
      if 48 < tot then none
      let found := (mults Aq orbs n).foldl (fun (st : Option PT) (m : ℕ) ↦
        if st.isSome || 48 < m * tot || (Aq.length % 2 = 1 && 24 < m * tot) then st else
          match pairOf Aq orbs (n.map ((m : ℤ) * ·)) with
          | some (S, Y) => (searchMC 48 52 facsQ T R b' A e1 S Y).head?
          | none => none) none
      pure found.toList
    r.getD []
  | _, _ => []

/-- **The proposals of `κ` for the twist** (untrusted): at each pole orbit `S` where `A` is a
constant `r` modulo `S` and `r` is not a rational square, the squarefree part of `r`. -/
def kapCandsT (e : UE) : List ℚ :=
  let nd := e.nodes.eraseDups
  if nd.length ≠ 2 then [] else
  match nd.find? (fun n ↦ match n with
    | .root 2 _ => true
    | _ => false), nd.find? (fun n ↦ match n with
    | .exp _ => true
    | _ => false) with
  | some (.root k aU), some (.exp _) =>
    let R := UE.root k aU
    let T := UE.exp (match nd.find? (fun n ↦ match n with
      | .exp _ => true
      | _ => false) with
      | some (.exp b) => b
      | _ => .x)
    let r : Option (List ℚ) := do
      let Ae ← ev2 T .x [] aU
      if !(Ae.1.2 == [fone]) then none
      let A := Ae.1.1
      let Aq ← qOfK A
      let ev ← ev2 T R A e
      let eA := tmul ev.2 (tOfK A)
      let denA ← qOfK eA.2
      let facs ← ZFB.factorZB (NFC.toZP (CPoly.trim denA))
      let facsQ : List (CPoly ℚ) := facs.map fun Fz ↦ CPoly.trim (Fz.map fun a : ℤ ↦ (a : ℚ))
      pure ((facsQ.filter fun S ↦ 2 ≤ S.length && decide (S ≠ [0, 1])).filterMap fun S ↦
        match CPoly.trim (CPoly.divMod Aq S).2 with
        | [c] => let κ := sqfreeQ c; if κ = 1 then none else some κ
        | _ => none).eraseDups
    r.getD []
  | _, _ => []

end RelPT

/-! ### The check -/

namespace RLT

open UE LD AX RTX REL

/-- `d ≠ 0`: the numerator of its normal form is known nonzero (`nzT`, 8 levels). -/
def nzNF (e d : UE) : Bool :=
  match nf4 (UE.x :: e.nodes) (fun j ↦ (flK e 8).getD j false) (clE e)
      (fun P ↦ nzE e (fun j ↦ (flK e 8).getD j false) P ||
        nzT e (fun j ↦ (flK e 8).getD j false) 8 P)
      (smE e (fun j ↦ (flK e 8).getD j false)) d with
  | some r => nzT e (fun j ↦ (flK e 8).getD j false) 8 r.1
  | none => false

lemma nzNF_ne {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e d : UE) (hR : Realizes x ρ e) (hx : x′ = 1) (h : nzNF e d = true) :
    UE.val x ρ d ≠ 0 := by
  unfold nzNF at h
  have hfl := flK_ok x ρ e hR hx 8
  have hcl := pev_clE x ρ e hR hx
  have hX : ∀ P, (nzE e (fun j ↦ (flK e 8).getD j false) P ||
      nzT e (fun j ↦ (flK e 8).getD j false) 8 P) = true →
      pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := fun P hP ↦ by
    rcases Bool.or_eq_true _ _ ▸ hP with hP | hP
    · exact nzE_ne x ρ e hR hx _ hfl P hP
    · exact nzT_ne x ρ e hR hx _ hfl 8 P hP
  have hsm := smE_ok x ρ e hR hx _ hfl
  split at h
  · next r hr =>
    obtain ⟨⟨hm, hq⟩, hv⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
    simp only [AX.ev] at hv
    rw [hv]
    exact mul_ne_zero (nzT_ne x ρ e hR hx _ hfl 8 _ h)
      (inv_ne_zero (mul_ne_zero (mev_ne_zero _ _ _ hfl hm) hq))
  · cases h

/-- `d = 0` in the normal forms of the nodes of `e` (a108's `zeroNF` with `K` levels of the
nonzero test of the denominators in place of `8`: a denominator of the integrand with more than
nine terms in `exp x`). -/
def zeroNFK (K : ℕ) (e d : UE) : Bool :=
  match nf4 (UE.x :: e.nodes) (fun j ↦ (flK e 8).getD j false) (clE e)
      (fun P ↦ nzE e (fun j ↦ (flK e 8).getD j false) P ||
        nzT e (fun j ↦ (flK e 8).getD j false) K P)
      (smE e (fun j ↦ (flK e 8).getD j false)) d with
  | some r => decide (clE e r.1 = [])
  | none => false

theorem zeroNFK_val {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (K : ℕ) (e d : UE) (hR : Realizes x ρ e) (hx : x′ = 1) (h : zeroNFK K e d = true) :
    UE.val x ρ d = 0 := by
  unfold zeroNFK at h
  have hfl := flK_ok x ρ e hR hx 8
  have hcl := pev_clE x ρ e hR hx
  have hX : ∀ P, (nzE e (fun j ↦ (flK e 8).getD j false) P ||
      nzT e (fun j ↦ (flK e 8).getD j false) K P) = true →
      pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := fun P hP ↦ by
    rcases Bool.or_eq_true _ _ ▸ hP with hP | hP
    · exact nzE_ne x ρ e hR hx _ hfl P hP
    · exact nzT_ne x ρ e hR hx _ hfl K P hP
  have hsm := smE_ok x ρ e hR hx _ hfl
  split at h
  · next r hr =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨-, v₁⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
    rw [v₁, AX.ev, ← hcl r.1, h, pev_nil, zero_mul]
  · simp at h

/-- The product of a list of expressions. -/
def prodL : List UE → UE
  | [] => .cst 1
  | a :: l => .mul a (prodL l)

lemma prodL_ne {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e : UE) (hR : Realizes x ρ e) (hx : x′ = 1) :
    ∀ fs : List UE, fs.all (nzNF e) = true → UE.val x ρ (prodL fs) ≠ 0
  | [], _ => by simp [prodL, UE.val]
  | a :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [prodL, UE.val]
    exact mul_ne_zero (nzNF_ne x ρ e a hR hx h.1) (prodL_ne x ρ e hR hx l h.2)

/-- **The check of the logarithmic part `c log(U/Ū)`**, without inverting `U` in the normal
forms: `(e − e′) U Ū = c (U′ Ū − Ū′ U)` and `U Ū = c₀ ∏ fs` with `c₀ ≠ 0` and every factor
known nonzero, all in the normal forms of the nodes of `e` (`zeroNFK 16`). -/
def relCheckT (e : UE) (pr : RelPT.PT) : Bool :=
  let (c, c0, U, Ub, fs, e', _) := pr
  (U.nodes ++ Ub.nodes).all (fun n ↦ decide (n ∈ e.nodes)) && decide (c0 ≠ 0) &&
    fs.all (nzNF e) &&
    match dUE U, dUE Ub with
    | some dU, some dUb =>
      zeroNFK 16 e (.add (.mul (.add e (.neg e')) (.mul U Ub))
        (.neg (.mul (.cst c) (.add (.mul dU Ub) (.neg (.mul dUb U)))))) &&
      zeroNFK 16 e (.add (.mul U Ub) (.neg (.mul (.cst c0) (prodL fs))))
    | _, _ => false

/-- **Under the check `e = c (U′/U − Ū′/Ū) + e′`**: `e` has an elementary integral iff `e′`
has one. -/
theorem relCheckT_iff {E : Type*} [Field E] [CharZero E] [Differential E] (x : E)
    (ρ : UE → E) (e : UE) (pr : RelPT.PT) (hR : Realizes x ρ e) (hx : x′ = 1)
    (h : relCheckT e pr = true) :
    HasElementaryIntegral (UE.val x ρ e) ↔ HasElementaryIntegral (UE.val x ρ pr.2.2.2.2.2.1) := by
  obtain ⟨c, c0, U, Ub, fs, e', F⟩ := pr
  unfold relCheckT at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_append] at h
  obtain ⟨⟨⟨hn, hc0⟩, hfs⟩, hm⟩ := h
  split at hm
  · next dU dUb hdU hdUb =>
    simp only [Bool.and_eq_true] at hm
    obtain ⟨hz1, hz2⟩ := hm
    have h1 := zeroNFK_val x ρ 16 e _ hR hx hz1
    have h2 := zeroNFK_val x ρ 16 e _ hR hx hz2
    have hvU := dUE_val x ρ hR hx U dU (fun n hn' ↦ hn n (Or.inl hn')) hdU
    have hvUb := dUE_val x ρ hR hx Ub dUb (fun n hn' ↦ hn n (Or.inr hn')) hdUb
    have hP := prodL_ne x ρ e hR hx fs (List.all_eq_true.mpr hfs)
    simp only [UE.val] at h1 h2
    rw [hvU, hvUb] at h1
    have hN : UE.val x ρ U * UE.val x ρ Ub ≠ 0 := by
      have : UE.val x ρ U * UE.val x ρ Ub = (c0 : E) * UE.val x ρ (prodL fs) := by
        linear_combination h2
      rw [this]
      exact mul_ne_zero (by exact_mod_cast hc0) hP
    have hU : UE.val x ρ U ≠ 0 := left_ne_zero_of_mul hN
    have hUb : UE.val x ρ Ub ≠ 0 := right_ne_zero_of_mul hN
    have heq : UE.val x ρ e = ((c : E) * ((UE.val x ρ U)′ * (UE.val x ρ U)⁻¹) +
        ((-c : ℚ) : E) * ((UE.val x ρ Ub)′ * (UE.val x ρ Ub)⁻¹)) + UE.val x ρ e' := by
      push_cast
      field_simp
      linear_combination h1
    have hL := (hei_logDeriv c (UE.val x ρ U)).add (hei_logDeriv (-c) (UE.val x ρ Ub))
    rw [heq]
    exact ⟨fun h ↦ by simpa using h.sub hL, fun h ↦ hL.add h⟩
  · simp at hm

end RLT

/-! ### The decider -/

open REL

/-- **The relation case guided by the residues**: the proposals of `relPropT` in turn, each
checked by `relCheckT`; *elementary* when the remainder is `0`, else the decision of `dF D` on the
remainder (`F` with `F′ = e′` checked by `exactD`, else `D`). -/
def uDecideRelT (D : UE → Option Bool) (e : UE) : Option Bool :=
  (RelPT.relPropT e).findSome? fun p ↦
    if RLT.relCheckT e p && (p.2.2.2.2.2.1.nodes.all fun n ↦ decide (n ∈ e.nodes)) &&
        (e.nodes.all fun n ↦ decide (n ∈ p.2.2.2.2.2.1.nodes)) then
      dF D p.2.2.2.2.2.2 p.2.2.2.2.2.1
    else if RLT.relCheckT e p && decide (p.2.2.2.2.2.1 = .cst 0) then some true
    else none

/-- **`uDecideRelT` is correct** for every correct decider of the remainder. -/
theorem uDecideRelT_ok (D : UE → Option Bool) (hD : UOK D) : UOK (uDecideRelT D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold uDecideRelT at h
  obtain ⟨p, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with h0 h1
  · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h0
    obtain ⟨⟨hck, hn1⟩, hn2⟩ := h0
    have hR' : UE.Realizes x ρ p.2.2.2.2.2.1 := RTX.realizes_of_sub x ρ hn1 hR
    have hG' : UE.Gen K' x ρ p.2.2.2.2.2.1 := fun z ↦
      IntermediateField.adjoin.mono K' _ _
        (Set.insert_subset_insert (Set.image_mono fun t ht ↦ hn2 t ht)) (hG z)
    rw [RLT.relCheckT_iff x ρ e p hR hx hck]
    exact dF_ok D hD _ _ ans h K' F' hC hc x ρ hx hR' hG'
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨hck, h0'⟩ := h1
    obtain rfl := Option.some.inj h
    rw [RLT.relCheckT_iff x ρ e p hR hx hck, h0']
    have : UE.val x ρ (.cst 0) = (0 : F')′ := by simp [UE.val]
    rw [this]
    exact ⟨fun _ ↦ hasElementaryIntegral_of_deriv _, fun _ ↦ rfl⟩

/-- **With the tool's deciders of the remainder**. -/
def uDecideRelTX (e : UE) : Option Bool := uDecideRelT relDE e

theorem uDecideRelTX_ok : UOK uDecideRelTX := uDecideRelT_ok _ relDE_ok


/-- **The same after a twist by a constant** (a88's `kapRun`: `√q = √κ √(q/κ)`, `κ` proposed by
`kapCandsT`): residues in `√κ ℚ`. -/
def uDecideRelTK (e : UE) : Option Bool :=
  (RelPT.kapCandsT e).findSome? fun κ ↦ kapRun uDecideRelTX κ e

theorem uDecideRelTK_ok : UOK uDecideRelTK := by
  intro e ans h
  obtain ⟨κ, -, hκ⟩ := List.exists_of_findSome?_eq_some h
  exact kapRun_ok uDecideRelTX uDecideRelTX_ok κ e ans hκ

/-- **`uDecideRelTX` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideRelTX_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (e : UE)
    (ans : Bool) (h : uDecideRelTX e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideRelTX_ok e ans h Kc E hC hconst x ρ hx hR hG

/-- **`uDecideRelTK` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideRelTK_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (e : UE)
    (ans : Bool) (h : uDecideRelTK e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideRelTK_ok e ans h Kc E hC hconst x ρ hx hR hG

end Uni
