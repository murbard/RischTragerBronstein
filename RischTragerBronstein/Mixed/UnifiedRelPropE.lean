import RischTragerBronstein.Mixed.UnifiedRelProp
import RischTragerBronstein.Mixed.UnifiedRelExact

/-!
# Relation cases on `θ² = A(x, t)`, `t = exp(b)`, any degree: `U = p + q θ`

The proposal of `UnifiedRelProp` (`U = (θ − h)/(θ + h)`, the class of the poles itself
principal, nothing at infinity) extended to

* a multiple `N` of the class of the poles, and the orders at the two points above `t = 0`
  and at the two places at infinity free (even degree: the condition for an elementary
  integral is `N Δ + μ (P₊ − P₋) + λ (∞₊ − ∞₋) ~ 0`);
* no pole at all (a Pell unit: `p² − A q² = κ tᵐ`);
* genus `0` (`deg A = 2`), where the function always exists.

The poles `cⱼ` are rational constants, and at most one point `c(x)` of `ℚ(x)` (a factor of
degree `1` of the denominator; there `(t − c)′ = b′ t − c′`).
`U = p + q θ` with `p² − A q² = κ tᵐ ∏ (t − cⱼ)^{nⱼ}` is found by linear algebra over `ℚ(x)`:
the unknowns are the coefficients of `p` (`deg p ≤ d`) and `q` (`deg q ≤ d − g`), the equations
say that `p + q Θ` vanishes to the order `nⱼ` along the branch `Θ = βⱼ + …` of `√A` at `cⱼ`
(to the order `|μ|` at `t = 0`), and that `p + q Θ∞` has degree at most `M − d` for the branch
`Θ∞ = s₀ t^g + …` at infinity (`M = ∑ nⱼ + |μ|`; no such equation when `2 d = M`). A system is
first specialised at a rational `x₀`: full rank there is full rank over `ℚ(x)`.

Then `½ (U′/U − Ū′/Ū) = W θ`, `W = (2A(p q′ − p′ q) + p q A′)/(2 A (p² − A q²))`, the constant
`c` with `e₁ − 2 c W` regular at the poles (without poles: the ratio of the leading or of the
trailing coefficients, after an attempt to solve for `c` and `B` together, see below), and the
remainder `(e₁ − 2 c W) A / θ`.

Everything up to `relPropE` is **untrusted**: each proposal is checked by `REL.relCheck`.

When the remainder is not `0`, `solveB` looks for `B ∈ ℚ(x)[t, 1/t]` with `(B θ)′` the remainder
(undetermined rational coefficients); `F = B θ` is then checked by `REL.exactD`
(`UnifiedRelExact.lean`).

`uDecideRelE D`: the proposals in turn, `relE` or `relRun` with `exactD F` then `D`;
**`uDecideRelE_ok`**: correct for every decider `D` of the remainder correct in the shape of
`uDecideS_spec`. `relDE`: the deciders used by the tool (`rtDecideE`, `uDecideS` without search,
`uDecideTw`), `relDE_ok`; `uDecideRelX`: `relDE`, then a second relation on the remainder;
**`uDecideRelX_spec`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace RelPE

open PellManin.Fast UE RelP

/-! ### Linear algebra (untrusted) -/

/-- Reduced row echelon form: the pivot columns with their rows. -/
def elim {α : Type} (z : α) (isZ : α → Bool) (sub mul : α → α → α) (inv : α → α) (ncols : ℕ)
    (rows : List (List α)) : List (ℕ × List α) :=
  ((List.range ncols).foldl (fun (st : List (ℕ × List α) × List (List α)) j ↦
    match st.2.findIdx? fun r ↦ !isZ (r.getD j z) with
    | none => st
    | some i =>
      let r0 := st.2.getD i []
      let iv := inv (r0.getD j z)
      let r := r0.map (mul iv)
      let red := fun (s : List α) ↦
        let f := s.getD j z
        if isZ f then s else List.zipWith (fun a b ↦ sub a (mul f b)) s r
      (st.1.map (fun pr ↦ (pr.1, red pr.2)) ++ [(j, r)], (st.2.eraseIdx i).map red))
    ([], rows)).1

/-- A basis of the null space from the reduced form. -/
def nullB {α : Type} (z one : α) (neg : α → α) (ncols : ℕ) (pv : List (ℕ × List α)) :
    List (List α) :=
  ((List.range ncols).filter fun f ↦ !pv.any fun pr ↦ pr.1 == f).map fun f ↦
    (List.range ncols).map fun j ↦
      if j = f then one else
        match pv.find? fun pr ↦ pr.1 == j with
        | some pr => neg (pr.2.getD f z)
        | none => z

/-- The value of an integer polynomial at a rational. -/
def evIP (p : IP) (x0 : ℚ) : ℚ := p.foldr (fun (a : Int) (acc : ℚ) ↦ (a : ℚ) + x0 * acc) 0

/-- The matrix at `x = x0`, when no denominator vanishes. -/
def specM (x0 : ℚ) (rows : List (List FR)) : Option (List (List ℚ)) :=
  rows.mapM fun (r : List FR) ↦ r.mapM fun (a : FR) ↦
    if evIP a.2 x0 = 0 then none else some (evIP a.1 x0 / evIP a.2 x0)

/-- The rank at a specialisation is the number of unknowns: no solution over `ℚ(x)`. -/
def fullRank (ncols : ℕ) (rows : List (List FR)) : Bool :=
  ([(3 : ℚ), 5 / 2, -7 / 3, 11].findSome? fun x0 ↦ specM x0 rows).any fun m ↦
    (elim (0 : ℚ) (· == 0) (· - ·) (· * ·) (·⁻¹) ncols m).length == ncols

/-- The null space over `ℚ(x)`. -/
def nullFR (ncols : ℕ) (rows : List (List FR)) : List (List FR) :=
  if fullRank ncols rows then [] else
    nullB zero fone fneg ncols (elim zero fz (fun a b ↦ fadd a (fneg b)) fmul finv ncols rows)

/-! ### The equations -/

/-- The coefficient of `sᵏ` in `(c + s)ⁱ`. -/
def shc (c : FR) (i k : ℕ) : FR :=
  if i < k then zero else
    (List.range (i - k)).foldl (fun a _ ↦ fmul a c) (fQ (Nat.choose i k : ℚ))

/-- The coefficients of `A(c + s)`. -/
def shiftK (A : KP) (c : FR) : KP :=
  (List.range A.length).map fun k ↦
    ((A.zip (List.range A.length)).foldl (fun acc a ↦ fadd acc (fmul a.1 (shc c a.2 k))) zero)

/-- `n` coefficients of the square root of the series `a` with constant term `β`. -/
def serSqrt (a : List FR) (β : FR) (n : ℕ) : List FR :=
  (List.range (n - 1)).foldl (fun th k' ↦
    let k := k' + 1
    let conv := (List.range (k - 1)).foldl
      (fun acc i ↦ fadd acc (fmul (th.getD (i + 1) zero) (th.getD (k - 1 - i) zero))) zero
    th ++ [fdiv (fadd (a.getD k zero) (fneg conv)) (fmul (fQ 2) β)]) [β]

/-- The equations of the order `n` at `(c, β)`. -/
def rowsAt (A : KP) (dp dq : ℕ) (c : FR) (β : FR) (n : ℕ) : List (List FR) :=
  let th := serSqrt (shiftK A c) β n
  (List.range n).map fun k ↦
    ((List.range (dp + 1)).map fun i ↦ shc c i k) ++
      (List.range (dq + 1)).map fun i ↦
        (List.range (k + 1)).foldl
          (fun acc l ↦ fadd acc (fmul (th.getD (k - l) zero) (shc c i l))) zero

/-- The equations at infinity: the coefficients of `tᵏ`, `lo ≤ k ≤ hi`, of `p + q Θ∞`,
`Θ∞ = t^g (s₀ + σ₁/t + …)`. -/
def rowsInf (A : KP) (g dp dq : ℕ) (s0 : FR) (lo hi : ℤ) : List (List FR) :=
  let sg := serSqrt A.reverse s0 (g + dq + 2 + (hi - lo).toNat + lo.natAbs)
  (List.range (hi - lo + 1).toNat).map fun j ↦
    let k : ℤ := lo + j
    ((List.range (dp + 1)).map fun i ↦ if (i : ℤ) = k then fone else zero) ++
      (List.range (dq + 1)).map fun i ↦
        let m : ℤ := (g : ℤ) + i - k
        if m < 0 then zero else sg.getD m.toNat zero

/-! ### A remainder that is an exact derivative `(B θ)′` -/

def xpow (i : ℕ) : IP := (Array.replicate i (0 : Int)).push 1

def lcmIP (a b : IP) : IP :=
  let g := gcdIP a b
  if isOne g then mul a b else mul a (divExact b g)

/-- `B ∈ ℚ(x)[t, 1/t]` and rational constants `cₖ` with `B′ A + B A′/2 + ∑ cₖ Vₖ = G`
(`(B θ)′ + ∑ cₖ Vₖ/θ = G/θ`), by undetermined rational coefficients: `B = B̃/t^s`, the
coefficients of `B̃` with the denominator `gcd(d, d′)`, `d` the denominator of `G` and the `Vₖ`
in `x`, and numerators of bounded degree. `G` and the `Vₖ` have powers of `t` as denominators. -/
def solveB (b' : FR) (A : KP) (G : Kt) (Vs : List Kt) : Option (Kt × List ℚ) := do
  if (G :: Vs).any fun (v : Kt) ↦ !(v.2.dropLast.all fz) then none
  let m := (G :: Vs).foldl (fun (n : ℕ) (v : Kt) ↦ max n (v.2.length - 1)) 0
  let s := if fz (A.headD zero) then m + 1 else m
  let dA := A.length - 1
  let sh : Kt → KP := fun v ↦ List.replicate (s + 1 - v.2.length) zero ++ v.1
  let lenG := (G :: Vs).foldl (fun (n : ℕ) (v : Kt) ↦ max n (sh v).length) 0
  if lenG < dA + 1 then none
  let dB := lenG - (dA + 1)
  let dG : IP := (G :: Vs).foldl (fun (L : IP) (v : Kt) ↦
    v.1.foldl (fun (L : IP) (a : FR) ↦ lcmIP L a.2) L) #[1]
  let DB : IP := if dG.size ≤ 1 then #[1] else gcdIP dG (deriv dG)
  let nx := (G :: Vs).foldl (fun (n : ℕ) (v : Kt) ↦
    v.1.foldl (fun (n : ℕ) (a : FR) ↦ max n a.1.size) n) 0 + DB.size + 1
  if 60 < (dB + 1) * (nx + 1) then none
  let Dm : FR := (mul (mul DB DB) dG, #[1])
  let rhs : KP := (sh G).map (fmul Dm)
  let img : KP → KP := fun Bt ↦
    (kadd (kmul (ksub (kD b' Bt) (kscale (fmul (fQ s) b') Bt)) A)
      (kscale (fQ (1 / 2)) (kmul Bt (kD b' A)))).map (fmul Dm)
  let nB := (dB + 1) * (nx + 1)
  let cols : List KP := ((List.range (dB + 1)).flatMap fun j ↦
    (List.range (nx + 1)).map fun i ↦ img (List.replicate j zero ++ [mk (xpow i) DB])) ++
    Vs.map fun v ↦ (sh v).map (fmul Dm)
  if (rhs :: cols).any fun (c : KP) ↦ c.any fun (a : FR) ↦ !isOne a.2 then none
  let K := (rhs :: cols).foldl (fun (n : ℕ) (c : KP) ↦ max n c.length) 0
  let Lx := (rhs :: cols).foldl
    (fun (n : ℕ) (c : KP) ↦ c.foldl (fun (n : ℕ) (a : FR) ↦ max n a.1.size) n) 0
  let cf : KP → ℕ → ℕ → ℚ := fun c k l ↦ (((c.getD k zero).1.getD l 0 : Int) : ℚ)
  let rows : List (List ℚ) := (List.range K).flatMap fun k ↦ (List.range Lx).map fun l ↦
    (cols.map fun c ↦ cf c k l) ++ [-(cf rhs k l)]
  let nc := cols.length + 1
  let pv := elim (0 : ℚ) (· == 0) (· - ·) (· * ·) (·⁻¹) nc
    (rows.filter fun r ↦ r.any (· != 0))
  if pv.any fun pr ↦ pr.1 == nc - 1 then none
  let sol : List ℚ := (List.range (nc - 1)).map fun j ↦
    match pv.find? fun pr ↦ pr.1 == j with
    | some pr => -(pr.2.getD (nc - 1) 0)
    | none => 0
  let dq : List ℚ := DB.toList.map fun c ↦ (c : ℚ)
  let Bt : KP := ktrim ((List.range (dB + 1)).map fun j ↦
    (ofQ ((sol.drop (j * (nx + 1))).take (nx + 1)) dq).getD zero)
  pure (if Bt.isEmpty then tz else tmk Bt (List.replicate s zero ++ [fone]), sol.drop nB)

/-! ### One candidate `U = p + q θ` -/

/-- The constants `c`, the remainders `G = (e₁ − 2 c W) A` and `B` with `(B θ)′ = G/θ` when
found, for `U = p + q θ`. With poles, `c` is read at the first pole; without, `c` and `B` are
solved together, else `c` is the ratio of the leading or of the trailing coefficients. -/
def tryU (b' : FR) (A : KP) (e1 : Kt) (cs : List FR) (p q : KP) : List (ℚ × Kt × Option Kt) :=
  if q.isEmpty then [] else
  let n := ksub (kmul p p) (kmul A (kmul q q))
  if n.isEmpty then [] else
  if 1 < ((zero :: cs).foldl (fun r c ↦ stripRoot c r.length r) n).length then [] else
  let Wn := kadd (kscale (fQ 2) (kmul A (ksub (kmul p (kD b' q)) (kmul (kD b' p) q))))
    (kmul (kmul p q) (kD b' A))
  if Wn.isEmpty then [] else
  -- `2 W`
  let V := tmk Wn (kmul A n)
  let rem : ℚ → Kt := fun c ↦ tmul (tadd e1 (tneg (tmul (tOfK [fQ c]) V))) (tOfK A)
  let withB : ℚ → List (ℚ × Kt × Option Kt) := fun c ↦
    let G := rem c
    if !(G.2.dropLast.all fz) then [] else
      if G.1.isEmpty then [(c, G, none)] else
        [(c, G, ((solveB b' A G []).filter fun r ↦ !r.1.1.isEmpty).map (·.1))]
  match tinv V with
  | none => []
  | some Vi =>
    let rho := tmul e1 Vi
    match cs.head? with
    | some c1 =>
      let dv := keval rho.2 c1
      if fz dv then [] else
        let cv := fdiv (keval rho.1 c1) dv
        if isCst cv && !fz cv then withB (cstOf cv) else []
    | none =>
      match (solveB b' A (tmul e1 (tOfK A)) [tmul V (tOfK A)]).filter
          fun r ↦ r.2.headD 0 != 0 with
      | some r =>
        let c := r.2.headD 0
        let G := rem c
        [(c, G, if G.1.isEmpty || r.1.1.isEmpty then none else some r.1)]
      | none =>
        let cands : List FR :=
          (if rho.1.length = rho.2.length then
            [fdiv (rho.1.getLastD zero) (rho.2.getLastD fone)] else []) ++
          (if fz (rho.2.headD zero) then [] else [fdiv (rho.1.headD zero) (rho.2.headD fone)])
        ((cands.filter fun cv ↦ isCst cv && !fz cv).map cstOf).eraseDups.flatMap fun c ↦
          let G := rem c
          if G.2.dropLast.all fz then [(c, G, none)] else []

/-- The proposals from `U = p + q θ`: the logarithmic terms, the remainder, and `F = B θ` when
the remainder is `F′`. -/
def propU (T R : UE) (b' : FR) (A : KP) (e1 : Kt) (cs : List FR) (v : List FR) (dp : ℕ) :
    List (List (ℚ × UE) × UE × Option UE) :=
  let s := sclFR v
  let p := ktrim ((v.take (dp + 1)).map (fmul s))
  let q := ktrim ((v.drop (dp + 1)).map (fmul s))
  -- the sign: the leading coefficient of `q` positive
  let sg := if lead (q.getLastD fone).1 < 0 then fQ (-1) else fone
  let p := kscale sg p
  let q := kscale sg q
  (tryU b' A e1 cs p q).map fun r ↦
    let pU := kpU T p
    let qR := if q == [fone] then R else UE.mul (kpU T q) R
    let Ls : List (ℚ × UE) := [(r.1, .add pU qR), (-r.1, .add pU (.neg qR))]
    if r.2.1.1.isEmpty then (Ls, UE.cst 0, none)
    else (Ls, UE.mul (ktU T r.2.1) (.inv R), r.2.2.map fun B ↦ UE.mul (ktU T B) R)

/-- The multiplicities proportional to the residues: the smallest integer vector. -/
def mults (rs : List ℚ) : List ℤ :=
  let L := rs.foldl (fun a r ↦ Nat.lcm a r.den) 1
  let is := rs.map fun r ↦ r.num * ((L / r.den : ℕ) : ℤ)
  let g := is.foldl (fun a i ↦ Nat.gcd a i.natAbs) 0
  is.map fun i ↦ i / (g : ℤ)

/-- A proposal: the logarithmic terms, the remainder, and `F` when the remainder is `F′`. -/
abbrev Prop3 := List (ℚ × UE) × UE × Option UE

/-- The remainder is `0` or an exact derivative found. -/
def good (p : Prop3) : Bool := p.2.1 == UE.cst 0 || p.2.2.isSome

/-- The search for `U`: the multiple `N` of the class, the order `μ` above `t = 0`, the degree
`d` of `p`, the branch at infinity. It stops at the first proposal with a remainder `0` or an
exact derivative; else it returns the first two proposals. -/
def searchU (T R : UE) (b' : FR) (A : KP) (e1 : Kt) (pts : List (FR × FR)) (ms : List ℤ) :
    List Prop3 :=
  let cs : List FR := pts.map (·.1)
  let dA : ℕ := A.length - 1
  let g : ℕ := dA / 2
  let s0 : Option FR := if dA % 2 = 0 then fsqrt (A.getLastD zero) else none
  let a0 : FR := keval A zero
  let β0 : Option FR := if fz a0 then none else fsqrt a0
  let Ns : List ℕ := if cs.isEmpty then [1] else [1, 2, 3]
  let mus : List ℤ := if β0.isSome then [0, 1, -1, 2, -2] else [0]
  let trySys : ℕ → ℕ → List (List FR) → List Prop3 :=
    fun dp dq rows ↦
      if 16 < dp + dq + 2 then [] else
        (nullFR (dp + dq + 2) rows).flatMap fun v ↦ propU T R b' A e1 cs v dp
  let sys : ℕ → ℤ → List (Unit → List Prop3) := fun N mu ↦
    let M : ℕ := N * (ms.foldl (fun (a : ℕ) (m : ℤ) ↦ a + m.natAbs) 0) + mu.natAbs
    let fin : ℕ → ℕ → List (List FR) := fun dp dq ↦
      ((pts.zip ms).flatMap fun (pm : (FR × FR) × ℤ) ↦
        rowsAt A dp dq pm.1.1 (if pm.2 < 0 then fneg pm.1.2 else pm.1.2)
          (N * pm.2.natAbs)) ++
      match β0 with
      | some β => rowsAt A dp dq zero (if mu < 0 then fneg β else β) mu.natAbs
      | none => []
    if 12 < M then []
    else if dA % 2 = 1 then
      if M < dA then [] else
        [fun _ ↦ trySys (M / 2) ((M - dA) / 2) (fin (M / 2) ((M - dA) / 2))]
    else
      let d0 := max g ((M + 1) / 2)
      [d0, d0 + 1, d0 + 2].flatMap fun (d : ℕ) ↦
        let dq := d - g
        if 2 * d = M then [fun _ ↦ trySys d dq (fin d dq)]
        else match s0 with
          | none => []
          | some s => [s, fneg s].map fun (sg : FR) ↦ fun _ ↦
            trySys d dq (fin d dq ++ rowsInf A g d dq sg ((M : ℤ) - d + 1) d)
  let st := (Ns.flatMap fun N ↦ mus.flatMap fun mu ↦ sys N mu).foldl
    (fun (st : Option Prop3 × List Prop3) (th : Unit → List Prop3) ↦
      if st.1.isSome then st else
        let ps := th ()
        match ps.find? good with
        | some p => (some p, st.2)
        | none => (none, st.2 ++ ps)) (none, [])
  match st.1 with
  | some p => [p]
  | none => st.2.take 2

/-- **The proposals** (untrusted): the logarithmic terms and the remainder, for the first
function `U` found. -/
def relPropE (e : UE) : List RelPE.Prop3 :=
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
    let r : Option (List Prop3) := do
      let bp ← polyOf b
      let b' ← ofQ ((bp.drop 1).zip (List.range bp.length) |>.map fun a ↦ a.1 * (a.2 + 1)) [1]
      if fz b' then none
      let Ae ← ev2 T .x [] aU
      if !(Ae.1.2 == [fone]) then none
      let A := Ae.1.1
      if A.length < 3 then none
      let ev ← ev2 T R A e
      if !ev.1.1.isEmpty || ev.2.1.isEmpty then none
      let e1 := ev.2
      -- the poles of `e₁ θ = (e₁ A)/θ`: simple, at the `cⱼ` only (and `t = 0`)
      let eA := tmul e1 (tOfK A)
      let cq := ratRoots eA.2
      if 3 < cq.length then none
      let dn := ktrim ((cq.foldl (fun (r : KP) (c : ℚ) ↦ (kdivmod r [fQ (-c), fone]).1)
        eA.2).dropWhile fz)
      -- one more pole at a point `c(x)` of `ℚ(x)`: a factor of degree `1`
      let cs : List FR := cq.map fQ ++
        (match dn with
          | [a0, a1] => [fneg (fdiv a0 a1)]
          | _ => [])
      if 2 < dn.length then none
      let pts ← cs.mapM fun (c : FR) ↦ (fsqrt (keval A c)).bind fun β ↦
        if fz β then none else some (c, β)
      -- the residues `ρⱼ βⱼ/(b′ cⱼ − cⱼ′)`: constants
      let rs ← pts.mapM fun (pt : FR × FR) ↦
        let d1 := keval (kdivmod e1.2 [fneg pt.1, fone]).1 pt.1
        let dc := fadd (fmul b' pt.1) (fneg (fderiv pt.1))
        if fz d1 || fz dc then none else
          let r := fdiv (fmul (fdiv (keval e1.1 pt.1) d1) pt.2) dc
          if isCst r && !fz r then some (cstOf r) else none
      pure (searchU T R b' A e1 pts (mults rs))
    r.getD []
  | _, _ => []

end RelPE

/-! ### The decider -/

open REL

/-- The decider of the remainder: the proposal `F` checked by `exactD` (the remainder is
`q F′`), else `D`. -/
def dF (D : UE → Option Bool) (F : Option UE) (e' : UE) : Option Bool :=
  (match F with
    | some F => exactD F e'
    | none => none).orElse fun _ ↦ D e'

lemma dF_ok (D : UE → Option Bool) (hD : UOK D) (F : Option UE) : UOK (dF D F) := by
  intro e ans h
  unfold dF at h
  cases F with
  | none => exact hD e ans (by simpa using h)
  | some F =>
    rcases orElse_some_T h with h | h
    · exact exactD_ok F e ans h
    · exact hD e ans h

/-- **The relation case, `U = p + q θ`**: the proposals of `relPropE` in turn, each checked;
*elementary* when the remainder is `0` (`relE`), else the decision of `dF D` on the remainder. -/
def uDecideRelE (D : UE → Option Bool) (e : UE) : Option Bool :=
  (RelPE.relPropE e).findSome? fun p ↦
    if p.2.1 = UE.cst 0 then relE p.1 e else relRun (dF D p.2.2) p.1 p.2.1 e

/-- **`uDecideRelE` is correct** for every correct decider of the remainder. -/
theorem uDecideRelE_ok (D : UE → Option Bool) (hD : UOK D) : UOK (uDecideRelE D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold uDecideRelE at h
  obtain ⟨p, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with h0
  · exact relE_spec p.1 e ans h x ρ hx hR
  · exact relRun_ok _ (dF_ok D hD p.2.2) p.1 p.2.1 e ans h K' F' hC hc x ρ hx hR hG

/-- **The deciders of the remainder used by the tool**: `rtDecideE` (an exact derivative
proposed by the library), `uDecideS` without search, `uDecideTw`. -/
def relDE (e : UE) : Option Bool :=
  ((RTX.rtDecideE e).orElse fun _ ↦ uDecideS (fun _ _ ↦ none) e).orElse fun _ ↦ uDecideTw e

theorem relDE_ok : UOK relDE := by
  have h1 : UOK (fun e ↦ uDecideS (fun _ _ ↦ none) e) :=
    fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideS_spec _ e ans h hC hc x ρ hx hR hG
  have h2 : UOK uDecideTw := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideTw_spec e ans h hC hc x ρ hx hR hG
  exact (RTX.rtDecideE_ok.orElse h1).orElse h2

/-- **The relation case with the tool's deciders of the remainder**: `relDE`, then a second
relation on the remainder (after the poles, the places above `t = 0` and at infinity). -/
def uDecideRelX (e : UE) : Option Bool :=
  uDecideRelE (fun e' ↦ (relDE e').orElse fun _ ↦ uDecideRelE relDE e') e

theorem uDecideRelX_ok : UOK uDecideRelX :=
  uDecideRelE_ok _ (relDE_ok.orElse (uDecideRelE_ok relDE relDE_ok))

/-- **`uDecideRelX` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideRelX_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (e : UE)
    (ans : Bool) (h : uDecideRelX e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideRelX_ok e ans h Kc E hC hconst x ρ hx hR hG

end Uni
