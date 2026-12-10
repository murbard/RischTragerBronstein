import RischTragerBronstein.Mixed.MumChainSound
import RischTragerBronstein.Mixed.MumProp

/-!
# The proposals for the chain certificates (a111, untrusted)

At each candidate prime `p` (`candAt`): a109's roots and base data (`MP.ptsAt`, `MP.baseAt`), the
base pair `(U₀, V₀)` (Newton's branch), the reduced class `D` of `Γ̄` and its **exact order** in
`Jac(𝔽_p)` (`orderOf`: baby-step giant-step in the Hasse–Weil interval
`[(√p − 1)^{2g}, (√p + 1)^{2g}]`, then the prime factors stripped). A chain for `m`
(`chainFor`): the reduction of `Γ`, then double-and-add; each step (`mkStep`) is Cantor's
composition (without cancellation), the reduction, `V` by the Chinese remainder theorem and
`(A, B)` by a109's `euclidAB`. `propose`: the first candidates, the first pair `(p, q)` with
`m_p ∤ tC`, the chains, and `mumCheckC` run on them. Nothing here is trusted.
-/

namespace Sup.MCP

open Sup.Cantor

abbrev Div := MP × MP

/-- Cantor's composition without reduction (`none` when points cancel). -/
def composeRaw (p : ℕ) (f : MP) (D1 D2 : Div) : Option Div :=
  let x1 := xgcd p D1.1 D2.1
  let x2 := xgcd p x1.1 (add p D1.2 D2.2)
  if x2.1.size != 1 then none else
  let s1 := mul p x2.2.1 x1.2.1
  let s2 := mul p x2.2.1 x1.2.2
  let u := mul p D1.1 D2.1
  let num := add p (add p (mul p (mul p s1 D1.1) D2.2) (mul p (mul p s2 D2.1) D1.2))
    (mul p x2.2.2 (add p (mul p D1.2 D2.2) f))
  some (u, (divMod p num u).2)

/-- The reduced pair, `u` monic. -/
def reduce (p g : ℕ) (f : MP) (D : Div) : Div :=
  let R := reduceLoop p g f (D.1.size + 2) D
  let u := monic p R.1
  (u, (divMod p R.2 u).2)

/-- **One step**: entries `i`, `j` holding `D₁`, `D₂`; `d = gcd(u₁, u₂, v₁ + v₂)` the cancelling
part, `D₁₂ = (q₁ q₂, W)` the composition of the rest, `D₃` its reduction, `c` the common part
(`gcd(q₁ q₂, u₃, W − v₃)`), `V` the composition of `D₁₂ − c` and `ι (D₃ − c)`, `(A, B)` by the
extended Euclidean algorithm (`(1, 0)` when `U = 1`). -/
def mkStep (p g : ℕ) (f : MP) (i j : ℕ) (D1 D2 : Div) : Option (Div × MO.CStepN) := do
  let d := (xgcd p (xgcd p D1.1 D2.1).1 (add p D1.2 D2.2)).1
  let q1 := (divMod p D1.1 d).1
  let q2 := (divMod p D2.1 d).1
  let (u12, W) ← composeRaw p f (q1, (divMod p D1.2 q1).2) (q2, (divMod p D2.2 q2).2)
  let (u3, v3) := reduce p g f (u12, W)
  let c := (xgcd p (xgcd p u12 u3).1 (sub p W v3)).1
  let q12 := (divMod p u12 c).1
  let q3 := (divMod p u3 c).1
  let (U, V) ← composeRaw p f (q12, (divMod p W q12).2) (q3, (divMod p (sub p #[] v3) q3).2)
  let AB := if U.size ≤ 1 then (#[1], #[]) else MP.euclidAB p U V (U.size - 1)
  some ((u3, v3), ⟨i, j, u3.toList, v3.toList, d.toList, c.toList, W.toList, V.toList,
    AB.1.toList, AB.2.toList⟩)

/-- The binary digits, most significant first. -/
def bitsMSB (n : ℕ) : List Bool :=
  ((List.range 64).filter fun k ↦ n ≥ 2 ^ k).reverse.map fun k ↦ (n / 2 ^ k) % 2 == 1

/-- Double-and-add for `n ≥ 1` from the entry `idx` holding `n₀ D` (`D` the reduced class at
entry `2`), next free entry `nxt`: the steps (reversed, prepended to `acc`), the final entry and
divisor. -/
def dblAdd (p g : ℕ) (f : MP) (R : Div) :
    List Bool → Div → ℕ → ℕ → List MO.CStepN → Option (List MO.CStepN × ℕ × Div)
  | [], D, idx, _, acc => some (acc, idx, D)
  | b :: bs, D, idx, nxt, acc => do
    let (D2, s2) ← mkStep p g f idx idx D D
    if b then
      let (D3, s3) ← mkStep p g f nxt 2 D2 R
      dblAdd p g f R bs D3 (nxt + 1) (nxt + 2) (s3 :: s2 :: acc)
    else dblAdd p g f R bs D2 nxt (nxt + 1) (s2 :: acc)

/-- **A chain for `m`** from the base entries `0` (zero) and `1` (`Γ`, unreduced): `R₂`, the
reduction of `2Γ` (entry `2`; `Γ` itself may reduce to a pair through a rational Weierstrass
point, which no step doubles), then, for `m = 2k`, double-and-add on `R₂` for `k` (`k` odd) or for
`k − 1` and a last `+ R₂` (`k` even: `(k/2) R₂` would have order 2); for `m = 2k + 1`,
double-and-add for `k` and a last `+ Γ`. The steps cancel what they must (`d`). -/
def chainFor (p g : ℕ) (f : MP) (G0 : Div) (m : ℕ) : Option (List MO.CStepN) := do
  if m == 1 then
    let (_, s) ← mkStep p g f 1 0 G0 (#[1], #[])
    return [s]
  let (R2, s0) ← mkStep p g f 1 1 G0 G0
  if m == 2 then return [s0]
  let k := m / 2
  if m % 2 == 0 then
    if k % 2 == 1 then
      let (acc, _, _) ← dblAdd p g f R2 (bitsMSB k).tail R2 2 3 [s0]
      return acc.reverse
    else
      let (acc, idx, D) ← dblAdd p g f R2 (bitsMSB (k - 1)).tail R2 2 3 [s0]
      let (_, s) ← mkStep p g f idx 2 D R2
      return (s :: acc).reverse
  else
    let (acc, idx, D) ← dblAdd p g f R2 (bitsMSB k).tail R2 2 3 [s0]
    let (_, s) ← mkStep p g f idx 1 D G0
    return (s :: acc).reverse

/-- `n D` (Cantor's algorithm). -/
def smulD (p g : ℕ) (f : MP) (D : Div) (n : ℕ) : Div := Id.run do
  let mut R : Div := (#[1], #[])
  let mut B := D
  let mut k := n
  for _ in [0:64] do
    if k % 2 == 1 then R := compose p g f R B
    B := compose p g f B B
    k := k / 2
  return R

def isZeroD (D : Div) : Bool := D.1.size == 1

/-- The prime factors of `n` by trial division. -/
def primeFactors (n : ℕ) : List ℕ := Id.run do
  let mut n := n
  let mut fs : List ℕ := []
  let mut d := 2
  for _ in [0:100000] do
    if d * d > n then break
    if n % d == 0 then
      fs := d :: fs
      while n % d == 0 && n > 1 do n := n / d
    d := d + 1
  if n > 1 then fs := n :: fs
  return fs

/-- From a multiple `n` of the order, the exact order. -/
def exactOrder (p g : ℕ) (f : MP) (D : Div) (n : ℕ) : ℕ := Id.run do
  let mut n := n
  for l in primeFactors n do
    for _ in [0:64] do
      if n % l == 0 && isZeroD (smulD p g f D (n / l)) then n := n / l else break
  return n

/-- **The order of `D`** in `Jac(𝔽_p)` (baby-step giant-step in the Hasse–Weil interval). -/
def orderOf (p g : ℕ) (f : MP) (D : Div) : Option ℕ := Id.run do
  let sq := Nat.sqrt p
  let lo := (sq - 1) ^ (2 * g)
  let hi := (sq + 2) ^ (2 * g)
  let s := Nat.sqrt (hi - lo) + 1
  let mut tab : Std.HashMap (Array ℕ × Array ℕ) ℕ := {}
  let mut E : Div := (#[1], #[])
  for j in [0:s] do
    if j > 0 && isZeroD E then return some j
    if !tab.contains E then tab := tab.insert E j
    E := compose p g f E D
  let S := E
  let mut G := smulD p g f D lo
  for i in [0:(hi - lo) / s + 3] do
    match tab.get? G with
    | some j =>
      if lo + i * s > j then return some (exactOrder p g f D (lo + i * s - j))
    | none => pure ()
    G := compose p g f G S
  return none

/-- A candidate prime: a109's data, the base pair, the class and its order. -/
structure CandC where
  p : ℕ
  rts : List (List ℕ)
  xs : List ℕ
  ys : List ℕ
  lam : List (List ℕ)
  f : MP
  g : ℕ
  G0 : Div
  V0 : MP
  ord : ℕ

def candAt (f : CPoly ℚ) (cs : List MO.MComp) (p : ℕ) : Option CandC := do
  let (rts, pts) ← MP.ptsAt f cs p
  let (xs, ys, lam) ← MP.baseAt f p (pts.map (·.1))
  let fm := MP.polyN p f
  let g := (fm.size - 2) / 2
  let U0 := MP.prodPowsN p (pts.map fun x ↦ (x.1, x.2.2))
  let Ub := MP.prodPowsN p (pts.map fun x ↦ (x.1, max x.2.2 1))
  let maxe := pts.foldl (fun a x ↦ max a x.2.2) 1
  let V0 := MP.newton p fm Ub (MP.interp p (pts.map fun x ↦ (x.1, x.2.1))) (MP.log2up maxe + 1)
  let G0 : Div := (U0, (divMod p V0 U0).2)
  let ord ← orderOf p g fm (reduce p g fm G0)
  some ⟨p, rts, xs, ys, lam, fm, g, G0, V0, ord⟩

def basePrime (c : CandC) : MO.MPrime :=
  ⟨c.p, c.rts, c.xs, c.ys, c.p - 1, c.lam, 0, [], [], [], [], []⟩

def cprimeOf (c : CandC) : Option MO.CPrime := do
  let steps ← chainFor c.p c.g c.f c.G0 c.ord
  some ⟨basePrime c, c.V0.toList, steps⟩

/-- The certificate for the ordered pair `(P, Q)` (the negative test at `P`), if the orders are
incompatible and the chains pass `mumCheckC`. -/
def tryPair (f : CPoly ℚ) (cs : List MO.MComp) (P Q : CandC) : Option MO.MCert := do
  let t := MO.tC P.ord P.p Q.ord Q.p
  if t % P.ord == 0 then none else
  let Pp ← cprimeOf P
  let Pq ← cprimeOf Q
  let ns ← chainFor P.p P.g P.f P.G0 t
  if MO.mumCheckC f cs Pp Pq ns then some (.chain Pp Pq ns) else none

/-- **The proposal**: the candidates in the order of `ps` (at most `np`), each new one paired with
the earlier ones (both orders), the first pair that passes `mumCheckC`. -/
def propose (f : CPoly ℚ) (cs : List MO.MComp) (ps : List ℕ) (np : ℕ) : Option MO.MCert :=
  let rec go : List ℕ → ℕ → List CandC → Option MO.MCert
    | [], _, _ => none
    | _, 0, _ => none
    | p :: ps, n + 1, seen =>
      match candAt f cs p with
      | none => go ps (n + 1) seen
      | some Q =>
        match seen.findSome? (fun P ↦ (tryPair f cs P Q).orElse fun _ ↦ tryPair f cs Q P) with
        | some c => some c
        | none => go ps n (seen ++ [Q])
  go ps np []

end Sup.MCP
