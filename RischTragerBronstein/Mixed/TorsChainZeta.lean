import RischTragerBronstein.Mixed.TorsChainProp
import RischTragerBronstein.Mixed.TorsChainFast

/-!
# Chain certificates from the order of the Jacobian: a directed chain (a191, untrusted)

Everything here is unverified search; its output is a `ChainCert`, checked by `chainTestR`
(`Mixed/TorsChain.lean`).

The walk of `Mixed/TorsChainProp.lean` finds a multiple of the order of a class of `Jac(𝔽_p)` by
a collision, after about `√(p^g)` smooth residual divisors: out of reach for `g = 4` as soon as
`p > 40`, and the primes that split in the field of the points are larger (`139`, `163` for
`ℚ(∛36, ζ₃)`). Here the order `N = #Jac(𝔽_p)` is computed first, and the chain is *directed*:
`O(log N)` steps.

* `jacCands`: on `yⁿ = f`, `n ∈ {2, 3, 4}`, `gcd(n, deg f) = 1`, `deg f ≤ 6`, `p ≡ 1 (mod n)`:
  the `L`-polynomial of a character `χ` of order `m ∣ n` has degree `D = deg f − 1`, its first two
  coefficients come from the character sums `S₁ = ∑_{x ∈ 𝔽_p} χ(f(x))` and
  `S₂ = ∑_{x ∈ 𝔽_{p²}} χ(N f(x))` (`p²/2` evaluations), the others from the functional equation
  `c_{D−k} = c_D · conj(c_k) / pᵏ`, with `c_D` among the elements of norm `p^D` of `ℤ[ω]` or
  `ℤ[i]`. The candidates for `#Jac(𝔽_p) = ∏_χ L_χ(1)` (one in general, up to a few dozen when a
  coefficient vanishes).
* `chainZ`: the fibres of `x` through the points of `Γ̄` are rational (`n` points each, `F_φ`
  their sum, the divisor of `x − x_φ`), so every integer vector `v` on these points is a divisor
  with a known class, effective after adding fibres (`normV`). A node is a smooth divisor
  `D_i = ∑ z R + c_i Γ̄ + δ_i + ∑ κ_φ F_φ` (as divisors, `R` the relations found, `δ_i` a small
  vector). A step looks for a smooth residual of `2 D_i + E`, `E = norm(j Γ̄ − 2 δ_i − δ)`, over
  the small `δ` and `j`: then `c_{i+1} = −(2 c_i + j)`, `δ_{i+1} = δ`. About `g!` attempts per
  step, `log₂ N` steps.
* `reprZ`: for a target `T`, digits `m_i ≥ 0` with `∑ m_i c_i = T − ρ` (the `c_i` alternate in
  sign and double: a greedy expansion), and `A_T = ∑ m_i D_i + norm(ρ Γ̄ − ∑ m_i δ_i)`, of class
  `T Γ̄`: principal (one kernel on `colsNH`) if and only if `T Γ̄ ∼ 0`. `N` is tested for each
  candidate, then divided by its prime factors as long as the test holds.
* `chainHintZ`: the proposal of `chainHint`; when it has none, the directed chain at the first
  checked primes of good reduction `p ≡ 1 (mod n)` below `zetaPmax`.
  `torsOracleKP` is the oracle of the front ends with this proposal, **`torsOracleKP_spec`**.
-/

open Polynomial CPoly CPoly.Kron

namespace Sup

namespace ChainZ

open ChainProp

/-! ### `ℤ[ω]` (`t = 3`) and `ℤ[i]` (otherwise) -/

/-- `a + b θ`. -/
abbrev QI := ℤ × ℤ

def qmul (t : ℕ) (x y : QI) : QI :=
  if t == 3 then (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
  else (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def qadd (x y : QI) : QI := (x.1 + y.1, x.2 + y.2)

def qconj (t : ℕ) (x : QI) : QI := if t == 3 then (x.1 - x.2, -x.2) else (x.1, -x.2)

def qnorm (t : ℕ) (x : QI) : ℤ :=
  if t == 3 then x.1 * x.1 - x.1 * x.2 + x.2 * x.2 else x.1 * x.1 + x.2 * x.2

def qpow (t : ℕ) (x : QI) : ℕ → QI
  | 0 => (1, 0)
  | k + 1 => qmul t (qpow t x k) x

def qunits (t : ℕ) : List QI :=
  if t == 3 then [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]
  else [(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- An element of norm `p`. -/
def findPi (t p : ℕ) : Option QI :=
  let B := 2 * Nat.sqrt p + 2
  (List.range B).findSome? fun a ↦ (List.range B).findSome? fun b ↦
    if qnorm t ((a : ℤ), (b : ℤ)) == (p : ℤ) then some ((a : ℤ), (b : ℤ)) else none

/-! ### Character sums -/

/-- The table of a character of order `m` of `𝔽_p^×`: `tab[t] = k` when
`t^((p−1)/m) = wᵏ`, `w` of order `m`. -/
def chTab (p m : ℕ) : Array ℕ := Id.run do
  let e := (p - 1) / m
  let mut w := 1
  for t in [2:p] do
    let v := Cantor.powMod p t e
    if v != 1 && (m != 4 || v * v % p != 1) then
      w := v
      break
  let mut pw : Array ℕ := #[1]
  for _ in [1:m] do
    pw := pw.push (pw.back! * w % p)
  let mut tab : Array ℕ := Array.replicate p 0
  for t in [1:p] do
    let v := Cantor.powMod p t e
    tab := tab.set! t ((pw.findIdx? (· == v)).getD 0)
  return tab

/-- The number of `x ∈ 𝔽_p` with `χ(f(x)) = wᵏ`. -/
def cnt1 (p m : ℕ) (f tab : Array ℕ) : Array ℤ := Id.run do
  let mut c : Array ℤ := Array.replicate m 0
  for a in [0:p] do
    let v := f.foldr (fun co acc ↦ (co + a * acc) % p) 0
    if v != 0 then c := c.modify tab[v]! (· + 1)
  return c

/-- The number of `x ∈ 𝔽_{p²}` with `χ(N f(x)) = wᵏ` (`𝔽_{p²} = 𝔽_p(√ν)`; conjugate `x` are
counted together). -/
def cnt2 (p m : ℕ) (f tab : Array ℕ) : Array ℤ := Id.run do
  let mut nr := 2
  for t in [2:p] do
    if Cantor.powMod p t ((p - 1) / 2) != 1 then
      nr := t
      break
  let L := f.size
  let mut c : Array ℤ := Array.replicate m 0
  for a in [0:p] do
    for b in [0:(p + 1) / 2] do
      let mut r0 := 0
      let mut r1 := 0
      let bn := b * nr % p
      for i in [0:L] do
        let t0 := (r0 * a + r1 * bn + f[L - 1 - i]!) % p
        let t1 := (r0 * b + r1 * a) % p
        r0 := t0
        r1 := t1
      let nm := (r0 * r0 + (p - nr) * (r1 * r1 % p)) % p
      if nm != 0 then c := c.modify tab[nm]! (· + (if b == 0 then 1 else 2))
  return c

/-- `∑ cnt_k θᵏ` for `θ` of order `m`. -/
def qsum (m : ℕ) (c : Array ℤ) : QI :=
  if m == 3 then (c[0]! - c[2]!, c[1]! - c[2]!)
  else if m == 4 then (c[0]! - c[2]!, c[1]! - c[3]!)
  else (c[0]! - c[1]!, 0)

/-- `L_χ(1)` for the coefficients `1, c₁, c₂` and the leading coefficient `top`, the others by
the functional equation; `none` when the data are inconsistent. -/
def lOne (t p D : ℕ) (c1 c2 top : QI) : Option QI := Id.run do
  let low : ℕ → QI := fun k ↦ if k == 0 then (1, 0) else if k == 1 then c1 else c2
  let mut s : QI := (0, 0)
  for k in [0:D + 1] do
    let x := qmul t top (qconj t (low (D - k)))
    let q : ℤ := (p : ℤ) ^ (D - k)
    let hi : Option QI :=
      if D - k ≤ 2 && x.1 % q == 0 && x.2 % q == 0 then some (x.1 / q, x.2 / q) else none
    if k ≤ 2 then
      if D - k ≤ 2 then
        match hi with
        | none => return none
        | some h => if h != low k then return none
      s := qadd s (low k)
    else
      match hi with
      | none => return none
      | some h => s := qadd s h
  return some s

/-- The candidates for `L_χ(1)`. -/
def lCands (t p D : ℕ) (c1 c2 : QI) (real : Bool) : List QI :=
  let tops : List QI :=
    if real then (if D % 2 == 0 then [((p : ℤ) ^ (D / 2), 0)] else [])
    else
      match findPi t p with
      | none => []
      | some π =>
        (List.range (D + 1)).flatMap fun a ↦ (qunits t).map fun u ↦
          qmul t u (qmul t (qpow t π a) (qpow t (qconj t π) (D - a)))
  (tops.filterMap fun top ↦ lOne t p D c1 c2 top).eraseDups

/-- `(S₁² + S₂)/2`. -/
def coef2 (t : ℕ) (s1 s2 : QI) : QI :=
  let x := qadd (qmul t s1 s1) s2
  (x.1 / 2, x.2 / 2)

/-- **The candidates for `#Jac(𝔽_p)`** of `yⁿ = f` (untrusted). -/
def jacCands (p n : ℕ) (f : Array ℕ) : List ℕ :=
  let D := f.size - 2
  if p % n != 1 || D < 2 || D > 5 || Nat.gcd n (f.size - 1) != 1 then [] else
  let out : List ℤ :=
    if n == 3 then
      let tab := chTab p 3
      let s1 := qsum 3 (cnt1 p 3 f tab)
      let s2 := qsum 3 (cnt2 p 3 f tab)
      (lCands 3 p D s1 (coef2 3 s1 s2) false).map (qnorm 3)
    else if n == 4 then
      let tab := chTab p 4
      let a1 := cnt1 p 4 f tab
      let a2 := cnt2 p 4 f tab
      let s1 := qsum 4 a1
      let s2 := qsum 4 a2
      let r1 : QI := (a1[0]! - a1[1]! + a1[2]! - a1[3]!, 0)
      let r2 : QI := (a2[0]! - a2[1]! + a2[2]! - a2[3]!, 0)
      let l4 := (lCands 4 p D s1 (coef2 4 s1 s2) false).map (qnorm 4)
      let l2 := (lCands 4 p D r1 (coef2 4 r1 r2) true).map (·.1)
      l4.flatMap fun x ↦ l2.map fun y ↦ x * y
    else if n == 2 then
      let tab := chTab p 2
      let s1 := qsum 2 (cnt1 p 2 f tab)
      let s2 := qsum 2 (cnt2 p 2 f tab)
      (lCands 4 p D s1 (coef2 4 s1 s2) true).map (·.1)
    else []
  ((out.filter (0 < ·)).map Int.toNat).eraseDups

/-! ### The directed chain -/

/-- Per-fibre normalisation: `(v − ∑ min_φ F_φ, min)`. -/
def normV (fib : Array ℕ) (nf : ℕ) (v : Array ℤ) : Array ℤ × Array ℤ :=
  let mins : Array ℤ := (Array.range nf).map fun φ ↦
    ((Array.range v.size).foldl (fun (m : Option ℤ) i ↦
      if fib[i]! == φ then
        match m with
        | none => some v[i]!
        | some x => some (min x v[i]!)
      else m) none).getD 0
  (v.mapIdx fun i x ↦ x - mins[fib[i]!]!, mins)

/-- The lists of `r` naturals of sum `s`. -/
def comps : ℕ → ℕ → List (List ℕ)
  | 0, s => if s == 0 then [[]] else []
  | r + 1, s => (List.range (s + 1)).flatMap fun a ↦ (comps r (s - a)).map (a :: ·)

/-- The divisor of a non-negative vector on the points `S`. -/
def dvOf (nV : ℕ) (S : Array ℕ) (v : Array ℤ) : Array (ℕ × ℕ) :=
  dAdd nV ((Array.range S.size).map fun i ↦ (S[i]!, v[i]!.toNat)) #[]

/-- A node: `D = ∑ z_k R_k + c Γ̄ + δ + ∑ κ_φ F_φ`. -/
structure Node where
  c : ℤ
  dl : Array ℤ
  kap : Array ℤ
  D : Array (ℕ × ℕ)
  z : Array ℤ
  deriving Inhabited

/-- The fibres of `Γ`: the points `S` (indices in `V`), the fibre of each, the number of fibres,
and `Γ` as a vector on `S`; `none` when a fibre has not `n` rational points with `y ≠ 0`. -/
def fibres (n : ℕ) (V : Array (ℕ × ℕ)) (Γ : Array (ℕ × ℕ)) :
    Option (Array ℕ × Array ℕ × ℕ × Array ℤ) := Id.run do
  let mut xs : Array ℕ := #[]
  for q in Γ do
    let x := V[q.1]!.1
    if !xs.contains x then xs := xs.push x
  let mut S : Array ℕ := #[]
  let mut fib : Array ℕ := #[]
  for φ in [0:xs.size] do
    let idxs := (Array.range V.size).filter fun i ↦ V[i]!.1 == xs[φ]!
    if idxs.size != n then return none
    S := S ++ idxs
    fib := fib ++ Array.replicate n φ
  let γ : Array ℤ := S.map fun i ↦ (((Γ.find? fun q ↦ q.1 == i).map fun q ↦ (q.2 : ℤ)).getD 0)
  return some (S, fib, xs.size, γ)

/-- **The directed chain** (see the header): the nodes and the relations; `cmax` the size to
reach, `maxAtt` the number of residual divisors allowed. -/
def chainZ (p n : ℕ) (f : Array ℕ) (V : Array (ℕ × ℕ)) (Γ : Array (ℕ × ℕ))
    (S fib : Array ℕ) (nf : ℕ) (γ : Array ℤ) (cmax maxAtt : ℕ) :
    Option (Array Node × Array (Array (ℕ × ℕ))) := Id.run do
  let d := f.size - 1
  let g := (n - 1) * (d - 1) / 2
  let nV := V.size
  let r := S.size
  let k0 := Γ.foldl (fun s x ↦ s + x.2) 0
  let mΓ := Γ.foldl (fun s x ↦ max s x.2) 0
  let eCap : ℤ := 30
  let eDeg : ℤ := 45
  let kA := 2 * max g k0 + 45
  let ms := monos n d (kA + g)
  let J := V.mapIdx fun i P ↦
    ptJets p n f ms P.1 P.2 ((if S.contains i then 2 * max g mΓ + 30 else 2 * g) + g + 1)
  let maxdeg := if r ≤ 3 then 12 else if r ≤ 4 then 8 else if r ≤ 6 then 5 else 4
  let cands : List (Array ℤ × ℕ) := (List.range (maxdeg + 1)).flatMap fun dg ↦
    ((comps r dg).filterMap fun δ ↦
      let v : Array ℤ := (δ.map fun a ↦ (a : ℤ)).toArray
      if (normV fib nf v).2.all (· == 0) then some v else none).flatMap fun v ↦
        (List.range 6).map fun j ↦ (v, j)
  let mut nodes : Array Node :=
    #[{ c := 1, dl := Array.replicate r 0, kap := Array.replicate nf 0, D := Γ, z := #[] }]
  let mut rels : Array (Array (ℕ × ℕ)) := #[]
  let mut att := 0
  for _ in [0:200] do
    let cur := nodes.back!
    if cur.c.natAbs > cmax then break
    let mut found : Option Node := none
    let mut seen : Std.HashSet (Array ℤ) := {}
    for (δ, j0) in cands do
      if att ≥ maxAtt then break
      let j : ℤ := if cur.c > 0 then (j0 : ℤ) else -(j0 : ℤ)
      let lab := (normV fib nf ((Array.range r).map fun i ↦ δ[i]! - j * γ[i]!)).1
      if seen.contains lab then continue
      seen := seen.insert lab
      let (E, mins) := normV fib nf ((Array.range r).map fun i ↦ j * γ[i]! - 2 * cur.dl[i]! - δ[i]!)
      if E.any (· > eCap) || E.foldl (· + ·) 0 > eDeg then continue
      let A := dAdd nV (dAdd nV cur.D cur.D) (dvOf nV S E)
      att := att + 1
      match residual p g ms J A with
      | none => pure ()
      | some D' =>
        if !D'.isEmpty then
          let k := rels.size
          rels := rels.push (dAdd nV A D')
          found := some { c := -(2 * cur.c + j), dl := δ,
                          kap := (Array.range nf).map fun φ ↦ -2 * cur.kap[φ]! + mins[φ]!,
                          D := D', z := zComb 1 (zUnit k) (-2) cur.z }
          break
    match found with
    | none => return none
    | some nd => nodes := nodes.push nd
  if nodes.back!.c.natAbs > cmax then return some (nodes, rels) else return none

/-- **The divisor of class `T Γ̄` on the nodes**: the digits `m_i`, the divisor
`A_T = ∑ m_i D_i + E` (dense on `V`), and the coefficients of the fibres in
`A_T = ∑_k (∑_i m_i z_{ik}) R_k + T Γ̄ + ∑_φ w_φ F_φ`. -/
def reprZ (nV : ℕ) (S fib : Array ℕ) (nf : ℕ) (γ : Array ℤ) (nodes : Array Node) (T : ℤ) :
    Array ℕ × Array (ℕ × ℕ) × Array ℤ := Id.run do
  let mut R := T
  let mut m : Array ℕ := Array.replicate nodes.size 0
  for ii in [0:nodes.size] do
    let i := nodes.size - 1 - ii
    let c := nodes[i]!.c
    if R != 0 && (decide (R > 0) == decide (c > 0)) then
      let q := (2 * R.natAbs + c.natAbs) / (2 * c.natAbs)
      m := m.set! i q
      R := R - (q : ℤ) * c
  let mut v : Array ℤ := γ.map fun x ↦ R * x
  let mut w : Array ℤ := Array.replicate nf 0
  let mut A : Array (ℕ × ℕ) := #[]
  for i in [0:nodes.size] do
    if m[i]! != 0 then
      let nd := nodes[i]!
      v := v.mapIdx fun k x ↦ x - (m[i]! : ℤ) * nd.dl[k]!
      w := w.mapIdx fun φ x ↦ x + (m[i]! : ℤ) * nd.kap[φ]!
      A := dAdd nV A (nd.D.map fun x ↦ (x.1, m[i]! * x.2))
  let (E, mins) := normV fib nf v
  return (m, dAdd nV A (dvOf nV S E), w.mapIdx fun φ x ↦ x - mins[φ]!)

/-- Dense multiplicities on `nV` points. -/
def dense (nV : ℕ) (D : Array (ℕ × ℕ)) : List ℕ :=
  (D.foldl (fun (a : Array ℕ) x ↦ a.set! x.1 x.2) (Array.replicate nV 0)).toList

/-- A function of `L((deg R)∞)` vanishing on `R`, if there is one. -/
def prinKer (p : ℕ) [Fact p.Prime] (f : CPoly (ZMod p)) (n : ℕ)
    (Vz : List (ZMod p × ZMod p × ℕ)) (R : List ℕ) : Option (List ℕ) :=
  let Γk := chNZ (chDiv Vz R)
  KerP.kerModP p ((colsNH f n (f.length - 1) Γk (Γk.map fun q ↦ q.2.2).sum).map
    fun v ↦ v.map ZMod.val)

/-- The prime factors (trial division). -/
def primeFactors (N : ℕ) : List ℕ := Id.run do
  let mut out : List ℕ := []
  let mut m := N
  let mut q := 2
  for _ in [0:2000000] do
    if q * q > m then break
    if m % q == 0 then
      out := q :: out
      for _ in [0:64] do
        if m % q != 0 then break
        m := m / q
    q := q + 1
  if m > 1 then out := m :: out
  return out

/-- **The search with the order of the group**: `(N, relations, z)` with `N Γ = ∑ z_k R_k`. -/
def searchZ (p : ℕ) [Fact p.Prime] (fz : CPoly (ZMod p)) (n : ℕ) (f : Array ℕ)
    (V : Array (ℕ × ℕ)) (Γ : Array (ℕ × ℕ)) (maxAtt : ℕ) :
    Option (ℕ × Array (Array (ℕ × ℕ)) × Array ℤ) := Id.run do
  let cands := jacCands p n f
  if cands.isEmpty then return none
  match fibres n V Γ with
  | none => return none
  | some (S, fib, nf, γ) =>
    let cmax := cands.foldl max 0
    match chainZ p n f V Γ S fib nf γ cmax maxAtt with
    | none => return none
    | some (nodes, rels) =>
      let nV := V.size
      let Vz : List (ZMod p × ZMod p × ℕ) :=
        (List.range nV).map fun i ↦ ((V[i]!.1 : ZMod p), (V[i]!.2 : ZMod p), i)
      let test : ℕ → Bool := fun T ↦
        T != 0 && (prinKer p fz n Vz (dense nV (reprZ nV S fib nf γ nodes (T : ℤ)).2.1)).isSome
      match cands.find? test with
      | none => return none
      | some N =>
        let mut T := N
        for q in primeFactors N do
          for _ in [0:64] do
            if T % q != 0 || !test (T / q) then break
            T := T / q
        let (m, A, w) := reprZ nV S fib nf γ nodes (T : ℤ)
        -- `T Γ̄ = A_T − ∑_k (∑_i m_i z_{ik}) R_k − ∑_φ w_φ F_φ`
        let mut z : Array ℤ := Array.replicate rels.size 0
        for i in [0:nodes.size] do
          if m[i]! != 0 then z := zComb 1 z (-(m[i]! : ℤ)) nodes[i]!.z
        z := z ++ Array.replicate (rels.size - z.size) 0
        let mut rs := rels
        for φ in [0:nf] do
          rs := rs.push (dAdd nV ((Array.range S.size).filterMap fun i ↦
            if fib[i]! == φ then some (S[i]!, 1) else none) #[])
          z := z.push (-w[φ]!)
        rs := rs.push A
        z := z.push 1
        return some (T, rs, z)

/-- **The chain certificate of `Γ` on `yⁿ = f` over `𝔽_p` from the order of the Jacobian**
(untrusted; the packaging of `ChainProp.certZ`). -/
def certZZ (p : ℕ) [Fact p.Prime] (f : CPoly (ZMod p)) (n : ℕ) (Γ : List (ZMod p × ZMod p × ℕ))
    (maxAtt : ℕ) : Option ChainCert := Id.run do
  let fN : Array ℕ := (f.map ZMod.val).toArray
  let V := points p n fN
  let mut G0 : Array (ℕ × ℕ) := #[]
  for q in Γ do
    if q.2.2 != 0 then
      match V.findIdx? fun P ↦ P.1 == q.1.val && P.2 == q.2.1.val with
      | none => return none
      | some i =>
        if G0.any fun x ↦ x.1 == i then return none
        G0 := G0.push (i, q.2.2)
  let G := dAdd V.size G0 #[]
  match searchZ p f n fN V G maxAtt with
  | none => return none
  | some (N, rels, z) =>
    let mut used : Array Bool := Array.replicate V.size false
    for k in [0:rels.size] do
      if z.getD k 0 != 0 then
        for x in rels[k]! do used := used.set! x.1 true
    for x in G0 do used := used.set! x.1 false
    let mut Vc : List (ℕ × ℕ × ℕ) := []
    for ii in [0:V.size] do
      let i := V.size - 1 - ii
      if used[i]! then Vc := (V[i]!.1, V[i]!.2, i) :: Vc
    Vc := (G0.toList.map fun x ↦ (V[x.1]!.1, V[x.1]!.2, x.1)) ++ Vc
    let Vz : List (ZMod p × ZMod p × ℕ) := Vc.map fun v ↦ ((v.1 : ZMod p), (v.2.1 : ZMod p), v.2.2)
    let mut out : List (List ℕ × ℤ × List ℕ) := []
    for k in [0:rels.size] do
      if z.getD k 0 != 0 then
        let R := dense V.size rels[k]!
        match prinKer p f n Vz R with
        | none => return none
        | some cs => out := (R, z.getD k 0, cs) :: out
    return some { V := Vc, m := dense V.size G, rels := out, N := N }

variable {K : Type*} [Field K] [DecidableEq K]

variable (redAt : (p : ℕ) → Option (RedFns p K)) (cp : CertProv K)

/-- The certificate at `p` from the order of the Jacobian, when `p` is a checked prime of good
reduction. -/
def certPZ (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) (maxAtt p : ℕ) :
    Option (ℕ × ChainCert) :=
  let α : Fin l.length → K := fun q ↦ (l.get q).1
  let β : Fin l.length → K := fun q ↦ (l.get q).2.1
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    match redAt p with
    | some R =>
      if goodPrime redAt cp fK n α β p then
        (certZZ p (fK.map R.red) n (l.map fun q ↦ (R.red q.1, R.red q.2.1, q.2.2)) maxAtt).map
          fun c ↦ (p, c)
      else none
    | none => none
  else none

/-- **The proposal from the orders of the Jacobians** (untrusted): `n ∈ {2, 3, 4}`,
`gcd(n, deg f) = 1`, `deg f ≤ 6`, genus `2` to `5`; the primes `p ≡ 1 (mod n)` of `ps`, at most
`tries` of them checked of good reduction; two certificates, a third when the multiple `t` of the
first pair is above `2`, and the pair of smallest `t`. -/
def zetaHint (ps : List ℕ) (tries maxAtt : ℕ) (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) :
    Option (ℕ × ℕ × ChainCert × ChainCert) :=
  let d := fK.length - 1
  let g := (n - 1) * (d - 1) / 2
  if 2 ≤ g ∧ g ≤ 5 ∧ 2 ≤ n ∧ n ≤ 4 ∧ d ≤ 6 ∧ Nat.Coprime n d ∧ (l.map fun q ↦ q.2.2).sum ≠ 0 then
    let α : Fin l.length → K := fun q ↦ (l.get q).1
    let β : Fin l.length → K := fun q ↦ (l.get q).2.1
    let ps' := firstGood (fun p ↦ goodPrime redAt cp fK n α β p) tries
      (ps.filter fun p ↦ decide (p % n = 1))
    let tOfC : (ℕ × ChainCert) → (ℕ × ChainCert) → ℕ := fun a b ↦ tFast a.1 b.1 a.2.N b.2.N
    match OrdHint.firstK (certPZ redAt cp fK n l maxAtt) 2 ps' with
    | [a, b] =>
      if tOfC a b ≤ 2 then some (a.1, b.1, a.2, b.2)
      else
        match OrdHint.firstK (certPZ redAt cp fK n l maxAtt) 1
            (ps'.filter fun p ↦ decide (b.1 < p)) with
        | [c] =>
          let best := [(a, c), (b, c)].foldl
            (fun (x : (ℕ × ChainCert) × (ℕ × ChainCert)) y ↦
              if tOfC y.1 y.2 < tOfC x.1 x.2 then y else x) (a, b)
          some (best.1.1, best.2.1, best.1.2, best.2.2)
        | _ => some (a.1, b.1, a.2, b.2)
    | _ => none
  else none

/-- **The proposal of the front ends**: the walk (`chainHint`), then the directed chain. -/
def chainHintZ (ps zps : List ℕ) (cap mul tries maxAtt : ℕ) (fK : CPoly K) (n : ℕ)
    (l : List (K × K × ℕ)) : Option (ℕ × ℕ × ChainCert × ChainCert) :=
  match chainHint redAt cp ps cap mul fK n l with
  | some h => some h
  | none => zetaHint redAt cp zps tries maxAtt fK n l

end ChainZ

/-! ### The oracle of the front ends -/

section Front

variable {K : Type*} [Field K] [DecidableEq K] (redAt : (p : ℕ) → Option (RedFns p K))
  (ker : List (CPoly K) → Option (List K))

/-- The primes of the directed chain: below `420`. -/
def zetaPs : List ℕ := (List.range 420).filter fun p ↦ decide p.Prime

/-- The directed chain is tried at the first `zetaTries` checked primes of good reduction. -/
def zetaTries : ℕ := 4

/-- The directed chain computes at most `zetaAtt` residual divisors at a prime. -/
def zetaAtt : ℕ := 20000

/-- **The torsion oracle of the front ends**: the chain proposals in genus `≥ 2` (the walk, then
the directed chain from the order of the Jacobian), checked by `torsOracleChF`; then
`torsOracleKH`. -/
def torsOracleKP (ps : List ℕ) (bound : ℕ) (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) :
    Option (Option ℕ) :=
  torsOracleKCF redAt ker
    (ChainZ.chainHintZ redAt (searchCert fK n) (hintPs bound) zetaPs chainCap chainMul zetaTries
      zetaAtt fK n)
    ps bound fK n l

/-- **`torsOracleKP` is correct** (the statement of `torsOracleKH_spec`). -/
theorem torsOracleKP_spec [CharZero K]
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (ps : List ℕ) (bound : ℕ) {fK : CPoly K} {n : ℕ} (hsq : Squarefree (CPoly.toPoly fK))
    (hcop : Nat.Coprime n (fK.length - 1)) :
    TorsSpecN fK n (torsOracleKP redAt ker ps bound fK n) :=
  torsOracleKCF_spec redAt ker hred _ ps bound hsq hcop

end Front

end Sup
