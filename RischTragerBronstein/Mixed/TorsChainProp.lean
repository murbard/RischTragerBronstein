import RischTragerBronstein.Mixed.TorsChain

/-!
# Chain certificates: the proposal (a185, untrusted)

Everything here is unverified search; its output is a `ChainCert`, checked by `chainTestR`
(`Mixed/TorsChain.lean`).

On the reduced curve `yⁿ = f̄(x)` over `𝔽_p` (`gcd(n, deg f) = 1`, genus `g`) a divisor is
*smooth* when it is supported on rational affine points with `y ≠ 0`. For a smooth `A` of degree
`k` the function `W` of least pole order in `L((k + g)∞)` vanishing on `A` has divisor
`A + D′ − (k + deg D′)∞`, `deg D′ ≤ g`; when `D′` is smooth (about one time in `g!`) the divisor
`R = A + D′` is a relation and `D′ ∼ −A`. The search keeps smooth representatives `D_c ∼ c Γ̄`
with integer vectors `z` (`D_c = c Γ̄ + ∑ z_k R_k` as divisors):

* seeds `A = j Γ̄ + D_c` (label `−(j + c)`; `D_c = 0` first; `j` up to `48` in a list that
  spreads the labels), and `Γ̄` itself when `deg Γ̄ ≤ g`; the seeds are resumed (at most six
  rounds) when the walk has no new sum to try;
* steps `A = D_a + D_b` or `D_a + D_b + D_c` (`c = −(a + b)`, `−(a + b + c)`), drawn by a fixed
  linear congruential sequence;
* an empty `D′`, or two labels `c ≠ c′` with the same divisor, give a multiple of the order with
  its vector; up to five multiples are combined by Bézout.

`chainHint`: the certificates at the first primes of good reduction with `p^g` below a cap (at
most three primes are tried, `500 + 16 √(p^g)` residual divisors at each), and the pair of primes
of smallest `t` (`OrdHint.tOf`). `torsOracleKP`: the oracle of the front ends
with this proposal, **`torsOracleKP_spec`**.
-/

open Polynomial CPoly CPoly.Kron

namespace Sup

namespace ChainProp

/-- The product of two series modulo `p`, truncated at order `e`. -/
def smulT (p e : ℕ) (a b : Array ℕ) : Array ℕ := Id.run do
  let mut r : Array ℕ := Array.replicate (min e (a.size + b.size - 1)) 0
  for i in [0:a.size] do
    if i < e then
      let x := a[i]!
      if x != 0 then
        for j in [0:b.size] do
          if i + j < e then
            r := r.modify (i + j) fun v ↦ (v + x * b[j]!) % p
  return r

/-- The coefficients of `f(a + t)` modulo `p`. -/
def shiftP (p : ℕ) (f : Array ℕ) (a : ℕ) : Array ℕ := Id.run do
  let mut g := f
  let L := g.size
  for i in [0:L] do
    for jj in [0:L - 1 - i] do
      let j := L - 2 - jj
      g := g.set! j ((g[j]! + a * g[j + 1]!) % p)
  return g

/-- The branch `y(t)` at `(a, b)` modulo `tᵉ` (Hensel, no division by the order). -/
def yjet (p n : ℕ) (f : Array ℕ) (a b e : ℕ) : Array ℕ := Id.run do
  let fa := shiftP p f a
  let inv := Cantor.powMod p (n * Cantor.powMod p b (n - 1) % p) (p - 2)
  let mut y : Array ℕ := #[b % p]
  for k in [1:e] do
    let mut pw : Array ℕ := #[1]
    for _ in [0:n] do
      pw := smulT p (k + 1) pw y
    let ck := pw.getD k 0 % p
    y := y.push ((fa.getD k 0 + p - ck) * inv % p)
  return y

/-- The monomials `xᵃ yⁱ` of weight `n a + d i ≤ M`, by increasing weight: `(weight, a, i)`. -/
def monos (n d M : ℕ) : Array (ℕ × ℕ × ℕ) :=
  let l := (List.range n).flatMap fun i ↦ (List.range (M / n + 1)).filterMap fun a ↦
    if n * a + d * i ≤ M then some (n * a + d * i, a, i) else none
  l.toArray.qsort fun x y ↦ x.1 < y.1

/-- The jets modulo `tᵉ` of the monomials `ms` at the point `(a, b)`. -/
def ptJets (p n : ℕ) (f : Array ℕ) (ms : Array (ℕ × ℕ × ℕ)) (a b e : ℕ) : Array (Array ℕ) :=
  Id.run do
    let y := yjet p n f a b e
    let mut yp : Array (Array ℕ) := #[#[1]]
    for i in [1:n] do
      yp := yp.push (smulT p e yp[i - 1]! y)
    let amax := ms.foldl (fun m x ↦ max m x.2.1) 0
    let mut xp : Array (Array ℕ) := #[#[1]]
    for k in [1:amax + 1] do
      xp := xp.push (smulT p e xp[k - 1]! #[a % p, 1])
    return ms.map fun x ↦
      let s := smulT p e xp[x.2.1]! yp[x.2.2]!
      s ++ Array.replicate (e - s.size) 0

/-- The sum of two divisors (sparse, sorted by point index) on `nV` points. -/
def dAdd (nV : ℕ) (A B : Array (ℕ × ℕ)) : Array (ℕ × ℕ) := Id.run do
  let mut d : Array ℕ := Array.replicate nV 0
  for x in A do d := d.modify x.1 (· + x.2)
  for x in B do d := d.modify x.1 (· + x.2)
  let mut r : Array (ℕ × ℕ) := #[]
  for i in [0:nV] do
    if d[i]! != 0 then r := r.push (i, d[i]!)
  return r

/-- **The residual divisor**: for the smooth `A` (degree `k`), the function of least pole order
in `L((k + g)∞)` vanishing on `A`; its other zeros `D′` when they are all at the points of the
table `J` (`J[P][j]`: the jet of the `j`-th monomial at `P`). -/
def residual (p g : ℕ) (ms : Array (ℕ × ℕ × ℕ)) (J : Array (Array (Array ℕ)))
    (A : Array (ℕ × ℕ)) : Option (Array (ℕ × ℕ)) := Id.run do
  let k := A.foldl (fun s x ↦ s + x.2) 0
  let M := k + g
  let cnt := (ms.filter fun x ↦ x.1 ≤ M).size
  let cols : List (List ℕ) := (List.range cnt).map fun j ↦
    A.toList.flatMap fun x ↦ ((J[x.1]!)[j]!.extract 0 x.2).toList
  match KerP.kerModP p cols with
  | none => return none
  | some W =>
    let Wa := W.toArray
    let mut Mw := 0
    for j in [0:cnt] do
      if Wa.getD j 0 != 0 then Mw := ms[j]!.1
    if Mw < k then return none
    let extra := Mw - k
    let mut D : Array (ℕ × ℕ) := #[]
    let mut tot := 0
    let mut bad := false
    for P in [0:J.size] do
      let mA := ((A.find? fun x ↦ x.1 == P).map fun x ↦ x.2).getD 0
      let e := mA + extra + 1
      let JP := J[P]!
      let mut ord := e
      for t in [0:e] do
        let mut s := 0
        for j in [0:cnt] do
          let c := Wa.getD j 0
          if c != 0 then s := s + c * (JP[j]!).getD t 0
        if s % p != 0 then
          ord := t
          break
      if ord == e || ord < mA then
        bad := true
        break
      tot := tot + ord
      if ord > mA then D := D.push (P, ord - mA)
    if bad || tot != Mw then return none
    return some D

/-- `u • z + v • z'` on dense integer vectors. -/
def zComb (u : ℤ) (z : Array ℤ) (v : ℤ) (z' : Array ℤ) : Array ℤ :=
  (Array.range (max z.size z'.size)).map fun i ↦ u * z.getD i 0 + v * z'.getD i 0

/-- The state of the search. -/
structure St where
  /-- `(c, D, z)`: `D = c Γ̄ + ∑ z_k R_k` -/
  nodes : Array (ℤ × Array (ℕ × ℕ) × Array ℤ) := #[]
  /-- the relations (principal divisors) -/
  rels : Array (Array (ℕ × ℕ)) := #[]
  /-- `(M, z)`: `M Γ̄ = ∑ z_k R_k` -/
  mults : Array (ℕ × Array ℤ) := #[]
  /-- the labels tried -/
  labels : Std.HashSet ℤ := {}
  /-- the index of the node of a divisor -/
  idx : Std.HashMap (Array (ℕ × ℕ)) ℕ := {}

/-- A new class `D = c Γ̄ + ∑ z_k R_k`. -/
def St.push (s : St) (c : ℤ) (D : Array (ℕ × ℕ)) (z : Array ℤ) : St :=
  if D.isEmpty then
    if c == 0 then s
    else if c < 0 then { s with mults := s.mults.push (c.natAbs, z) }
    else { s with mults := s.mults.push (c.natAbs, zComb (-1) z 0 #[]) }
  else
    match s.idx[D]? with
    | some i =>
      let (c2, _, z2) := s.nodes[i]!
      if c == c2 then s
      else if c2 < c then { s with mults := s.mults.push ((c - c2).natAbs, zComb 1 z2 (-1) z) }
      else { s with mults := s.mults.push ((c - c2).natAbs, zComb 1 z (-1) z2) }
    | none => { s with nodes := s.nodes.push (c, D, z), idx := s.idx.insert D s.nodes.size }

/-- The unit vector of the relation `k`. -/
def zUnit (k : ℕ) : Array ℤ := (Array.replicate k (0 : ℤ)).push 1

/-- **The search** on the curve `yⁿ = f` over `𝔽_p` for the divisor `Γ` (sparse on the points
`V`): the final state and the number of residual divisors computed. -/
def searchSt (p n : ℕ) (f : Array ℕ) (V : Array (ℕ × ℕ)) (Γ : Array (ℕ × ℕ)) (maxAtt : ℕ) :
    St × ℕ := Id.run do
  let d := f.size - 1
  let g := (n - 1) * (d - 1) / 2
  let nV := V.size
  let k0 := Γ.foldl (fun s x ↦ s + x.2) 0
  let mut st : St := {}
  if k0 == 0 || nV == 0 then return (st, 0)
  if k0 ≤ g then
    st := { st with
      nodes := #[(1, Γ, #[])], labels := st.labels.insert 1, idx := st.idx.insert Γ 0 }
  -- Rounds of two phases. Seeds on one table of jets: `A = j Γ + D` for the classes `D` found
  -- (and `D = 0`), `c = −(j + c_D)`, `j` in a list that spreads the labels (sums of labels in an
  -- interval coincide), until 8 new classes. Then the walk, until it has no new sum to try.
  let mut att := 0
  let js := ([1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 19, 24, 30, 38, 48] : List ℕ).filter
    fun j ↦ j * k0 ≤ 150
  let jmax := js.foldl max 0
  let mmax := Γ.foldl (fun s x ↦ max s x.2) 0
  let msS := monos n d (jmax * k0 + 2 * g)
  let JS := V.mapIdx fun i P ↦
    ptJets p n f msS P.1 P.2 ((if Γ.any fun x ↦ x.1 == i then jmax * mmax else 0) + 2 * g + 1)
  let msW := monos n d (4 * g)
  let JW := V.map fun P ↦ ptJets p n f msW P.1 P.2 (4 * g + 1)
  let mut seed := 12345
  let mut tried : Std.HashSet (Array (ℕ × ℕ)) := {}
  for _ in [0:6] do
    if st.mults.size ≥ 5 || att ≥ maxAtt then break
    -- seeds
    let target := st.nodes.size + 8
    let att0 := att
    for t in [0:41] do
      if st.nodes.size ≥ target || !st.mults.isEmpty || att ≥ maxAtt then break
      -- `t = 0`: no class; `t ≥ 1`: the class of index `t - 1`
      if t > st.nodes.size then break
      let (c0, D0, z0) : ℤ × Array (ℕ × ℕ) × Array ℤ :=
        if t == 0 then (0, #[], #[]) else st.nodes[t - 1]!
      for j in js do
        if st.nodes.size ≥ target || !st.mults.isEmpty then break
        let c := -((j : ℤ) + c0)
        if c == 0 || st.labels.contains c then continue
        let A := dAdd nV (Γ.map fun x ↦ (x.1, j * x.2)) D0
        if tried.contains A then continue
        att := att + 1
        tried := tried.insert A
        match residual p g msS JS A with
        | none => pure ()
        | some D =>
          -- a label is closed by a success only: another divisor of the class may still split
          st := { st with labels := st.labels.insert c }
          let k := st.rels.size
          st := { st with rels := st.rels.push (dAdd nV A D) }
          st := st.push c D (zComb 1 (zUnit k) (-1) z0)
    -- the walk
    let mut skips := 0
    for _ in [0:50 * maxAtt] do
      if st.mults.size ≥ 5 || att ≥ maxAtt || st.nodes.size < 1 || skips > 3000 then break
      skips := skips + 1
      -- half of the draws among the last 16 classes: the labels must grow past the order
      let sz := st.nodes.size
      let pick : ℕ → ℕ := fun s ↦
        if (s / 1048576) % 2 == 1 then (s / 65536) % sz
        else sz - 1 - (s / 65536) % (min sz 16)
      seed := (seed * 1103515245 + 12345) % 2147483648
      let i := pick seed
      seed := (seed * 1103515245 + 12345) % 2147483648
      let j := pick seed
      seed := (seed * 1103515245 + 12345) % 2147483648
      let k := pick seed
      let three := (seed / 4194304) % 2 == 1
      let (ca, Da, za) := st.nodes[i]!
      let (cb, Db, zb) := st.nodes[j]!
      let (cc, Dc, zc) := if three then st.nodes[k]! else ((0 : ℤ), #[], #[])
      let c := -(ca + cb + cc)
      if c == 0 || c.natAbs > 1000000000000 || st.labels.contains c then continue
      let A := dAdd nV (dAdd nV Da Db) Dc
      if A.foldl (fun s x ↦ s + x.2) 0 > 3 * g || tried.contains A then continue
      att := att + 1
      skips := 0
      tried := tried.insert A
      match residual p g msW JW A with
      | none => pure ()
      | some D =>
        st := { st with labels := st.labels.insert c }
        let r := st.rels.size
        st := { st with rels := st.rels.push (dAdd nV A D) }
        st := st.push c D (zComb 1 (zUnit r) (-1) (zComb 1 (zComb 1 za 1 zb) 1 zc))
    -- nothing new in this round: stop
    if att == att0 then break
  return (st, att)

/-- **The search**: `(N, relations, z)` with `N Γ = ∑ z_k R_k`, the multiples found combined by
Bézout. -/
def search (p n : ℕ) (f : Array ℕ) (V : Array (ℕ × ℕ)) (Γ : Array (ℕ × ℕ)) (maxAtt : ℕ) :
    Option (ℕ × Array (Array (ℕ × ℕ)) × Array ℤ) := Id.run do
  let st := (searchSt p n f V Γ maxAtt).1
  if st.mults.isEmpty then return none
  let mut N := st.mults[0]!.1
  let mut z := st.mults[0]!.2
  for t in [1:st.mults.size] do
    let (M', z') := st.mults[t]!
    let u := Nat.gcdA N M'
    let v := Nat.gcdB N M'
    z := zComb u z v z'
    N := Nat.gcd N M'
  if N == 0 then return none
  return some (N, st.rels, z)

/-- The affine points with `y ≠ 0` of `yⁿ = f` over `𝔽_p`. -/
def points (p n : ℕ) (f : Array ℕ) : Array (ℕ × ℕ) := Id.run do
  let mut bk : Array (List ℕ) := Array.replicate p []
  for bb in [1:p] do
    let b := p - bb
    bk := bk.modify (Cantor.powMod p b n) (b :: ·)
  let mut V : Array (ℕ × ℕ) := #[]
  for a in [0:p] do
    let v := f.foldr (fun c acc ↦ (c + a * acc) % p) 0
    for b in bk[v]! do
      V := V.push (a, b)
  return V

/-- **The chain certificate of `Γ` on `yⁿ = f` over `𝔽_p`** (untrusted). -/
def certZ (p : ℕ) [Fact p.Prime] (f : CPoly (ZMod p)) (n : ℕ) (Γ : List (ZMod p × ZMod p × ℕ))
    (maxAtt : ℕ) : Option ChainCert := Id.run do
  let fN : Array ℕ := (f.map ZMod.val).toArray
  let V := points p n fN
  -- the points of `Γ`, in the order of `Γ`
  let mut G0 : Array (ℕ × ℕ) := #[]
  for q in Γ do
    if q.2.2 != 0 then
      match V.findIdx? fun P ↦ P.1 == q.1.val && P.2 == q.2.1.val with
      | none => return none
      | some i =>
        if G0.any fun x ↦ x.1 == i then return none
        G0 := G0.push (i, q.2.2)
  let G := dAdd V.size G0 #[]
  match search p n fN V G maxAtt with
  | none => return none
  | some (N, rels, z) =>
    let mut used : Array Bool := Array.replicate V.size false
    for k in [0:rels.size] do
      if z.getD k 0 != 0 then
        for x in rels[k]! do used := used.set! x.1 true
    for x in G0 do used := used.set! x.1 false
    -- the labelled points: those of `Γ` first, in the order of `Γ` (the check compares lists)
    let mut Vc : List (ℕ × ℕ × ℕ) := []
    for ii in [0:V.size] do
      let i := V.size - 1 - ii
      if used[i]! then Vc := (V[i]!.1, V[i]!.2, i) :: Vc
    Vc := (G0.toList.map fun x ↦ (V[x.1]!.1, V[x.1]!.2, x.1)) ++ Vc
    let dense : Array (ℕ × ℕ) → List ℕ := fun D ↦
      (D.foldl (fun (a : Array ℕ) x ↦ a.set! x.1 x.2) (Array.replicate V.size 0)).toList
    let Vz : List (ZMod p × ZMod p × ℕ) := Vc.map fun v ↦ ((v.1 : ZMod p), (v.2.1 : ZMod p), v.2.2)
    let mut out : List (List ℕ × ℤ × List ℕ) := []
    for k in [0:rels.size] do
      if z.getD k 0 != 0 then
        let R := dense rels[k]!
        let Γk := chNZ (chDiv Vz R)
        let cols := colsNH f n (f.length - 1) Γk (Γk.map fun q ↦ q.2.2).sum
        match KerP.kerModP p (cols.map fun v ↦ v.map ZMod.val) with
        | none => return none
        | some cs => out := (R, z.getD k 0, cs) :: out
    return some { V := Vc, m := dense G, rels := out, N := N }

variable {K : Type*} [Field K] [DecidableEq K]

/-- The certificate at `p` for the divisor `l` over `K`. -/
def certAtP {p : ℕ} [Fact p.Prime] (R : RedFns p K) (fK : CPoly K) (n : ℕ)
    (l : List (K × K × ℕ)) (maxAtt : ℕ) : Option ChainCert :=
  certZ p (fK.map R.red) n (l.map fun q ↦ (R.red q.1, R.red q.2.1, q.2.2)) maxAtt

variable (redAt : (p : ℕ) → Option (RedFns p K)) (cp : CertProv K)

/-- The certificate at `p`, when `p` is a checked prime of good reduction; at most
`500 + mul · √(p^g)` residual divisors are computed. -/
def certP (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) (mul p : ℕ) :
    Option (ℕ × ChainCert) :=
  let α : Fin l.length → K := fun q ↦ (l.get q).1
  let β : Fin l.length → K := fun q ↦ (l.get q).2.1
  let g := (n - 1) * (fK.length - 2) / 2
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    match redAt p with
    | some R =>
      if goodPrime redAt cp fK n α β p then
        (certAtP R fK n l (500 + mul * Nat.sqrt (p ^ g))).map fun c ↦ (p, c)
      else none
    | none => none
  else none

/-- The first `k` elements of a list that pass `g` (nothing is tested after them). -/
def firstGood (g : ℕ → Bool) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, p :: ps => if g p then p :: firstGood g k ps else firstGood g (k + 1) ps

/-- The multiple tested over the field for two certificates. -/
def tOfC (a b : ℕ × ChainCert) : ℕ := OrdHint.tOf (a.1, a.2.N) (b.1, b.2.N)

/-- **The proposal** (untrusted): genus `2 ≤ g ≤ 5`, `gcd(n, deg f) = 1`; among the first three
checked primes of good reduction of `ps` with `p^g ≤ cap`, the certificates of the first two that
give one, of the third too when the multiple `t` of the first pair is above `2`, and the pair of
smallest `t`. -/
def chainHint (ps : List ℕ) (cap mul : ℕ) (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) :
    Option (ℕ × ℕ × ChainCert × ChainCert) :=
  let d := fK.length - 1
  let g := (n - 1) * (d - 1) / 2
  if 2 ≤ g ∧ g ≤ 5 ∧ Nat.Coprime n d ∧ (l.map fun q ↦ q.2.2).sum ≠ 0 then
    let α : Fin l.length → K := fun q ↦ (l.get q).1
    let β : Fin l.length → K := fun q ↦ (l.get q).2.1
    let ps' := firstGood (fun p ↦ goodPrime redAt cp fK n α β p) 3
      (ps.filter fun p ↦ decide (p ^ g ≤ cap))
    match OrdHint.firstK (certP redAt cp fK n l mul) 2 ps' with
    | [a, b] =>
      if tOfC a b ≤ 2 then some (a.1, b.1, a.2, b.2)
      else
        match OrdHint.firstK (certP redAt cp fK n l mul) 1
            (ps'.filter fun p ↦ decide (b.1 < p)) with
        | [c] =>
          let best := [(a, c), (b, c)].foldl
            (fun (x : (ℕ × ChainCert) × (ℕ × ChainCert)) y ↦
              if tOfC y.1 y.2 < tOfC x.1 x.2 then y else x) (a, b)
          some (best.1.1, best.2.1, best.1.2, best.2.2)
        | _ => some (a.1, b.1, a.2, b.2)
    | _ => none
  else none

end ChainProp

/-! ### The oracle of the front ends -/

section Front

variable {K : Type*} [Field K] [DecidableEq K] (redAt : (p : ℕ) → Option (RedFns p K))
  (ker : List (CPoly K) → Option (List K))

/-- The cap on `p^g` of the chain proposal. -/
def chainCap : ℕ := 2000000

/-- The chain proposal computes at most `500 + chainMul · √(p^g)` residual divisors at `p`. -/
def chainMul : ℕ := 16

/-- **The torsion oracle of the front ends**: the chain proposal in genus `≥ 2`, then
`torsOracleKH`. -/
def torsOracleKP (ps : List ℕ) (bound : ℕ) (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) :
    Option (Option ℕ) :=
  torsOracleKC redAt ker
    (ChainProp.chainHint redAt (searchCert fK n) (hintPs bound) chainCap chainMul fK n)
    ps bound fK n l

/-- **`torsOracleKP` is correct** (the statement of `torsOracleKH_spec`). -/
theorem torsOracleKP_spec [CharZero K]
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (ps : List ℕ) (bound : ℕ) {fK : CPoly K} {n : ℕ} (hsq : Squarefree (CPoly.toPoly fK))
    (hcop : Nat.Coprime n (fK.length - 1)) :
    TorsSpecN fK n (torsOracleKP redAt ker ps bound fK n) :=
  torsOracleKC_spec redAt ker hred _ ps bound hsq hcop

end Front

end Sup
