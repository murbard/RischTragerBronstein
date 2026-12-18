import RischTragerBronstein.Algebraic.NumField

/-!
# A relation among columns over a number field, by multimodular elimination (untrusted)

`kerNF M cols` proposes the coefficients of the first relation among the columns `cols` over
`K = ℚ[θ]/(M)`: the first column `f` that is a combination of the columns before it, with the
coefficient `1` on `f` and `0` after it. That relation is unique, so it is the same modulo every
good prime `q`: each prime is a `31`-bit prime, `K` is replaced by `𝔽_q[θ]/(M)`, the columns are
reduced one after the other against an echelon basis (an incremental elimination that stops at
the first dependent column), and the coefficients are lifted by the Chinese remainder theorem and
rational reconstruction until two successive lifts agree (at most 32 primes, about 990 bits).

Nothing here is proved: the caller checks the proposal exactly (`Sup.prinK`, `∑ cⱼ colⱼ = 0` over
`K` with some `cⱼ ≠ 0`), and falls back to the exact elimination when there is no proposal.
-/

namespace Sup.KerNF

/-- `31`-bit primes. -/
def bigPs : List ℕ := [2147483647, 2147483629, 2147483587, 2147483579, 2147483563, 2147483549,
  2147483543, 2147483497, 2147483489, 2147483477, 2147483423, 2147483399, 2147483353, 2147483323,
  2147483269, 2147483249, 2147483237, 2147483179, 2147483171, 2147483137, 2147483123, 2147483077,
  2147483069, 2147483059, 2147483053, 2147483033, 2147483029, 2147482951, 2147482949, 2147482943,
  2147482937, 2147482921, 2147482877, 2147482873, 2147482867, 2147482859, 2147482819, 2147482817,
  2147482811, 2147482801, 2147482763, 2147482739, 2147482697, 2147482693, 2147482681, 2147482663,
  2147482661, 2147482621, 2147482591, 2147482583, 2147482577, 2147482507, 2147482501, 2147482481,
  2147482417, 2147482409, 2147482367, 2147482361, 2147482349, 2147482343, 2147482327, 2147482291,
  2147482273, 2147482237, 2147482231, 2147482223, 2147482121, 2147482093, 2147482091, 2147482081,
  2147482063, 2147482021, 2147481997, 2147481967, 2147481949, 2147481937, 2147481907, 2147481901,
  2147481899, 2147481893, 2147481883, 2147481863, 2147481827, 2147481811, 2147481797, 2147481793,
  2147481673, 2147481629, 2147481571, 2147481563, 2147481529, 2147481509, 2147481499, 2147481491,
  2147481487, 2147481373]

def powMod (q a e : ℕ) : ℕ := Id.run do
  let mut r := 1
  let mut b := a % q
  let mut e := e
  while e > 0 do
    if e % 2 == 1 then r := r * b % q
    b := b * b % q
    e := e / 2
  return r

def invMod (q a : ℕ) : ℕ := powMod q a (q - 2)

/-- A rational modulo `q`, if its denominator is prime to `q`. -/
def ratMod (q : ℕ) (x : ℚ) : Option ℕ :=
  if x.den == 1 then some (x.num % (q : ℤ)).toNat else
  let d := x.den % q
  if d == 0 then none else some ((x.num % (q : ℤ)).toNat * invMod q d % q)

/-- Polynomials over `𝔽_q` as arrays (low degree first), trimmed. -/
def trimA (a : Array ℕ) : Array ℕ := Id.run do
  let mut a := a
  while a.size > 0 && a.back! == 0 do a := a.pop
  return a

def subMulA (q : ℕ) (a b : Array ℕ) (c : ℕ) (sh : ℕ) : Array ℕ := Id.run do
  -- a - c·X^sh·b
  let mut r := a
  let n := max a.size (b.size + sh)
  while r.size < n do r := r.push 0
  for i in [0:b.size] do
    r := r.set! (i + sh) ((r[i + sh]! + q - c * b[i]! % q) % q)
  return r

/-- Division with remainder by `b ≠ 0` (trimmed). -/
def divModA (q : ℕ) (a b : Array ℕ) : Array ℕ × Array ℕ := Id.run do
  let b := trimA b
  let il := invMod q b.back!
  let mut r := trimA a
  let mut quo : Array ℕ := Array.replicate (r.size + 1) 0
  let mut fuel := r.size + 1
  while fuel > 0 && r.size ≥ b.size && r.size > 0 do
    fuel := fuel - 1
    let sh := r.size - b.size
    let c := r.back! * il % q
    quo := quo.set! sh c
    r := trimA (subMulA q r b c sh)
  return (trimA quo, r)

def mulA (q : ℕ) (a b : Array ℕ) : Array ℕ := Id.run do
  if a.size == 0 || b.size == 0 then return #[]
  let mut r : Array ℕ := Array.replicate (a.size + b.size - 1) 0
  for i in [0:a.size] do
    let ai := a[i]!
    if ai != 0 then
      for j in [0:b.size] do
        r := r.set! (i + j) ((r[i + j]! + ai * b[j]!) % q)
  return r

/-- The ring `𝔽_q[θ]/(m)`, `m` monic of degree `d`; elements are arrays of size `d`. -/
structure Ring where
  q : ℕ
  d : ℕ
  m : Array ℕ

def Ring.red (R : Ring) (t : Array ℕ) : Array ℕ := Id.run do
  let mut t := t
  let mut k := t.size
  while k > R.d do
    k := k - 1
    let c := t[k]!
    if c != 0 then
      for i in [0:R.d] do
        t := t.set! (k - R.d + i) ((t[k - R.d + i]! + R.q - c * R.m[i]! % R.q) % R.q)
      t := t.set! k 0
  let mut r : Array ℕ := Array.replicate R.d 0
  for i in [0:min R.d t.size] do r := r.set! i t[i]!
  return r

def Ring.mul (R : Ring) (a b : Array ℕ) : Array ℕ := R.red (mulA R.q a b)

def Ring.sub (R : Ring) (a b : Array ℕ) : Array ℕ :=
  (Array.range R.d).map fun i ↦ (a[i]! + R.q - b[i]!) % R.q

def Ring.isZero (a : Array ℕ) : Bool := a.all (· == 0)

/-- The inverse in `𝔽_q[θ]/(m)`, if the element is a unit. -/
def Ring.inv (R : Ring) (a : Array ℕ) : Option (Array ℕ) := Id.run do
  let mut r0 := trimA R.m
  let mut r1 := trimA a
  let mut s0 : Array ℕ := #[]
  let mut s1 : Array ℕ := #[1]
  let mut fuel := R.d + 2
  while fuel > 0 && r1.size > 0 do
    fuel := fuel - 1
    let (qu, rr) := divModA R.q r0 r1
    let qs := mulA R.q qu s1
    let mut ns := s0
    while ns.size < qs.size do ns := ns.push 0
    for i in [0:qs.size] do ns := ns.set! i ((ns[i]! + R.q - qs[i]!) % R.q)
    r0 := r1; r1 := rr; s0 := s1; s1 := trimA ns
  if r0.size != 1 then return none
  let c := invMod R.q r0[0]!
  return some (R.red (s0.map fun x ↦ x * c % R.q))

/-- The relation modulo `q`: the first dependent column `f` and the coefficients `w₀, …, w_f`
(`w_f = 1`), or `none` (no relation, or a bad prime). -/
def relMod (R : Ring) (nc : ℕ) (colAt : ℕ → Option (Array (Array ℕ))) :
    Option (ℕ × Array (Array ℕ)) := Id.run do
  let one : Array ℕ := (Array.replicate R.d 0).set! 0 1
  let zero : Array ℕ := Array.replicate R.d 0
  -- basis: (vector normalized to 1 at its pivot row, pivot row, coefficients over the columns)
  let mut basis : Array (Array (Array ℕ) × ℕ × Array (Array ℕ)) := #[]
  for j in [0:nc] do
    let some v0 := colAt j | return none
    let mut v := v0
    let mut w : Array (Array ℕ) := (Array.replicate (j + 1) zero).set! j one
    for (b, piv, bw) in basis do
      let t := v[piv]!
      if !Ring.isZero t then
        for i in [0:v.size] do
          if !Ring.isZero b[i]! then v := v.set! i (R.sub v[i]! (R.mul t b[i]!))
        for i in [0:bw.size] do
          if !Ring.isZero bw[i]! then w := w.set! i (R.sub w[i]! (R.mul t bw[i]!))
    if v.all Ring.isZero then return some (j, w)
    -- a pivot: the first entry that is a unit
    let mut found := false
    for i in [0:v.size] do
      if !found && !Ring.isZero v[i]! then
        match R.inv v[i]! with
        | some u =>
          found := true
          basis := basis.push (v.map (R.mul u ·), i, w.map (R.mul u ·))
        | none => pure ()
    if !found then return none
  return none

/-- Chinese remainders: `x ≡ a (mod Q)`, `x ≡ b (mod q)`, `0 ≤ x < Q q`. -/
def crt (Q a q b : ℕ) : ℕ :=
  let t := (b + q - a % q) % q * invMod q (Q % q) % q
  a + Q * t

/-- Rational reconstruction of `x mod Q`: `n / d` with `|n|, d ≤ √(Q/2)`. -/
def ratRecon (x Q : ℕ) : Option ℚ := Id.run do
  let bound := Nat.sqrt (Q / 2)
  let mut r0 : ℤ := Q
  let mut r1 : ℤ := x % Q
  let mut t0 : ℤ := 0
  let mut t1 : ℤ := 1
  let mut fuel := 4 * Nat.log2 Q + 8
  while fuel > 0 && r1 > bound do
    fuel := fuel - 1
    let qq := r0 / r1
    (r0, r1) := (r1, r0 - qq * r1)
    (t0, t1) := (t1, t0 - qq * t1)
  if t1 == 0 || t1.natAbs > bound || r1 > bound || Int.gcd r1 t1 != 1 then return none
  return some ((r1 * t1.sign : ℤ) / (t1.natAbs : ℚ))

/-- **The proposed relation** over `ℚ[θ]/(M)`: coefficients for all columns, or `none`. -/
def kerNF (M : CPoly ℚ) [Fact (Irreducible (CPoly.toPoly M))] (cols : List (CPoly (NFC.NF M))) : Option (List (NFC.NF M)) := Id.run do
  let d := M.length - 1
  if d == 0 || cols.isEmpty then return none
  let colsQ : Array (Array (CPoly ℚ)) :=
    cols.toArray.map fun v ↦ v.toArray.map fun x ↦ x.1
  let L := colsQ.foldl (fun m v ↦ max m v.size) 0
  let mut acc : Option (ℕ × ℕ × Array ℕ) := none   -- (f, Q, residues)
  let mut prev : Option (Array ℚ) := none
  for q in bigPs.take 32 do
    -- the ring modulo q
    let some mq := (M.map (ratMod q)).toArray.mapM id | continue
    let lq := mq.back!
    if lq == 0 then continue
    let il := invMod q lq
    let R : Ring := ⟨q, d, mq.map (· * il % q)⟩
    let colAt : ℕ → Option (Array (Array ℕ)) := fun j ↦ Id.run do
      let v := colsQ[j]!
      let mut out : Array (Array ℕ) := #[]
      for i in [0:L] do
        let x := v.getD i []
        let some xs := (x.map (ratMod q)).toArray.mapM id | return none
        out := out.push (R.red xs)
      return some out
    let some (f, w) := relMod R colsQ.size colAt
      | if acc.isNone then return none else continue
    let flat : Array ℕ := w.foldl (fun a e ↦ a ++ e) #[]
    match acc with
    | none => acc := some (f, q, flat)
    | some (f0, Q, res) =>
      if f < f0 then continue
      if f > f0 then
        acc := some (f, q, flat); prev := none; continue
      let res' := (res.zip flat).map fun (a, b) ↦ crt Q a q b
      let Q' := Q * q
      acc := some (f, Q', res')
      let some rs := res'.mapM (ratRecon · Q')
        | prev := none; continue
      if prev == some rs then
        let cs := (List.range cols.length).map fun j ↦
          if j ≤ f then NFC.mk M ((List.range d).map fun k ↦ rs[j * d + k]!) else NFC.mk M []
        return some cs
      prev := some rs
  return none

end Sup.KerNF
