import RischTragerBronstein.Mixed.PellDCheck

/-!
# Fast arithmetic in `ℚ(x)` for the search of the Manin certificate (untrusted)

The search `PellManin.pellDSearch` is generic in the codes. On the codes of the tower
(`LC 0`, normalized through the computable field) one field operation costs 50 to 300 µs, and
the search had to be cut by a small cap on the size of its codes. Here:

* `PellManin.Fast.FR`: a rational function as a pair of dense integer polynomials
  (`Array Int`), coprime in `ℤ[x]`, the denominator with a positive leading coefficient; the
  operations `PellManin.Fast.ops : COps FR` keep this form (gcd in `ℤ[x]` by a primitive
  remainder sequence, after a test of coprimality modulo the prime `2³¹ − 1`);
* `PellManin.Fast.szFR`: the size (bits of the coefficients), for the cap of the search;
* `PellManin.Fast.sclFR`: the factor that makes a vector a primitive vector of polynomials;
* `PellManin.Fast.ofQ`, `toQ`: from and to pairs of lists of rational coefficients.

Nothing here is proved and nothing needs to be: the certificate found with these operations is
translated back to the codes of the tower and checked there by `PellManin.pellDChk`
(`pellDChk_sound`).
-/

namespace PellManin.Fast

/-- A dense integer polynomial, constant coefficient first, no trailing zero. -/
abbrev IP := Array Int

def trimAux (p : IP) : ℕ → IP
  | 0 => #[]
  | k + 1 => if p[k]! == 0 then trimAux p k else p.extract 0 (k + 1)

/-- Remove the trailing zeros. -/
def trim (p : IP) : IP := if p.size > 0 && p[p.size - 1]! != 0 then p else trimAux p p.size

def add (p q : IP) : IP :=
  trim ((Array.range (max p.size q.size)).map fun i ↦ p.getD i 0 + q.getD i 0)

def neg (p : IP) : IP := p.map fun c ↦ -c

def sub (p q : IP) : IP :=
  trim ((Array.range (max p.size q.size)).map fun i ↦ p.getD i 0 - q.getD i 0)

def smul (c : Int) (p : IP) : IP := if c == 0 then #[] else p.map fun a ↦ c * a

def mul (p q : IP) : IP :=
  if p.size == 0 || q.size == 0 then #[] else Id.run do
    let mut r : Array Int := Array.replicate (p.size + q.size - 1) 0
    for i in [0:p.size] do
      let a := p[i]!
      if a != 0 then
        for j in [0:q.size] do
          r := r.modify (i + j) fun v ↦ v + a * q[j]!
    return r

def deriv (p : IP) : IP :=
  (Array.range (p.size - 1)).map fun i ↦ ((i + 1 : ℕ) : Int) * p[i + 1]!

/-- The gcd of the coefficients. -/
def content (p : IP) : ℕ := p.foldl (fun g c ↦ Nat.gcd g c.natAbs) 0

/-- Exact division by an integer. -/
def divInt (p : IP) (c : Int) : IP := if c == 1 then p else p.map fun a ↦ a / c

def lead (p : IP) : Int := p.getD (p.size - 1) 0

def pp (p : IP) : IP := divInt p (content p)

/-- One step of the pseudo-division of `a` by `b` (`b ≠ 0`, `deg b ≤ deg a`). -/
def premStep (a b : IP) : IP :=
  let la := lead a
  let lb := lead b
  let g : Int := Int.gcd la lb
  let ca := lb / g
  let cb := la / g
  let k := a.size - b.size
  trim ((Array.range (a.size - 1)).map fun i ↦
    ca * a[i]! - (if i < k then 0 else cb * b[i - k]!))

/-- A pseudo-remainder of `a` by `b ≠ 0`. -/
def prem (a b : IP) : IP :=
  (List.range (a.size + 1 - b.size)).foldl
    (fun a _ ↦ if a.size < b.size then a else premStep a b) a

def gcdLoop : ℕ → IP → IP → IP
  | 0, a, _ => a
  | f + 1, a, b => if b.size == 0 then a else gcdLoop f b (pp (prem a b))

/-- The primitive gcd of two non-zero primitive polynomials, leading coefficient positive. -/
def gcdPrim (a b : IP) : IP :=
  let g := if a.size < b.size then gcdLoop (a.size + 2) b a else gcdLoop (b.size + 2) a b
  if lead g < 0 then neg g else g

/-! ### Coprimality modulo a prime -/

def P : UInt64 := 2147483647

def toMod (p : IP) : Array UInt64 := p.map fun c ↦ (c % 2147483647).toNat.toUInt64

def trimMAux (p : Array UInt64) : ℕ → Array UInt64
  | 0 => #[]
  | k + 1 => if p[k]! == 0 then trimMAux p k else p.extract 0 (k + 1)

def trimM (p : Array UInt64) : Array UInt64 :=
  if p.size > 0 && p[p.size - 1]! != 0 then p else trimMAux p p.size

def invMod (a : UInt64) : UInt64 := Id.run do
  let mut r : UInt64 := 1
  let mut b := a
  let mut e : UInt64 := P - 2
  for _ in [0:31] do
    if e % 2 == 1 then r := r * b % P
    b := b * b % P
    e := e / 2
  return r

/-- The remainder of `a` by `b ≠ 0` modulo `P`. -/
def remMod (a b : Array UInt64) : Array UInt64 := Id.run do
  let db := b.size - 1
  let li := invMod b[db]!
  let n := a.size
  let mut a := a
  for s in [0:n - db] do
    let i := n - 1 - s
    let c := a[i]! * li % P
    if c != 0 then
      for j in [0:b.size] do
        a := a.modify (i - db + j) fun v ↦ (v + (P - c) * b[j]!) % P
  return trimM (a.extract 0 db)

def gcdSizeMod : ℕ → Array UInt64 → Array UInt64 → ℕ
  | 0, a, _ => a.size
  | f + 1, a, b => if b.size == 0 then a.size else gcdSizeMod f b (remMod a b)

/-- A sufficient test: the two non-zero polynomials have no common factor of positive degree. -/
def coprimeQuick (a b : IP) : Bool :=
  let am := trimM (toMod a)
  let bm := trimM (toMod b)
  am.size == a.size && bm.size == b.size && gcdSizeMod (a.size + b.size + 2) am bm == 1

/-- The gcd in `ℤ[x]` of two non-zero polynomials, leading coefficient positive. -/
def gcdIP (a b : IP) : IP :=
  let ca := content a
  let cb := content b
  let c : Int := Nat.gcd ca cb
  if a.size == 1 || b.size == 1 || coprimeQuick a b then #[c]
  else smul c (gcdPrim (divInt a ca) (divInt b cb))

/-- Exact division of `a` by `b ≠ 0`. -/
def divExact (a b : IP) : IP :=
  if b.size == 1 then divInt a b[0]! else if a.size < b.size then #[] else Id.run do
    let db := b.size - 1
    let lb := b[db]!
    let n := a.size
    let mut a := a
    let mut q : Array Int := Array.replicate (n - db) 0
    for s in [0:n - db] do
      let i := n - 1 - s
      let c := a[i]! / lb
      q := q.set! (i - db) c
      if c != 0 then
        for j in [0:b.size] do
          a := a.modify (i - db + j) fun v ↦ v - c * b[j]!
    return trim q

/-! ### Rational functions -/

/-- A rational function in lowest terms over `ℤ[x]`, the denominator with a positive leading
coefficient; zero is `(#[], #[1])`. -/
abbrev FR := IP × IP

def zero : FR := (#[], #[1])

def isOne (p : IP) : Bool := p.size == 1 && p[0]! == 1

def sgn (n d : IP) : FR := if lead d < 0 then (neg n, neg d) else (n, d)

/-- The reduced form of `n / d`, `d ≠ 0`. -/
def mk (n d : IP) : FR :=
  if n.size == 0 then zero else
  let g := gcdIP n d
  if isOne g then sgn n d else sgn (divExact n g) (divExact d g)

def fmul (p q : FR) : FR :=
  if p.1.size == 0 || q.1.size == 0 then zero else
  let g1 := gcdIP p.1 q.2
  let g2 := gcdIP q.1 p.2
  let a := if isOne g1 then p.1 else divExact p.1 g1
  let d := if isOne g1 then q.2 else divExact q.2 g1
  let c := if isOne g2 then q.1 else divExact q.1 g2
  let b := if isOne g2 then p.2 else divExact p.2 g2
  (mul a c, mul b d)

def fadd (p q : FR) : FR :=
  if p.1.size == 0 then q else if q.1.size == 0 then p else
  if p.2 == q.2 then mk (add p.1 q.1) p.2 else
  let g := gcdIP p.2 q.2
  if isOne g then
    let t := add (mul p.1 q.2) (mul q.1 p.2)
    if t.size == 0 then zero else (t, mul p.2 q.2)
  else
    let b' := divExact p.2 g
    let d' := divExact q.2 g
    let t := add (mul p.1 d') (mul q.1 b')
    if t.size == 0 then zero else
    let g2 := gcdIP t g
    if isOne g2 then (t, mul b' q.2)
    else (divExact t g2, mul (mul b' d') (divExact g g2))

def fneg (p : FR) : FR := (neg p.1, p.2)

def finv (p : FR) : FR := if p.1.size == 0 then zero else sgn p.2 p.1

def fderiv (p : FR) : FR :=
  if p.2.size == 1 then mk (deriv p.1) p.2
  else mk (sub (mul (deriv p.1) p.2) (mul p.1 (deriv p.2))) (mul p.2 p.2)

/-- The operations of `ℚ(x)` with `d/dx` on reduced fractions. -/
def ops : COps FR where
  zero := zero
  one := (#[1], #[1])
  add := fadd
  neg := fneg
  mul := fmul
  inv := finv
  deriv := fderiv
  isZero := fun p ↦ p.1.size == 0
  natCast := fun k ↦ if k == 0 then zero else (#[(k : Int)], #[1])

/-- The size: the bits of the coefficients. -/
def szFR (p : FR) : ℕ :=
  p.1.foldl (fun s c ↦ s + c.natAbs.log2 + 1) 0 + p.2.foldl (fun s c ↦ s + c.natAbs.log2 + 1) 0

/-- The factor `lcm(denominators) / gcd(numerators)` of a vector: its product with the vector
is a primitive vector of integer polynomials (`1` for the zero vector). -/
def sclFR (v : List FR) : FR :=
  let L := v.foldl (fun (L : IP) p ↦
    let g := gcdIP L p.2
    if isOne g then mul L p.2 else mul L (divExact p.2 g)) #[1]
  let G := v.foldl (fun (G : IP) p ↦
    if p.1.size == 0 then G else if G.size == 0 then p.1 else gcdIP G p.1) #[]
  if G.size == 0 then (#[1], #[1]) else mk L G

/-- From the coefficients of a numerator and a denominator. -/
def ofQ (n d : List ℚ) : Option FR :=
  let L := fun (l : List ℚ) ↦ l.foldl (fun a c ↦ Nat.lcm a c.den) 1
  let toI := fun (l : List ℚ) (m : ℕ) ↦ trim (l.toArray.map fun c ↦ c.num * ((m / c.den : ℕ) : Int))
  let ni := toI n (L n)
  let di := toI d (L d)
  if di.size == 0 then none else some (mk (smul (L d : ℕ) ni) (smul (L n : ℕ) di))

def toQ (p : FR) : List ℚ × List ℚ :=
  (p.1.toList.map fun c ↦ (c : ℚ), p.2.toList.map fun c ↦ (c : ℚ))

end PellManin.Fast
