import Mathlib.Data.Rat.Defs

/-!
# (a272) Interval arithmetic for the refusal gate of the command-line tool (untrusted)

Binary floating-point numbers `m · 2^e` with integer mantissa and exponent (`F`), intervals with
outward rounding (`I`), complex rectangles (`C`), and enclosures of `exp`, `log`, `sin`, `cos`,
`atan` and the `n`-th roots (Taylor series with remainder bounds, argument reduction). An
expression `IE` in `x` (and the curve variable `y`) is evaluated at a rational point, with a
choice of the determination of each root, logarithm and arctangent (`IE.ev`).

Use: `gate` asks, for every denominator, every argument of a logarithm and every `1 + a²` of an
arctangent, that its value is **separated from zero** at the sample points, for every
determination of its radicals (and neighbouring determinations of its logarithms and
arctangents), at every root `y` of the curve. A value that cannot be separated from zero at the
highest precision, or too few points where everything evaluates, is a refusal. Nothing here is
proved in Lean and nothing needs to be: the gate only refuses, and a refusal claims nothing.
-/

namespace RTB.Ival

/-! ### Floats -/

/-- `m · 2^e`. -/
structure F where
  m : ℤ
  e : ℤ
  deriving Inhabited, Repr

namespace F

def zero : F := ⟨0, 0⟩
def ofInt (z : ℤ) : F := ⟨z, 0⟩
def pow2 (k : ℤ) : F := ⟨1, k⟩

/-- `m · 2^k`. -/
def shl (m : ℤ) (k : ℕ) : ℤ := m * ((1 <<< k : ℕ) : ℤ)
/-- `⌊m / 2^k⌋`. -/
def shrF (m : ℤ) (k : ℕ) : ℤ := Int.fdiv m ((1 <<< k : ℕ) : ℤ)
/-- `⌈m / 2^k⌉`. -/
def shrC (m : ℤ) (k : ℕ) : ℤ := -(Int.fdiv (-m) ((1 <<< k : ℕ) : ℤ))

/-- The position of the leading bit: `2^msb ≤ |a| < 2^(msb+1)` (`a ≠ 0`). -/
def msb (a : F) : ℤ := a.e + (a.m.natAbs.log2 : ℤ)

/-- Rounded to at most `p + 1` bits, upwards or downwards. -/
def rnd (p : ℕ) (up : Bool) (a : F) : F :=
  let l := a.m.natAbs.log2
  if l ≤ p then a
  else
    let s := l - p
    ⟨if up then shrC a.m s else shrF a.m s, a.e + (s : ℤ)⟩

def neg (a : F) : F := ⟨-a.m, a.e⟩
/-- The exact product. -/
def mulE (a b : F) : F := ⟨a.m * b.m, a.e + b.e⟩
/-- Multiplication by `2^k`, exact. -/
def scale (a : F) (k : ℤ) : F := if a.m == 0 then a else ⟨a.m, a.e + k⟩

/-- Exact comparison. -/
def cmp (a b : F) : Ordering :=
  let sa := a.m.sign
  let sb := b.m.sign
  if sa != sb then compare sa sb
  else if sa == 0 then .eq
  else
    let ma := a.msb
    let mb := b.msb
    if ma != mb then (if (decide (ma < mb)) == (decide (sa > 0)) then .lt else .gt)
    else if a.e ≥ b.e then compare (shl a.m (a.e - b.e).toNat) b.m
    else compare a.m (shl b.m (b.e - a.e).toNat)

def le (a b : F) : Bool := cmp a b != .gt
def lt (a b : F) : Bool := cmp a b == .lt
def min (a b : F) : F := if le a b then a else b
def max (a b : F) : F := if le a b then b else a

/-- The sum, rounded. -/
def add (p : ℕ) (up : Bool) (a b : F) : F :=
  if a.m == 0 then rnd p up b
  else if b.m == 0 then rnd p up a
  else
    let (a, b) := if a.msb ≥ b.msb then (a, b) else (b, a)
    if a.msb - b.msb > (p : ℤ) + 4 then
      -- `b` is below one unit of the last place of `a` written with `p + 3` bits
      let a := rnd (p + 2) up a
      let l := a.m.natAbs.log2
      let a : F := if l ≥ p + 2 then a else ⟨shl a.m (p + 2 - l), a.e - ((p + 2 - l : ℕ) : ℤ)⟩
      let m : ℤ := if up then (if b.m > 0 then a.m + 1 else a.m)
        else (if b.m < 0 then a.m - 1 else a.m)
      rnd p up ⟨m, a.e⟩
    else if a.e ≥ b.e then rnd p up ⟨shl a.m (a.e - b.e).toNat + b.m, b.e⟩
    else rnd p up ⟨a.m + shl b.m (b.e - a.e).toNat, a.e⟩

/-- `1/a`, rounded (`a ≠ 0`). -/
def recip (p : ℕ) (up : Bool) (a : F) : F :=
  let l := a.m.natAbs.log2
  let k := p + l + 2
  let num : ℤ := ((1 <<< k : ℕ) : ℤ)
  ⟨if up then -(Int.fdiv (-num) a.m) else Int.fdiv num a.m, -a.e - (k : ℤ)⟩

/-- A rational number, rounded. -/
def ofRat (p : ℕ) (up : Bool) (q : ℚ) : F :=
  if q.den == 1 then rnd p up ⟨q.num, 0⟩
  else
    let l1 : ℤ := q.num.natAbs.log2
    let l2 : ℤ := q.den.log2
    let k : ℤ := (p : ℤ) + 2 + l2 - l1
    if k ≥ 0 then
      let n := shl q.num k.toNat
      ⟨if up then -(Int.fdiv (-n) q.den) else Int.fdiv n q.den, -k⟩
    else
      let d : ℤ := shl q.den (-k).toNat
      ⟨if up then -(Int.fdiv (-q.num) d) else Int.fdiv q.num d, -k⟩

/-- `⌊N^(1/n)⌋` (`n ≥ 1`). -/
def iroot (n N : ℕ) : ℕ :=
  if N == 0 then 0
  else if n ≤ 1 then N
  else Id.run do
    let mut x : ℕ := 1 <<< (N.log2 / n + 1)
    for _ in [0:N.log2 + 64] do
      let y := ((n - 1) * x + N / x ^ (n - 1)) / n
      if y < x then x := y else break
    return x

/-- The `n`-th root of `a > 0`, rounded (`n ≥ 1`). -/
def root (p n : ℕ) (up : Bool) (a : F) : F :=
  let l := a.m.natAbs.log2
  let t0 : ℕ := n * (p + 2) - l
  let r : ℤ := (a.e - (t0 : ℤ)) % (n : ℤ)
  let t : ℕ := t0 + r.toNat
  let N : ℕ := a.m.natAbs <<< t
  let s := iroot n N
  let s := if up && s ^ n != N then s + 1 else s
  ⟨(s : ℤ), (a.e - (t : ℤ)) / (n : ℤ)⟩

end F

/-! ### Intervals -/

/-- `[lo, hi]`. -/
structure I where
  lo : F
  hi : F
  deriving Inhabited, Repr

namespace I

def pt (a : F) : I := ⟨a, a⟩
def zero : I := pt F.zero
def one : I := pt (F.ofInt 1)
def ofInt (z : ℤ) : I := pt (F.ofInt z)
def ofRat (p : ℕ) (q : ℚ) : I := ⟨F.ofRat p false q, F.ofRat p true q⟩
/-- Exactly zero. -/
def isZ (a : I) : Bool := a.lo.m == 0 && a.hi.m == 0
/-- Contains zero. -/
def has0 (a : I) : Bool := decide (a.lo.m ≤ 0) && decide (0 ≤ a.hi.m)
def isPos (a : I) : Bool := decide (a.lo.m > 0)
def isNeg (a : I) : Bool := decide (a.hi.m < 0)
def neg (a : I) : I := ⟨a.hi.neg, a.lo.neg⟩
def add (p : ℕ) (a b : I) : I := ⟨F.add p false a.lo b.lo, F.add p true a.hi b.hi⟩
def sub (p : ℕ) (a b : I) : I := add p a (neg b)
def mul (p : ℕ) (a b : I) : I :=
  if a.isZ || b.isZ then zero
  else
    let c1 := F.mulE a.lo b.lo
    let c2 := F.mulE a.lo b.hi
    let c3 := F.mulE a.hi b.lo
    let c4 := F.mulE a.hi b.hi
    ⟨F.rnd p false (F.min (F.min c1 c2) (F.min c3 c4)),
      F.rnd p true (F.max (F.max c1 c2) (F.max c3 c4))⟩
def sq (p : ℕ) (a : I) : I :=
  let l := F.mulE a.lo a.lo
  let h := F.mulE a.hi a.hi
  if a.has0 then ⟨F.zero, F.rnd p true (F.max l h)⟩
  else ⟨F.rnd p false (F.min l h), F.rnd p true (F.max l h)⟩
/-- `1/a` (`a` without zero). -/
def inv (p : ℕ) (a : I) : I := ⟨F.recip p false a.hi, F.recip p true a.lo⟩
def scale (a : I) (k : ℤ) : I := ⟨a.lo.scale k, a.hi.scale k⟩
/-- An upper bound of `|a|`. -/
def absHi (a : I) : F := F.max a.lo.neg a.hi
/-- Widened by `r ≥ 0`. -/
def widen (p : ℕ) (a : I) (r : F) : I := ⟨F.add p false a.lo r.neg, F.add p true a.hi r⟩
def hull (a b : I) : I := ⟨F.min a.lo b.lo, F.max a.hi b.hi⟩
def mulInt (p : ℕ) (a : I) (z : ℤ) : I := mul p a (ofInt z)
/-- The midpoint, as a point. -/
def mid (a : I) : I :=
  if a.lo.m == a.hi.m && a.lo.e == a.hi.e then a
  else
    -- exact sum of the two ends, halved
    let s : F := if a.lo.m == 0 then a.hi else if a.hi.m == 0 then a.lo
      else if a.lo.e ≥ a.hi.e then ⟨F.shl a.lo.m (a.lo.e - a.hi.e).toNat + a.hi.m, a.hi.e⟩
      else ⟨a.lo.m + F.shl a.hi.m (a.hi.e - a.lo.e).toNat, a.lo.e⟩
    pt (s.scale (-1))

/-- The number of terms `N` with `2^N (N+1)! ≥ 2^(q+1)`. -/
def expTerms (q : ℕ) : ℕ := Id.run do
  let mut bits : ℕ := 0
  let mut n : ℕ := 0
  for k in [1:q + 3] do
    if bits ≥ q + 1 then break
    n := k
    bits := bits + 1 + (k + 1).log2
  return n

/-- `exp a`; `none` for arguments beyond `2^40` in absolute value. -/
def exp (p : ℕ) (a : I) : Option I :=
  if a.isZ then some one
  else
    let M := a.absHi
    if M.msb > 40 then none
    else
      let m : ℕ := (M.msb + 2).toNat
      let q := p + 2 * m + 12
      let r := a.scale (-(m : ℤ))
      let N := expTerms q
      let s : I := Id.run do
        let mut t : I := one
        let mut s : I := one
        for k in [1:N + 1] do
          t := mul q (mul q t r) (ofRat q (1 / (k : ℚ)))
          s := add q s t
        return s
      let s := widen q s (F.pow2 (-(q : ℤ)))
      some (Id.run do
        let mut s := s
        for _ in [0:m] do
          s := sq q s
        return s)

/-- `(sin a, cos a)`; `none` for arguments beyond `2^40` in absolute value. -/
def sinCos (p : ℕ) (a : I) : Option (I × I) :=
  if a.isZ then some (zero, one)
  else
    let M := a.absHi
    if M.msb > 40 then none
    else
      let m : ℕ := (M.msb + 2).toNat
      let q := p + 2 * m + 12
      let r := a.scale (-(m : ℤ))
      let N := expTerms q
      let (s, c) : I × I := Id.run do
        let mut t : I := one
        let mut s : I := zero
        let mut c : I := one
        for k in [1:N + 1] do
          t := mul q (mul q t r) (ofRat q (1 / (k : ℚ)))
          let u := if (k / 2) % 2 == 1 then neg t else t
          if k % 2 == 1 then s := add q s u else c := add q c u
        return (s, c)
      let ρ := F.pow2 (-(q : ℤ))
      let s := widen q s ρ
      let c := widen q c ρ
      let (s, c) : I × I := Id.run do
        let mut s := s
        let mut c := c
        for _ in [0:m] do
          let s' := (mul q s c).scale 1
          let c' := sub q (sq q c) (sq q s)
          s := s'
          c := c'
        return (s, c)
      let clamp (v : I) : I :=
        ⟨F.max v.lo (F.ofInt (-1)), F.min v.hi (F.ofInt 1)⟩
      some (clamp s, clamp c)

/-- The `n`-th root of `a ≥ 0`. -/
def root (p n : ℕ) (a : I) : I :=
  ⟨if a.lo.m ≤ 0 then F.zero else F.root p n false a.lo,
    if a.hi.m ≤ 0 then F.zero else F.root p n true a.hi⟩

/-- `2 atanh z = 2 ∑ z^(2j+1)/(2j+1)` for `|z| ≤ 1/5`. -/
def atanh2 (q : ℕ) (z : I) : I := Id.run do
  let z2 := sq q z
  let mut t : I := z
  let mut s : I := z
  for j in [1:q / 4 + 3] do
    t := mul q t z2
    s := add q s (mul q t (ofRat q (1 / ((2 * j + 1 : ℕ) : ℚ))))
  return (widen q s (F.pow2 (-(q : ℤ)))).scale 1

/-- `log 2`. -/
def ln2 (q : ℕ) : I :=
  -- log(3/2) + log(4/3): z = 1/5, 1/7
  add q (atanh2 q (ofRat q (1 / 5))) (atanh2 q (ofRat q (1 / 7)))

/-- `log a` for a point `a > 0`. -/
def logF (p : ℕ) (a : F) : I :=
  let q := p + 16 + a.msb.natAbs.log2
  -- `a = 2^k w`, `w` in `[3/4, 3/2)`
  let k0 := a.msb
  let w0 : F := ⟨a.m, a.e - k0⟩
  let big := F.le ⟨3, -1⟩ w0
  let k := if big then k0 + 1 else k0
  let w : F := if big then w0.scale (-1) else w0
  let wI := pt w
  let z := mul q (sub q wI one) (inv q (add q wI one))
  let s := atanh2 q z
  if k == 0 then s else add q (mulInt q (ln2 q) k) s

/-- `log a` (`a > 0`). -/
def log (p : ℕ) (a : I) : I := ⟨(logF p a.lo).lo, (logF p a.hi).hi⟩

/-- `atan z` for an interval `0 ≤ z ≤ 1`. -/
def atanSmall (q : ℕ) (z : I) : I := Id.run do
  -- two halvings: `atan z = 2 atan(z/(1 + √(1 + z²)))`
  let half (z : I) : I := mul q z (inv q (add q one (root q 2 (add q one (sq q z)))))
  let w := half (half z)
  let w2 := sq q w
  let mut t : I := w
  let mut s : I := w
  for j in [1:q / 4 + 3] do
    t := mul q t w2
    let u := mul q t (ofRat q (1 / ((2 * j + 1 : ℕ) : ℚ)))
    s := if j % 2 == 1 then sub q s u else add q s u
  return (widen q s (F.pow2 (-(q : ℤ)))).scale 2

/-- `π`. -/
def pi (p : ℕ) : I := (atanSmall (p + 8) one).scale 2

/-- `atan a` for a point. -/
def atanF (p : ℕ) (a : F) : I :=
  let q := p + 8
  if a.m == 0 then zero
  else
    let pos : F := if a.m < 0 then a.neg else a
    let r : I :=
      if F.le pos (F.ofInt 1) then atanSmall q (pt pos)
      else sub q ((pi q).scale (-1)) (atanSmall q (inv q (pt pos)))
    if a.m < 0 then neg r else r

/-- `atan a`. -/
def atan (p : ℕ) (a : I) : I := ⟨(atanF p a.lo).lo, (atanF p a.hi).hi⟩

end I

/-! ### Complex rectangles -/

structure C where
  re : I
  im : I
  deriving Inhabited, Repr

/-- Why a value is missing: a division by (or a logarithm of) a value that contains zero, or a
value out of reach (overflow). -/
inductive Err where
  | zero
  | bad
  deriving Inhabited, BEq, Repr

namespace C

def ofRat (p : ℕ) (q : ℚ) : C := ⟨I.ofRat p q, I.zero⟩
def ofInt (z : ℤ) : C := ⟨I.ofInt z, I.zero⟩
def isReal (z : C) : Bool := z.im.isZ
def has0 (z : C) : Bool := z.re.has0 && z.im.has0
def isZ (z : C) : Bool := z.re.isZ && z.im.isZ
def add (p : ℕ) (a b : C) : C := ⟨I.add p a.re b.re, I.add p a.im b.im⟩
def neg (a : C) : C := ⟨a.re.neg, a.im.neg⟩
def sub (p : ℕ) (a b : C) : C := add p a (neg b)
def mul (p : ℕ) (a b : C) : C :=
  if a.isReal && b.isReal then ⟨I.mul p a.re b.re, I.zero⟩
  else ⟨I.sub p (I.mul p a.re b.re) (I.mul p a.im b.im),
    I.add p (I.mul p a.re b.im) (I.mul p a.im b.re)⟩
def abs2 (p : ℕ) (a : C) : I := I.add p (I.sq p a.re) (I.sq p a.im)
def mid (a : C) : C := ⟨a.re.mid, a.im.mid⟩

def inv (p : ℕ) (a : C) : Except Err C :=
  if a.has0 then .error .zero
  else if a.isReal then .ok ⟨I.inv p a.re, I.zero⟩
  else
    let d := abs2 p a
    if !d.isPos then .error .zero
    else
      let di := I.inv p d
      .ok ⟨I.mul p a.re di, I.mul p a.im.neg di⟩

def exp (p : ℕ) (a : C) : Except Err C :=
  match I.exp p a.re with
  | none => .error .bad
  | some e =>
    if a.isReal then .ok ⟨e, I.zero⟩
    else
      match I.sinCos p a.im with
      | none => .error .bad
      | some (s, c) => .ok ⟨I.mul p e c, I.mul p e s⟩

/-- The principal argument of a rectangle without zero (an enclosure; `[−π, π]` across the cut). -/
def arg (p : ℕ) (a : C) : I :=
  if a.isReal then (if a.re.isPos then I.zero else I.pi p)
  else if a.re.isPos then I.atan p (I.mul p a.im (I.inv p a.re))
  else if a.im.isPos then
    I.sub p ((I.pi p).scale (-1)) (I.atan p (I.mul p a.re (I.inv p a.im)))
  else if a.im.isNeg then
    I.sub p ((I.pi p).scale (-1)).neg (I.atan p (I.mul p a.re (I.inv p a.im)))
  else let π := I.pi p; ⟨π.hi.neg, π.hi⟩

/-- `log a + 2πi k`. -/
def log (p : ℕ) (a : C) (k : ℤ) : Except Err C :=
  if a.has0 then .error .zero
  else
    let d := abs2 p a
    if !d.isPos then .error .zero
    else
      let lr : I := if a.isReal then I.log p (if a.re.isPos then a.re else a.re.neg)
        else (I.log p d).scale (-1)
      let th := arg p a
      let th := if k == 0 then th else I.add p th (I.mulInt p (I.pi p) (2 * k))
      .ok ⟨lr, th⟩

/-- A logarithm of a rectangle across the negative real axis (`re < 0`, `0 ∈ im`), continued
across the cut: the argument is `π + atan(im/re)`, an interval around `π`. For the part of the
rectangle below the axis this is the principal logarithm plus `2πi`: `root` uses it, where every
determination `ζₙᵏ` is tested, so that the set of the values tested is the same (the principal
enclosure `[−π, π]` of `arg` makes the box of a root contain `0`: a product `ζ³ʲ·ζ³ᵏ·r` that is
real and negative, computed with inexact `ζ`, was "not separated from zero"). -/
def logCut (p : ℕ) (a : C) : Except Err C :=
  let d := abs2 p a
  if !d.isPos || !a.re.isNeg then .error .zero
  else .ok ⟨(I.log p d).scale (-1),
    I.add p (I.pi p) (I.atan p (I.mul p a.im (I.inv p a.re)))⟩

/-- `exp(2πi k/n)`. -/
def zeta (p n : ℕ) (k : ℕ) : Except Err C :=
  let k := k % n
  if k == 0 then .ok (ofInt 1)
  else if 2 * k == n then .ok (ofInt (-1))
  else if 4 * k == n then .ok ⟨I.zero, I.one⟩
  else if 4 * k == 3 * n then .ok ⟨I.zero, I.ofInt (-1)⟩
  else
    let th := I.mul p (I.pi p) (I.ofRat p (2 * (k : ℚ) / (n : ℚ)))
    match I.sinCos p th with
    | none => .error .bad
    | some (s, c) => .ok ⟨c, s⟩

/-- An exact `n`-th root of a non-negative rational number given as a float, if there is one. -/
def exactRoot (n : ℕ) (a : F) : Option F :=
  if a.m ≤ 0 then (if a.m == 0 then some F.zero else none)
  else
    -- make the exponent a multiple of `n`
    let r : ℤ := a.e % (n : ℤ)
    let N : ℕ := a.m.natAbs <<< r.toNat
    let s := F.iroot n N
    if s ^ n == N then some ⟨(s : ℤ), (a.e - r) / (n : ℤ)⟩ else none

/-- The `n`-th root, determination `k` (`k = 0`: the positive root of a positive number, the
real root of a negative number for odd `n`, `i √|a|` for `n = 2`, the principal root otherwise);
a rectangle around zero when the argument contains zero. -/
def root (p n : ℕ) (a : C) (k : ℕ) : Except Err C := do
  if n == 0 then throw .bad
  let ζ ← zeta p n k
  let base : C ←
    if a.isZ then pure a
    else if a.has0 then
      let M := (I.root p (2 * n) (abs2 p a)).hi
      pure ⟨⟨M.neg, M⟩, ⟨M.neg, M⟩⟩
    else if a.isReal && a.re.isPos then
      (if a.re.lo.m == a.re.hi.m && a.re.lo.e == a.re.hi.e then
        match exactRoot n a.re.lo with
        | some r => pure ⟨I.pt r, I.zero⟩
        | none => pure ⟨I.root p n a.re, I.zero⟩
      else pure ⟨I.root p n a.re, I.zero⟩)
    else if a.isReal && a.re.isNeg && n % 2 == 1 then
      let b := a.re.neg
      (if b.lo.m == b.hi.m && b.lo.e == b.hi.e then
        match exactRoot n b.lo with
        | some r => pure ⟨(I.pt r).neg, I.zero⟩
        | none => pure ⟨(I.root p n b).neg, I.zero⟩
      else pure ⟨(I.root p n b).neg, I.zero⟩)
    else if a.isReal && a.re.isNeg && n == 2 then
      let b := a.re.neg
      (if b.lo.m == b.hi.m && b.lo.e == b.hi.e then
        match exactRoot 2 b.lo with
        | some r => pure ⟨I.zero, I.pt r⟩
        | none => pure ⟨I.zero, I.root p 2 b⟩
      else pure ⟨I.zero, I.root p 2 b⟩)
    else
      let l ← (if a.re.isNeg && a.im.has0 then logCut p a else log p a 0)
      let ninv := I.ofRat p (1 / (n : ℚ))
      exp p ⟨I.mul p l.re ninv, I.mul p l.im ninv⟩
  pure (if k % n == 0 then base else mul p base ζ)

def sinCos (p : ℕ) (a : C) : Except Err (C × C) :=
  match I.sinCos p a.re with
  | none => .error .bad
  | some (s, c) =>
    if a.isReal then .ok (⟨s, I.zero⟩, ⟨c, I.zero⟩)
    else
      match I.exp p a.im with
      | none => .error .bad
      | some ep =>
        let en := I.inv p ep
        let ch := (I.add p ep en).scale (-1)
        let sh := (I.sub p ep en).scale (-1)
        .ok (⟨I.mul p s ch, I.mul p c sh⟩, ⟨I.mul p c ch, (I.mul p s sh).neg⟩)

/-- `atan a + k π`. -/
def atan (p : ℕ) (a : C) (k : ℤ) : Except Err C := do
  let shift (v : C) : C :=
    if k == 0 then v else ⟨I.add p v.re (I.mulInt p (I.pi p) k), v.im⟩
  if a.isReal then pure (shift ⟨I.atan p a.re, I.zero⟩)
  else
    -- `(i/2) (log(1 − i a) − log(1 + i a))`
    let u : C := ⟨I.add p I.one a.im, a.re.neg⟩
    let v : C := ⟨I.sub p I.one a.im, a.re⟩
    let lu ← log p u 0
    let lv ← log p v 0
    let d := sub p lu lv
    pure (shift ⟨(d.im.neg).scale (-1), d.re.scale (-1)⟩)

end C

/-! ### Expressions -/

/-- Expressions in `x` and the curve variable `y`. -/
inductive IE where
  | x
  | y
  | num (q : ℚ)
  | add (a b : IE)
  | mul (a b : IE)
  | neg (a : IE)
  | inv (a : IE)
  | exp (a : IE)
  | log (a : IE)
  | root (n : ℕ) (a : IE)
  | sin (a : IE)
  | cos (a : IE)
  | atan (a : IE)
  deriving Inhabited, DecidableEq, Repr

namespace IE

def hasY : IE → Bool
  | .x | .num _ => false
  | .y => true
  | .add a b | .mul a b => a.hasY || b.hasY
  | .neg a | .inv a | .exp a | .log a | .root _ a | .sin a | .cos a | .atan a => a.hasY

def size : IE → ℕ
  | .x | .num _ | .y => 1
  | .add a b | .mul a b => a.size + b.size + 1
  | .neg a | .inv a | .exp a | .log a | .root _ a | .sin a | .cos a | .atan a => a.size + 1

/-- All subterms. -/
def subs : IE → List IE
  | .x => [.x]
  | .y => [.y]
  | .num q => [.num q]
  | .add a b => .add a b :: (a.subs ++ b.subs)
  | .mul a b => .mul a b :: (a.subs ++ b.subs)
  | .neg a => .neg a :: a.subs
  | .inv a => .inv a :: a.subs
  | .exp a => .exp a :: a.subs
  | .log a => .log a :: a.subs
  | .root n a => .root n a :: a.subs
  | .sin a => .sin a :: a.subs
  | .cos a => .cos a :: a.subs
  | .atan a => .atan a :: a.subs

/-- The value at `x`, `y`, the determinations given by `br` (the index of the root of unity
for a root, the multiple of `2πi` for a logarithm, of `π` for an arctangent). -/
def ev (p : ℕ) (x y : C) (br : IE → ℤ) : IE → Except Err C
  | .x => pure x
  | .y => pure y
  | .num q => pure (C.ofRat p q)
  | .add a b => do pure (C.add p (← a.ev p x y br) (← b.ev p x y br))
  | .mul a b => do pure (C.mul p (← a.ev p x y br) (← b.ev p x y br))
  | .neg a => do pure (C.neg (← a.ev p x y br))
  | .inv a => do C.inv p (← a.ev p x y br)
  | .exp a => do C.exp p (← a.ev p x y br)
  | .log a => do C.log p (← a.ev p x y br) (br (.log a))
  | .root n a => do C.root p n (← a.ev p x y br) (br (.root n a)).toNat
  | .sin a => do pure (← C.sinCos p (← a.ev p x y br)).1
  | .cos a => do pure (← C.sinCos p (← a.ev p x y br)).2
  | .atan a => do C.atan p (← a.ev p x y br) (br (.atan a))

/-- (a282) A value of the table `tbl` for the subterm `k`. -/
def look (tbl : List (IE × C)) (k : IE) : Option C :=
  (tbl.find? fun t ↦ t.1 == k).map (·.2)

/-- (a282) **`ev` with the transcendental subterms computed once**: the values of the subterms
`exp`, `log`, `root`, `sin`, `cos`, `atan` already computed in this evaluation are kept in a
table (by subterm) and reused. A power `root(a, 3)^7` is typed as seven copies of the root, and
`ev` computed the logarithm and the exponential of each copy again (`x^(2/3)*(3 +
x^(5/4))^(-7/3)`: 42 roots for one value, 3.4 s for the gate). The determinations `br` are a
function of the subterm, so equal subterms have equal values: the value returned is the value
of `ev` (not proved: this file is untrusted code that can only refuse). -/
def evM (p : ℕ) (x y : C) (br : IE → ℤ) : IE → List (IE × C) → Except Err (C × List (IE × C))
  | .x, tbl => pure (x, tbl)
  | .y, tbl => pure (y, tbl)
  | .num q, tbl => pure (C.ofRat p q, tbl)
  | .add a b, tbl => do
    let (va, tbl) ← evM p x y br a tbl
    let (vb, tbl) ← evM p x y br b tbl
    pure (C.add p va vb, tbl)
  | .mul a b, tbl => do
    let (va, tbl) ← evM p x y br a tbl
    let (vb, tbl) ← evM p x y br b tbl
    pure (C.mul p va vb, tbl)
  | .neg a, tbl => do
    let (va, tbl) ← evM p x y br a tbl
    pure (C.neg va, tbl)
  | .inv a, tbl => do
    let (va, tbl) ← evM p x y br a tbl
    pure (← C.inv p va, tbl)
  | .exp a, tbl =>
    match look tbl (.exp a) with
    | some v => pure (v, tbl)
    | none => do
      let (va, tbl) ← evM p x y br a tbl
      let v ← C.exp p va
      pure (v, (IE.exp a, v) :: tbl)
  | .log a, tbl =>
    match look tbl (.log a) with
    | some v => pure (v, tbl)
    | none => do
      let (va, tbl) ← evM p x y br a tbl
      let v ← C.log p va (br (.log a))
      pure (v, (IE.log a, v) :: tbl)
  | .root n a, tbl =>
    match look tbl (.root n a) with
    | some v => pure (v, tbl)
    | none => do
      let (va, tbl) ← evM p x y br a tbl
      let v ← C.root p n va (br (.root n a)).toNat
      pure (v, (IE.root n a, v) :: tbl)
  | .sin a, tbl =>
    match look tbl (.sin a) with
    | some v => pure (v, tbl)
    | none => do
      let (va, tbl) ← evM p x y br a tbl
      let sc ← C.sinCos p va
      pure (sc.1, (IE.sin a, sc.1) :: (IE.cos a, sc.2) :: tbl)
  | .cos a, tbl =>
    match look tbl (.cos a) with
    | some v => pure (v, tbl)
    | none => do
      let (va, tbl) ← evM p x y br a tbl
      let sc ← C.sinCos p va
      pure (sc.2, (IE.sin a, sc.1) :: (IE.cos a, sc.2) :: tbl)
  | .atan a, tbl =>
    match look tbl (.atan a) with
    | some v => pure (v, tbl)
    | none => do
      let (va, tbl) ← evM p x y br a tbl
      let v ← C.atan p va (br (.atan a))
      pure (v, (IE.atan a, v) :: tbl)

/-- (a282) The value of `ev`, by `evM` with an empty table. -/
def evS (p : ℕ) (x y : C) (br : IE → ℤ) (e : IE) : Except Err C :=
  (evM p x y br e []).map (·.1)

end IE

/-! ### The roots of the curve at a point -/

/-- Enclosures of the roots of `∑ cs[i] y^i` (coefficients as rectangles, lowest first):
exact formulas in degree one and two, the Durand–Kerner iteration on the midpoints otherwise,
each approximation `yᵢ` widened by `d |wᵢ|`, `wᵢ = P(yᵢ)/∏ (yᵢ − yⱼ)` computed in interval
arithmetic with the coefficients themselves (every root lies in one of these discs). -/
def yRoots (p : ℕ) (cs : List C) : Except Err (List C) := do
  -- the leading coefficients that are exactly zero are dropped
  let cs := (cs.reverse.dropWhile C.isZ).reverse
  match cs with
  | [] | [_] => throw .bad
  | [c0, c1] =>
    let i ← C.inv p c1
    pure [C.neg (C.mul p c0 i)]
  | [c0, c1, c2] =>
    let disc := C.sub p (C.mul p c1 c1) (C.mul p (C.ofInt 4) (C.mul p c2 c0))
    let s ← C.root p 2 disc 0
    let i ← C.inv p (C.mul p (C.ofInt 2) c2)
    pure [C.mul p (C.sub p s c1) i, C.mul p (C.neg (C.add p s c1)) i]
  | _ =>
    let d := cs.length - 1
    let lead := cs.getLast!
    let li ← C.inv p lead
    -- monic coefficients, lowest first, without the leading one
    let mc : List C := cs.dropLast.map fun c ↦ C.mul p c li
    let evalP (y : C) : C :=
      mc.foldr (fun c acc ↦ C.add p c (C.mul p y acc)) (C.ofInt 1)
    -- a bound of the roots: 1 + max |c|
    let bound : I := mc.foldl (fun (m : I) c ↦
      let a := I.root p 2 (C.abs2 p c)
      if F.le m.hi a.hi then ⟨a.hi, a.hi⟩ else m) I.zero
    let R : C := ⟨I.add p I.one bound, I.zero⟩
    let seed : C := ⟨I.ofRat p (2 / 5), I.ofRat p (9 / 10)⟩
    let mut ys : Array C := #[]
    let mut w : C := C.ofInt 1
    for _ in [0:d] do
      ys := ys.push (C.mid (C.mul p R w))
      w := C.mid (C.mul p w seed)
    let step (ys : Array C) (i : ℕ) : Except Err C := do
      let yi := ys[i]!
      let mut den : C := C.ofInt 1
      for j in [0:d] do
        if j != i then den := C.mul p den (C.sub p yi ys[j]!)
      let di ← C.inv p den
      pure (C.mul p (evalP yi) di)
    for _ in [0:40 + p / 8] do
      for i in [0:d] do
        match step ys i with
        | .ok wi => ys := ys.set! i (C.mid (C.sub p ys[i]! wi))
        | .error _ => throw .bad
    -- the discs
    let mut out : List C := []
    for i in [0:d] do
      let wi ← (step ys i).mapError fun _ ↦ Err.bad
      let r := (I.mulInt p (I.root p 2 (C.abs2 p wi)) d).hi
      let yi := ys[i]!
      out := ⟨I.widen p yi.re r, I.widen p yi.im r⟩ :: out
    pure out.reverse

/-! ### The gate -/

/-- What is tested for a subterm: the argument of an inverse, of a logarithm, or `1 + a²` for an
arctangent. -/
inductive Kind where
  | inv
  | log
  | atan
  deriving Inhabited, BEq, Repr

/-- The gated subterms of an expression, each with the expression that must not vanish. -/
def gated (e : IE) : List (Kind × IE × IE) :=
  e.subs.filterMap fun s ↦
    match s with
    | .inv a => some (.inv, a, a)
    | .log a => some (.log, a, a)
    | .atan a => some (.atan, a, .add (.num 1) (.mul a a))
    | _ => none

/-- The subterms with several determinations. -/
def branchNodes (e : IE) : List IE :=
  (e.subs.filter fun s ↦
    match s with
    | .root n _ => decide (2 ≤ n)
    | .log _ | .atan _ => true
    | _ => false).eraseDups

/-- The determinations of a node: all for a root; the principal one and its two neighbours for
a logarithm and an arctangent when `wide`. -/
def choices (wide : Bool) : IE → List ℤ
  | .root n _ => (List.range n).map fun (k : ℕ) ↦ (k : ℤ)
  | .log _ | .atan _ => if wide then [0, 1, -1] else [0]
  | _ => [0]

/-- All assignments (the principal one first); `none` beyond `cap`. -/
def combos (cap : ℕ) (wide : Bool) (ns : List IE) : Option (List (List (IE × ℤ))) :=
  ns.foldrM (fun n acc ↦
    let cs := choices wide n
    if cs.length * acc.length > cap then none
    else some (cs.flatMap fun c ↦ acc.map fun a ↦ (n, c) :: a)) [[]]

def brOf (tbl : List (IE × ℤ)) (e : IE) : ℤ :=
  match tbl.find? fun t ↦ t.1 == e with
  | some t => t.2
  | none => 0

/-- The outcome of one test. -/
inductive Out where
  /-- separated from zero -/
  | nz
  /-- not separated from zero at the highest precision -/
  | zero
  /-- no value (overflow, a subterm without value) -/
  | bad
  deriving Inhabited, BEq, Repr

/-- The precisions tried, in bits. -/
def precs : List ℕ := [64, 256, 1024]

/-- Is `a` separated from zero at `x = t`, for the determinations `tbl`, at every root `y` of the
curve `curve` (coefficients in `y`, lowest first) when `a` has `y`? -/
def test1 (t : ℚ) (curve : Option (List IE)) (tbl : List (IE × ℤ)) (a : IE) : Out := Id.run do
  let mut last : Out := .bad
  for p in precs do
    let x := C.ofRat p t
    let br := brOf tbl
    let ys : Except Err (List C) :=
      if a.hasY then
        match curve with
        | none => .error .bad
        | some cs => do
          let vs ← cs.mapM fun c ↦ c.ev p x (C.ofInt 0) br
          yRoots p vs
      else .ok [C.ofInt 0]
    match ys with
    | .error _ => last := .bad
    | .ok ys =>
      -- (a282) `evS`: the value of `ev`, the repeated subterms computed once
      let rs := ys.map fun y ↦ a.evS p x y br
      if rs.all (fun r ↦ match r with | .ok v => !v.has0 | .error _ => false) then return .nz
      else if rs.any (fun r ↦ match r with | .error _ => true | .ok _ => false) then last := .bad
      else last := .zero
  return last

/-- The sample points: both signs, several sizes, no simple number. -/
def pts : List ℚ :=
  [3713906763 / 10000000000, -5378160442 / 10000000000, 12360679775 / 10000000000,
    -17052093845 / 10000000000, 29152410373 / 10000000000, 719186775 / 10000000000,
    -1139462718 / 10000000000, 53172090561 / 10000000000]

/-- The result of the gate for one gated subterm. -/
inductive Res where
  | ok
  /-- not separated from zero at the point, for the principal determinations (`true`) or others -/
  | zero (t : ℚ) (principal : Bool)
  /-- fewer than `need` points where everything is separated from zero -/
  | unknown (good : ℕ)
  /-- too many determinations to enumerate -/
  | many
  deriving Inhabited, BEq, Repr

/-- The gate for one expression `a` that must not vanish. -/
def gate1 (curve : Option (List IE)) (a : IE) (need : ℕ := 3) : Res :=
  let ns := branchNodes a ++
    (if a.hasY then (curve.getD []).flatMap branchNodes else [])
  let ns := ns.eraseDups
  let cbs : Option (List (List (IE × ℤ))) :=
    match combos 48 true ns with
    | some c => some c
    | none => combos 300 false ns
  match cbs with
  | none => .many
  | some cbs => Id.run do
    let ps := if cbs.length ≤ 12 then pts else pts.take 4
    let mut good := 0
    for t in ps do
      let mut allNz := true
      let mut first := true
      for tbl in cbs do
        match test1 t curve tbl a with
        | .nz => pure ()
        | .zero => return .zero t first
        | .bad => allNz := false
        first := false
      if allNz then good := good + 1
    return (if good ≥ need then .ok else .unknown good)

/-- **The gate**: the first gated subterm of the expressions (smallest first) that is not shown
to have a value, with the result. -/
def gate (es : List IE) (curve : Option (List IE)) : Option (Kind × IE × Res) :=
  let gs := (es.flatMap gated).eraseDups
  let gs := gs.mergeSort fun a b ↦ a.2.1.size ≤ b.2.1.size
  gs.findSome? fun g ↦
    match gate1 curve g.2.2 with
    | .ok => none
    | r => some (g.1, g.2.1, r)

end RTB.Ival
