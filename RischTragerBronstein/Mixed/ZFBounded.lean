import RischTragerBronstein.Algebraic.NFRootsZ

/-!
# A bounded Zassenhaus factorization (a101; untrusted)

`ZF.factorZ` (`Algebraic/NFRootsZ.lean`) splits the equal-degree parts modulo `p` with the trial
elements `a + b x + c x²` only. Two irreducible factors modulo `p` that no such element separates
make `ZF.edf` loop for ever: the norm of `y² − 1` over the field of degree 8 of the poles of
`√(e⁴ˣ + e³ˣ + 1)/(e²ˣ − 2)` (on its cubic model) has, modulo 3, the two quartic factors
`x⁴ + x³ − x + 1` and `x⁴ − x³ + x + 1`, which no trial element of degree at most 2 separates.

`ZFB.factorZB` is the same algorithm with

* trial elements of degree up to `deg f − 1` (coefficients from a mixing function of the seed),
* a fuel on the equal-degree splitting (`none` when it runs out),
* the prime chosen among the first good primes as the one with the fewest factors modulo `p`
  (fewer recombinations), and
* a budget on the subsets tried in the recombination (`none` when it runs out).

It returns `none` instead of not ending. Nothing here is proved: the factors are proposals, and
every use re-checks what it takes from them (`irredQ`, the roots by evaluation, …).
-/

namespace ZFB

open ZF

/-- The pseudo-random coefficient `i` of the trial element number `seed`, modulo `p`. -/
def mixC (p seed i : ℕ) : Int :=
  Int.ofNat ((((seed + 1) * 2654435761 + (i + 1) * 40503 + seed * i * 97 + i * i * 31) % 4294967291) % p)

/-- The trial element number `seed`, of degree less than `n`: `x + a` first (as `ZF.edf`), then
elements of higher degree. -/
def trial (p n seed : ℕ) : ZP :=
  if seed < p then normM p [Int.ofNat seed, 1]
  else normM p ((List.range (max n 2)).map fun i ↦ mixC p seed i)

/-- **Equal-degree splitting with fuel** (Cantor–Zassenhaus, odd `p`), `none` when the fuel runs
out. -/
def edfB (p d : ℕ) : ℕ → ZP → ℕ → Option (List ZP)
  | 0, _, _ => none
  | fuel + 1, f, seed =>
    let pp : Int := p
    let f := monicM pp f
    if f.length - 1 ≤ d then some [f] else
    let a := trial p (f.length - 1) seed
    let e := (p ^ d - 1) / 2
    let b := subM pp (powModM pp a e f) [1]
    let g := gcdM pp f b
    if g.length > 1 && g.length < f.length then do
      let l1 ← edfB p d fuel g (seed + 1)
      let l2 ← edfB p d fuel ((divModM pp f g).1) (seed + 1)
      pure (l1 ++ l2)
    else edfB p d fuel f (seed + 1)

/-- The factors modulo `p` (monic), `none` when a splitting runs out of fuel. -/
def factorModPB (p : ℕ) (f : ZP) : Option (List ZP) :=
  (ddf p f).foldlM (fun acc (dg : ℕ × ZP) ↦ do
    let k := (dg.2.length - 1) / max dg.1 1
    let l ← edfB p dg.1 (64 + 8 * k) dg.2 1
    pure (acc ++ l)) []

/-- The number of irreducible factors modulo `p` (from the distinct-degree factorization). -/
def countModP (p : ℕ) (f : ZP) : ℕ :=
  ((ddf p f).map fun dg ↦ (dg.2.length - 1) / max dg.1 1).sum

/-- A prime test by trial division (small numbers). -/
def isPrimeS (n : ℕ) : Bool :=
  n ≥ 2 && (List.range (Nat.sqrt n + 1)).all fun d ↦ d < 2 || n % d != 0

/-- The odd primes below `3000`. -/
def oddPrimes : List ℕ := (List.range 1500).filterMap fun i ↦
  let n := 2 * i + 3
  if isPrimeS n then some n else none

/-- **Factor a squarefree primitive `f ∈ ℤ[x]`** (positive degree): the prime with the fewest
factors among the first four good ones, Hensel lifting, recombination by trial division with at
most `budget` subsets tried. -/
def factorSqfreeB (budget : ℕ) (f : ZP) : Option (List ZP) := Id.run do
  let f := primZ f
  if f.length ≤ 2 then return some [f]
  let lc := lcZ f
  let good : List ℕ := (oddPrimes.filter fun (p : ℕ) ↦
    lc % (p : Int) != 0 && (gcdM (p : Int) (normM p f) (normM p (derivZ f))).length ≤ 1).take 4
  let some p0 := good.head? | return none
  let p : ℕ := good.foldl (fun (b p : ℕ) ↦ if countModP p f < countModP b f then p else b) p0
  let pp : Int := p
  let fm := monicM pp f
  let some facs := factorModPB p fm | return none
  if facs.length ≤ 1 then return some [f]
  let B := 2 * bound f + 1
  let k := (List.range 4000).find? (fun k ↦ B < p ^ (k + 1)) |>.getD 4000
  let k := k + 1
  let mk := pp ^ k
  let fmk := normM mk (f.map (· * invM mk lc))
  let lifted := liftAll pp k fmk facs
  let mut remaining := lifted
  let mut g := f
  let mut out : List ZP := []
  let mut s := 1
  let mut spent := 0
  for _ in [0:2 * lifted.length + 2] do
    if 2 * s ≤ remaining.length then
      let mut found := false
      for S in sublistsOfSize s remaining do
        if !found && spent ≤ budget then
          spent := spent + 1
          let lcg := lcZ g
          let prod := S.foldl (mulM mk) [lcg]
          let cand := primZ (prod.map (symmM mk))
          match divExactZ g cand with
          | some q =>
            out := cand :: out
            g := primZ q
            remaining := remaining.filter (fun h ↦ !(S.contains h))
            found := true
          | none => pure ()
      if budget < spent then return none
      if !found then s := s + 1
  if 2 * s ≤ remaining.length then return none
  out := g :: out
  return some out

/-- **The irreducible factors over `ℤ`** of a nonzero polynomial (without multiplicities), or
`none` (a budget ran out). -/
def factorZB (f : ZP) : Option (List ZP) :=
  let f := primZ f
  if f.length ≤ 2 then some (if f.length == 2 then [f] else []) else
  let rec gcdQ (a b : ZP) (fuel : Nat) : ZP :=
    match fuel with
    | 0 => a
    | fuel + 1 =>
      if (trimZ b).isEmpty then primZ a else
      let a := trimZ a
      let b := trimZ b
      if a.length < b.length then gcdQ b a fuel else
      let lb := b.getLastD 1
      let d := a.length - b.length
      let a' := scaleZ (lb ^ (d + 1)) a
      let r := Id.run do
        let mut r := a'.toArray
        for ii in [0:d + 1] do
          let i := d - ii
          let c := r[i + b.length - 1]! / lb
          for j in [0:b.length] do
            r := r.set! (i + j) (r[i + j]! - c * b[j]!)
        trimZ r.toList
      gcdQ b (primZ r) fuel
  let g := gcdQ f (derivZ f) (f.length + 2)
  let sf := if g.length ≤ 1 then f else (divExactZ f g).getD f
  factorSqfreeB 20000 sf

end ZFB
