import RischTragerBronstein.Mixed.UnifiedRadTransE
import RischTragerBronstein.Mixed.UnifiedBirat

/-!
# Antiderivatives on a compositum of radicals, proposed by an ansatz and checked (a143)

Derivatives of expressions with several radicals (`√(√q + 2) + ∛(2x)`, `√(3^{1/5} q^{1/5} + 3)`,
`q₅^{1/5} √q₄ − (3/4) g/(2x + 3)`) were refused: no decider takes nested radicals or several
algebraic constants, and the tool's tower search (`towerProp`) has a basis of all products of the
generators, truncated, which loses the term needed.

`AP.stagesOf`, `AP.propOf` (untrusted) propose antiderivatives by a *Hermite-style ansatz*: `F = ∑
cₖ Tₖ` with `Tₖ = m · xʲ/Dₙ · 1/Dₖ`, `m` a monomial in the nodes of `e` (exponents `−1, 0, 1`, at
most two nodes; else the full basis `∏ rᵢ^{kᵢ}`, `0 ≤ kᵢ < nᵢ`, of the radicals), `Dₙ` from the
polynomial denominators of `e` (multiplicities lowered by one), `Dₖ` a repeated non-polynomial
denominator of `e`, plus `∑ cⱼ log Dⱼ` over the denominators; the `cₖ` by linear algebra modulo a
prime at random points of the curve (the radicals take a root of the value of their radicand there,
the derivatives by forward differentiation), rational reconstruction, stages of growing size, at
most `maxU` unknowns; the prime is chosen per input (`primeFor`: `K ∣ p − 1` for the indices of the
constant radicals, their radicands residues), else the second prime when too few points have values.
Nothing of this is trusted: `apDecide` hands each proposal to `RTX.rtDecidePR`, which checks `e − L
= F′` in normal forms reduced by the relations of the radicals, also after the normalization of a
radical of a rational radicand (`rtDecidePR_ok`), so **`apDecide_ok : UOK apDecide`** (*elementary*
only).

Covered (measured): nested square roots `√(a + √q)` and `√(c^{1/n} q^{1/n} + a)` with the
antiderivative in the field of the nodes, a radical of a constant beside radicals of `x`, products
of radicals of different indices plus rational functions, the inner radicand a constant times a
square (`√(x + √2 √(−x²))/x`). Not covered: antiderivatives with logarithms of non-denominators,
transcendental radicands (the checker's nonzero test), dependent exponentials.
-/

namespace Uni

namespace AP

/-- The default prime (`p − 1 = 2 · 1073741789`, `1073741789` prime: every odd index has unique
roots, square roots are powers). -/
def P0 : ℕ := 2147483579

/-- The second prime (`p − 1 = 8 · 268435367`, `268435367` prime to `2 · 3 · 5 · 7`: `−1` and `2`
are squares; odd indices below `11` have unique roots). -/
def P1 : ℕ := 2147482937

def pw (p a e : ℕ) : ℕ := Id.run do
  let mut r := 1
  let mut b := a % p
  let mut k := e
  while k > 0 do
    if k % 2 = 1 then r := r * b % p
    b := b * b % p
    k := k / 2
  return r

def iv (p a : ℕ) : ℕ := pw p a (p - 2)

def ofQ (p : ℕ) (q : ℚ) : ℕ :=
  let n : ℕ := if q.num < 0 then p - q.num.natAbs % p else q.num.natAbs % p
  n % p * iv p (q.den % p) % p

/-- The inverse of `m` modulo `M` (`m` prime to `M`). -/
def invMod (m M : ℕ) : ℕ :=
  if M ≤ 1 then 0 else
  let g := Nat.xgcd m M
  ((g.1 % (M : ℤ)) + (M : ℤ)).toNat % M

/-- A square root modulo `p` (Tonelli–Shanks), `none` for a non-residue. -/
def tsSqrt (p a : ℕ) : Option ℕ := Id.run do
  let a := a % p
  if a = 0 then return some 0
  if p % 4 = 3 then
    let r := pw p a ((p + 1) / 4)
    return if r * r % p = a then some r else none
  if pw p a ((p - 1) / 2) ≠ 1 then return none
  -- `p − 1 = Q 2^S`
  let mut Q := p - 1
  let mut S := 0
  for _ in [0:64] do
    if Q % 2 = 0 then
      Q := Q / 2
      S := S + 1
  -- a non-residue
  let z := ((List.range 200).find? fun c ↦ c ≥ 2 ∧ pw p c ((p - 1) / 2) = p - 1).getD 2
  let mut M := S
  let mut c := pw p z Q
  let mut t := pw p a Q
  let mut R := pw p a ((Q + 1) / 2)
  for _ in [0:64] do
    if t ≠ 1 then
      -- the least `i` with `t^(2^i) = 1`
      let mut i := 0
      let mut tt := t
      for _ in [0:64] do
        if tt ≠ 1 then
          tt := tt * tt % p
          i := i + 1
      if i ≥ M then return none
      let b := pw p c (2 ^ (M - i - 1))
      M := i
      c := b * b % p
      t := t * c % p
      R := R * b % p
  return if R * R % p = a then some R else none

/-- An `n`-th root of `v` modulo `p`, times a random root of unity: with `g = gcd(n, p − 1)`
prime to `(p − 1)/g` and `n/g` prime to `p − 1`, the root is a power of `v` (times `zr^((p−1)/g)`);
else the odd part by a power, the power of `2` by square roots in turn (signs from `zr`). -/
def rootP (p n v zr : ℕ) : Option ℕ := do
  if n = 0 then none
  let v := v % p
  if v = 0 then none
  let g := Nat.gcd n (p - 1)
  let m := n / g
  let t := (p - 1) / g
  let w ← if Nat.gcd m (p - 1) = 1 ∧ Nat.gcd g t = 1 then
      let b := pw p v (invMod m (p - 1))
      let w := pw p b (invMod g t)
      let z := pw p (zr % p) t
      if z = 0 then none else some (w * z % p)
    else do
      let a := (List.range 6).foldl (fun (acc : ℕ) (_ : ℕ) ↦
        if n % (2 ^ (acc + 1)) = 0 then acc + 1 else acc) 0
      let m := n / 2 ^ a
      if Nat.gcd m (p - 1) ≠ 1 then none
      let w0 := pw p v (invMod m (p - 1))
      (List.range a).foldlM (fun (w : ℕ) (k : ℕ) ↦ do
        let r ← tsSqrt p w
        pure (if (zr >>> k) % 2 = 1 then (p - r) % p else r)) w0
  if pw p w n = v then some w else none

/-- Pseudo-random residues (xorshift). -/
def rnd (p r i : ℕ) : ℕ :=
  let m : ℕ := 18446744073709551616
  let step (s : ℕ) : ℕ :=
    let s := s ^^^ ((s <<< 13) % m)
    let s := s ^^^ (s >>> 7)
    s ^^^ ((s <<< 17) % m)
  step (step (step ((r * 11400714819323198485 + i * 13787848793156543929 + 1234567) % m))) % p

/-- A prime by trial division. -/
def isPrime (n : ℕ) : Bool :=
  n ≥ 2 && (List.range ((Nat.sqrt n) + 1)).all fun d ↦ d < 2 || n % d ≠ 0 || d = n

/-- The prime for the algebraic constants of indices `L` (`K = lcm(2, L)`): `p = K t + 1` with
`t` prime to `K`, `2³⁰ < p < 2³¹`; the default prime when `K = 2`. -/
def primeFor (L : List (ℕ × Option ℚ)) (K0 : ℕ := 2) : ℕ :=
  let K := L.foldl (fun (a : ℕ) (kc : ℕ × Option ℚ) ↦ Nat.lcm a kc.1) K0
  if L.isEmpty ∧ K0 = 2 then P0 else if L.isEmpty ∧ K0 = 8 then P1 else
  let t0 := 2147483000 / K
  -- the rational radicands are residues of the right powers
  let res (p : ℕ) : Bool := L.all fun kc ↦ match kc.2 with
    | some c =>
      let g := Nat.gcd kc.1 (p - 1)
      ofQ p c % p ≠ 0 && pw p (ofQ p c) ((p - 1) / g) = 1
    | none => true
  ((List.range 4000).findSome? fun i ↦
    let t := t0 - i
    let p := K * t + 1
    if Nat.gcd K t = 1 ∧ p > 1073741824 ∧ isPrime p ∧ res p then some p else none).getD P0

/-- Dual numbers modulo `p`. -/
abbrev D2 := ℕ × ℕ

def dadd (p : ℕ) (u v : D2) : D2 := ((u.1 + v.1) % p, (u.2 + v.2) % p)
def dmul (p : ℕ) (u v : D2) : D2 := (u.1 * v.1 % p, (u.2 * v.1 % p + u.1 * v.2 % p) % p)
def dneg (p : ℕ) (u : D2) : D2 := ((p - u.1) % p, (p - u.2) % p)
def dinv (p : ℕ) (u : D2) : Option D2 :=
  if u.1 % p = 0 then none
  else
    let w := iv p u.1
    some (w, (p - u.2 * w % p * w % p) % p)

/-- The value with derivative of an expression, the nodes looked up in `tb`. -/
def evD (p x0 : ℕ) (tb : Array (UE × D2)) : UE → Option D2
  | .x => some (x0 % p, 1)
  | .cst q => some (ofQ p q, 0)
  | .add a b => do pure (dadd p (← evD p x0 tb a) (← evD p x0 tb b))
  | .mul a b => do pure (dmul p (← evD p x0 tb a) (← evD p x0 tb b))
  | .neg a => do pure (dneg p (← evD p x0 tb a))
  | .inv a => do dinv p (← evD p x0 tb a)
  | n => (tb.find? (·.1 == n)).map (·.2)

/-- The values of the nodes at the point number `r` (a radical: a root of the value of its
radicand; an exponential, logarithm, arctangent: a random value, the derivative by its rule). -/
def nodeTab (p r x0 : ℕ) (ns : List UE) : Option (Array (UE × D2)) :=
  (ns.zipIdx).foldlM (fun (tb : Array (UE × D2)) (ni : UE × ℕ) ↦ do
    let rv := rnd p r (ni.2 + 101)
    match ni.1 with
    | .root n a =>
      let va ← evD p x0 tb a
      let w ← rootP p n va.1 rv
      -- `w′ = w a′/(n a)`
      let dw := w * va.2 % p * iv p (n % p * va.1 % p) % p
      pure (tb.push (ni.1, (w, dw)))
    | .exp a =>
      let va ← evD p x0 tb a
      if rv = 0 then none
      pure (tb.push (ni.1, (rv, va.2 * rv % p)))
    | .log a =>
      let va ← evD p x0 tb a
      if va.1 = 0 then none
      pure (tb.push (ni.1, (rv, va.2 * iv p va.1 % p)))
    | .atan a =>
      let va ← evD p x0 tb a
      let d := (1 + va.1 * va.1) % p
      if d = 0 then none
      pure (tb.push (ni.1, (rv, va.2 * iv p d % p)))
    | _ => none) #[]

/-- Gaussian elimination modulo `p` on an augmented matrix with `n` unknowns: a solution (free
unknowns `0`), or `none` if inconsistent. -/
def gauss (p : ℕ) (rows : Array (Array ℕ)) (n : ℕ) : Option (Array ℕ) := Id.run do
  let mut m := rows
  let mut piv : Array (Option ℕ) := Array.replicate n none
  let mut r := 0
  for col in [0:n] do
    if r < m.size then
      let mut pr : Option ℕ := none
      for i in [r:m.size] do
        if pr.isNone ∧ (m[i]!).getD col 0 ≠ 0 then pr := some i
      match pr with
      | none => pure ()
      | some i =>
        let ri := m[i]!
        let rr := m[r]!
        m := (m.set! i rr).set! r ri
        let w := iv p (ri.getD col 0)
        let prow := ri.map fun (a : ℕ) ↦ a * w % p
        m := m.set! r prow
        for k in [0:m.size] do
          if k ≠ r then
            let f := (m[k]!).getD col 0
            if f ≠ 0 then
              let row := m[k]!
              m := m.set! k ((Array.range (n + 1)).map fun (j : ℕ) ↦
                if j < col then row.getD j 0 else
                (row.getD j 0 + (p - f * prow.getD j 0 % p)) % p)
        piv := piv.set! col (some r)
        r := r + 1
  for k in [r:m.size] do
    if (m[k]!).getD n 0 ≠ 0 then return none
  return some ((Array.range n).map fun (j : ℕ) ↦
    match piv.getD j none with
    | some i => (m[i]!).getD n 0
    | none => 0)

/-- A rational number of small height from its residue. -/
def ratRec (p s : ℕ) : Option ℚ := Id.run do
  let B : ℤ := 30000
  let mut r0 : ℤ := p
  let mut r1 : ℤ := s % p
  let mut t0 : ℤ := 0
  let mut t1 : ℤ := 1
  let mut fuel := 100
  while r1 > B ∧ fuel > 0 do
    let q := r0 / r1
    let r2 := r0 - q * r1
    let t2 := t0 - q * t1
    r0 := r1; r1 := r2; t0 := t1; t1 := t2
    fuel := fuel - 1
  if t1 = 0 ∨ t1.natAbs > 30000 then return none
  return some ((r1 : ℚ) / (t1 : ℚ))

/-- The factors of a product (`a · b`, constants dropped), with repetitions. -/
def mulFacs : UE → List UE
  | .mul a b => mulFacs a ++ mulFacs b
  | .cst _ => []
  | .neg a => mulFacs a
  | t => [t]

/-- The denominators of an expression: the factors of the inverted subterms, each with its
largest multiplicity in one inverted product. -/
def dens : UE → List (UE × ℕ)
  | .add a b | .mul a b => dens a ++ dens b
  | .neg a => dens a
  | .inv a =>
    let fs := mulFacs a
    dens a ++ (fs.eraseDups.map fun f ↦ (f, fs.count f))
  | .root _ a | .exp a | .log a | .atan a => dens a
  | _ => []

def isNode : UE → Bool
  | .root _ _ | .exp _ | .log _ | .atan _ => true
  | _ => false

/-- The distinct denominators with their largest multiplicity (no node, no constant). -/
def denM (e : UE) : List (UE × ℕ) :=
  let ds := (dens e).filter fun d ↦ !isNode d.1
  ds.foldl (fun (acc : List (UE × ℕ)) (d : UE × ℕ) ↦
    match acc.find? (·.1 == d.1) with
    | some _ => acc.map fun a ↦ if a.1 == d.1 then (a.1, max a.2 d.2) else a
    | none => acc ++ [d]) []

/-- `x` occurs. -/
def hasX : UE → Bool
  | .x => true
  | .cst _ => false
  | .add a b | .mul a b => hasX a || hasX b
  | .neg a | .inv a | .root _ a | .exp a | .log a | .atan a => hasX a

/-- `p^k`. -/
def cpow (p : CPoly ℚ) : ℕ → CPoly ℚ
  | 0 => [1]
  | k + 1 => CPoly.mul p (cpow p k)

/-- `uᵏ` as an expression (`k ≥ 1`). -/
def upow (u : UE) : ℕ → UE
  | 0 => .cst 1
  | 1 => u
  | k + 1 => .mul u (upow u k)

/-- A term of the ansatz: exponents of the nodes, a power of `x`, a polynomial denominator
(index into the list of denominators `Dₙ`, `0`: none), a non-polynomial denominator. -/
structure Term where
  mono : List ℤ
  j : ℕ
  dn : ℕ
  df : ℕ
  deriving Inhabited, BEq

/-- The monomials with at most two nonzero exponents in `{−1, 1}` (radicals) or `1` (the other
nodes). -/
def monosA (kinds : List Bool) : List (List ℤ) :=
  let k := kinds.length
  let unit (i : ℕ) (a : ℤ) : List ℤ := (List.range k).map fun t ↦ if t = i then a else 0
  let exps (i : ℕ) : List ℤ := if kinds.getD i false then [1, -1] else [1]
  let singles : List (List ℤ) := (List.range k).flatMap fun i ↦ (exps i).map (unit i)
  let pairs : List (List ℤ) := (List.range k).flatMap fun i ↦ (List.range k).flatMap fun j ↦
    if i < j then (exps i).flatMap fun a ↦ (exps j).map fun b ↦
      (List.range k).map fun t ↦ if t = i then a else if t = j then b else 0
    else []
  [(List.range k).map fun _ ↦ 0] ++ singles ++ pairs

/-- The full basis of the radicals (`0 ≤ kᵢ < nᵢ`), the other nodes to the power `0` or `1`. -/
def monosB (idx : List ℕ) : List (List ℤ) :=
  idx.foldr (fun (n : ℕ) (acc : List (List ℤ)) ↦
    (List.range (max n 2)).flatMap fun (a : ℕ) ↦ acc.map fun (m : List ℤ) ↦ (a : ℤ) :: m)
    [[]]

/-- The products of distinct nodes (exponents `0` or `1`). -/
def monosC (k : ℕ) : List (List ℤ) :=
  (List.range k).foldr (fun _ (acc : List (List ℤ)) ↦
    acc.map (fun m ↦ (0 : ℤ) :: m) ++ acc.map (fun m ↦ (1 : ℤ) :: m)) [[]]

/-- The data of the ansatz for `e`. -/
structure Setup where
  /-- the prime -/
  p : ℕ
  /-- the second prime (`≡ 1 mod 8`: `−1` and `2` are squares) -/
  p2 : ℕ
  nodes : List UE
  /-- the polynomial denominators `Dₙ` (first: `1`) -/
  dns : List (CPoly ℚ)
  /-- the non-polynomial denominators (first: `1`) -/
  dfs : List UE
  logs : List UE

/-- The stages: monomials, powers of `x`, which `Dₙ`, which `Dₖ`. -/
def stages (S : Setup) (kinds : List Bool) (idx : List ℕ) : List (List Term) :=
  let A := monosA kinds
  let B := monosB idx
  let degN (i : ℕ) : ℕ := (CPoly.trim (S.dns.getD i [1])).length - 1
  let mk (ms : List (List ℤ)) (js : List ℕ) (dn : ℕ) (dfs : List ℕ) : List Term :=
    ms.flatMap fun m ↦ js.flatMap fun j ↦ dfs.map fun df ↦ ⟨m, j, dn, df⟩
  let allDf := List.range S.dfs.length
  let st1 := mk A [0] 0 allDf
  let st2 := mk A [0, 1, 2, 3] 0 allDf
  let st3 := (List.range S.dns.length).drop 1 |>.map fun i ↦
    mk A (List.range (degN i + 4)) i allDf
  let C := monosC kinds.length
  let st35 := (List.range S.dns.length).map fun i ↦
    mk C (List.range (degN i + 3)) i allDf
  let st4 := (List.range S.dns.length).map fun i ↦
    mk B (List.range (degN i + 3)) i [0]
  [st1, st2] ++ st3 ++ st35 ++ st4

/-- The value of a term at a point. -/
def termD (p : ℕ) (tb : Array (UE × D2)) (x0 : ℕ) (dnv : Array D2) (dfv : Array D2) (t : Term) :
    Option D2 := do
  let base ← (t.mono.zipIdx).foldlM (fun (acc : D2) (ei : ℤ × ℕ) ↦ do
    if ei.1 = 0 then pure acc
    else
      let v := (tb.getD ei.2 (.x, (1, 0))).2
      let v ← if ei.1 < 0 then dinv p v else pure v
      pure ((List.range ei.1.natAbs).foldl (fun (a : D2) _ ↦ dmul p a v) acc)) ((1, 0) : D2)
  let xj := (List.range t.j).foldl (fun (a : D2) _ ↦ dmul p a (x0 % p, 1)) ((1, 0) : D2)
  let dn ← dinv p (dnv.getD t.dn (1, 0))
  let df ← dinv p (dfv.getD t.df (1, 0))
  pure (dmul p (dmul p base xj) (dmul p dn df))

/-- The value of a polynomial with its derivative. -/
def polyD (p : ℕ) (q : CPoly ℚ) (x0 : ℕ) : D2 :=
  q.foldr (fun (c : ℚ) (acc : D2) ↦ dadd p (ofQ p c, 0) (dmul p (x0 % p, 1) acc)) (0, 0)

/-- **The linear algebra of one stage** (untrusted): the coefficients of the terms and of the
logarithms, or `none`. -/
def solveStageP (p : ℕ) (e : UE) (S : Setup) (ts : List Term) :
    Option (Option (List ℚ × List ℚ)) := do
  let n := ts.length + S.logs.length
  if n = 0 then return none
  let rows : Array (Array ℕ) := (List.range (48 * (n + 8))).foldl
    (fun (acc : Array (Array ℕ)) (r : ℕ) ↦
      if acc.size ≥ n + 8 then acc else
      match (do
        let x0 := rnd p r 7
        let tb ← nodeTab p r x0 S.nodes
        let dnv : Array D2 := (S.dns.map fun q ↦ polyD p q x0).toArray
        let dfv ← (S.dfs.mapM fun d ↦ evD p x0 tb d).map List.toArray
        let tv ← ts.mapM fun t ↦ (termD p tb x0 dnv dfv t).map (·.2)
        let lv ← S.logs.mapM fun u ↦ do
          let v ← evD p x0 tb u
          if v.1 = 0 then none
          pure (v.2 * iv p v.1 % p)
        let ev ← evD p x0 tb e
        pure ((tv ++ lv ++ [ev.1]).toArray) : Option (Array ℕ)) with
      | some row => acc.push row
      | none => acc) #[]
  if rows.size < n + 4 then none
  pure do
    let sol ← gauss p rows n
    let qs ← sol.toList.mapM (ratRec p)
    pure (qs.take ts.length, qs.drop ts.length)

/-- The linear algebra modulo the prime of the setup, else (too few points) modulo the second
prime (where `−1` is a square). -/
def solveStage (e : UE) (S : Setup) (ts : List Term) : Option (List ℚ × List ℚ) :=
  match solveStageP S.p e S ts with
  | some r => r
  | none => if S.p2 ≠ S.p then (solveStageP S.p2 e S ts).join else none

/-- The expression of a term. -/
def termU (S : Setup) (t : Term) : UE :=
  let parts : List UE := (t.mono.zipIdx).filterMap fun (ei : ℤ × ℕ) ↦
    if ei.1 = 0 then none
    else
      let u := S.nodes.getD ei.2 (.cst 1)
      let p := upow u ei.1.natAbs
      some (if ei.1 < 0 then .inv p else p)
  let parts := parts ++ (if t.j = 0 then [] else [upow .x t.j]) ++
    (if t.dn = 0 then [] else [.inv (UE.hornerU (S.dns.getD t.dn [1]) .x)]) ++
    (if t.df = 0 then [] else [.inv (S.dfs.getD t.df (.cst 1))])
  match parts with
  | [] => .cst 1
  | p :: ps => ps.foldl (fun (acc : UE) (q : UE) ↦ .mul acc q) p

/-- The setup: the nodes, `Dₙ` (the product of the polynomial denominators to their
multiplicity less one; then to their multiplicity), the repeated non-polynomial denominators
to their multiplicity less one, the logarithms of all the denominators. -/
def setup (e : UE) : Setup :=
  let ns := e.nodes.eraseDups
  let ds := denM e
  let pd : List (CPoly ℚ × ℕ) := ds.filterMap fun d ↦
    (UE.polyOf d.1).bind fun p ↦
      if (CPoly.trim p).length ≥ 2 then some (CPoly.trim p, d.2) else none
  let dn1 := pd.foldl (fun (acc : CPoly ℚ) (pk : CPoly ℚ × ℕ) ↦
    CPoly.mul acc (cpow pk.1 (pk.2 - 1))) [1]
  let dn2 := pd.foldl (fun (acc : CPoly ℚ) (pk : CPoly ℚ × ℕ) ↦ CPoly.mul acc (cpow pk.1 pk.2)) [1]
  let dns : List (CPoly ℚ) := [[1]] ++ (if (CPoly.trim dn1).length ≥ 2 then [dn1] else []) ++
    (if dn2 != dn1 ∧ (CPoly.trim dn2).length ≥ 2 then [dn2] else [])
  let nd := ds.filter fun d ↦ (UE.polyOf d.1).isNone
  let dfs : List UE := [.cst 1] ++ ((nd.filter (·.2 ≥ 2)).take 2).map fun d ↦ upow d.1 (d.2 - 1)
  let logs : List UE := (ds.map (·.1)).take 6
  -- the indices of the roots of constants (no `x` below them)
  let L : List (ℕ × Option ℚ) := ns.filterMap fun n ↦ match n with
    | .root k a => if hasX a then none else
      some (k, match a with | .cst c => some c | _ => none)
    | _ => none
  ⟨primeFor L, primeFor L 8, ns, dns, dfs, logs⟩

/-- The largest number of unknowns of a stage. -/
def maxU : ℕ := 320

/-- The stages of the ansatz for `e`, with its setup. -/
def stagesOf (e : UE) : Setup × List (List Term) :=
  let S := setup e
  let kinds : List Bool := S.nodes.map fun n ↦ match n with | .root _ _ => true | _ => false
  let idx : List ℕ := S.nodes.map fun n ↦ match n with | .root k _ => k | _ => 2
  if S.nodes.length > 8 then (S, []) else
  (S, (stages S kinds idx).filter fun ts ↦ ts.length + S.logs.length ≤ maxU)

/-- **The proposal of one stage** (untrusted): `F` and the logarithms `cⱼ log Dⱼ`. -/
def propOf (e : UE) (S : Setup) (ts : List Term) : Option (UE × List (ℚ × UE)) := do
  let (qs, cs) ← solveStage e S ts
  let F : UE := (ts.zip qs).foldl (fun (acc : UE) (tq : Term × ℚ) ↦
    if tq.2 = 0 then acc else .add acc (.mul (.cst tq.2) (termU S tq.1))) (.cst 0)
  let Ls := ((S.logs.zip cs).filter (·.2 ≠ 0)).map fun uc ↦ (uc.2, uc.1)
  pure (F, Ls)

end AP

/-- **A proposal of the ansatz checked by `rtDecidePR`**, stage by stage: *elementary* when one
passes. -/
def apDecide (e : UE) : Option Bool :=
  let St := AP.stagesOf e
  St.2.findSome? fun ts ↦ (AP.propOf e St.1 ts).bind fun FL ↦ RTX.rtDecidePR FL.1 FL.2 e

theorem apDecide_ok : UOK apDecide := by
  intro e ans h
  obtain ⟨ts, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨FL, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact RTX.rtDecidePR_ok FL.1 FL.2 e ans h

end Uni
