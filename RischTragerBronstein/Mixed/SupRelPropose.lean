import RischTragerBronstein.Mixed.SupLogProd
import RischTragerBronstein.Mixed.SupOrdHint
import RischTragerBronstein.Algebraic.SupKerNF
import RischTragerBronstein.Mixed.KerNFWide

/-!
# Proposals of small principal divisors on the points of a front end (a186, untrusted)

On the points `P_q` (`q < m n`, the fibres of `m` values of `x`) of a superelliptic front end the
residue divisors `Γⱼ` have large multiplicities, while the points often carry principal divisors of
very small degree (three collinear points, the fibres themselves). This file proposes

* a list of effective divisors `λₖ` on the points with a relation `csₖ` of the columns
  `colsNH f n d (λₖ) (deg λₖ)` (so `λₖ − (deg λₖ)∞` is the divisor of a function `Wₖ`), and
* for each `Γⱼ` a small effective divisor `Rⱼ` and integers `eⱼₖ` with `Γⱼ = Rⱼ + ∑ₖ eⱼₖ λₖ`.

Nothing here is trusted: the decider `superLogDecideP` (`Mixed/SupLogProd.lean`) checks every
relation with `relOK` and every identity, and its specification holds for every proposal.

The search: every effective divisor of degree `≤ D` (`D ≤ 4`, at most about 4000 candidates)
without a complete fibre is tested with a quick test (principal modulo two primes), the survivors
with `ker` and `relOK`; the `Γⱼ` are reduced by a descent on the convex cost "degree of the
effective representative modulo the fibres".
-/

open CPoly

namespace Sup

namespace RelP

/-- The vectors of length `r` and sum `≤ D`. -/
def enumV : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | r + 1, D => (List.range (D + 1)).flatMap fun c ↦ (enumV r (D - c)).map (c :: ·)

/-- The largest degree `D ≤ 4` with at most about `cap` candidates on `r` points. -/
def maxDeg (r cap : ℕ) : ℕ :=
  ((List.range 5).reverse.find? fun D ↦ decide (Nat.choose (r + D) D ≤ cap)).getD 0

/-- The degree of the effective representative of `v` modulo the fibres (`n` points each). -/
def cost (n : ℕ) (v : Array Int) : Int := Id.run do
  let m := v.size / n
  let mut c : Int := 0
  for i in [0:m] do
    let mut s : Int := 0
    let mut mn : Int := v[i * n]!
    for k in [0:n] do
      let x := v[i * n + k]!
      s := s + x
      if x < mn then mn := x
    c := c + (s - n * mn)
  return c

/-- `v − t g`. -/
def axpy (v : Array Int) (t : Int) (g : Array Int) : Array Int :=
  (Array.range v.size).map fun i ↦ v[i]! - t * g[i]!

/-- Descent on `cost`: `v₀ = v + ∑ eₖ gₖ`. -/
def descend (n : ℕ) (gens : Array (Array Int)) (v0 : Array Int) : Array Int × Array Int :=
  Id.run do
    let mut v := v0
    let mut e : Array Int := Array.replicate gens.size 0
    let mut c := cost n v
    for _ in [0:12] do
      let mut changed := false
      for k in [0:gens.size] do
        let g := gens[k]!
        for sh in [0:16] do
          let step : Int := (2 : Int) ^ (15 - sh)
          for sgn in [(1 : Int), -1] do
            for _ in [0:4] do
              let v' := axpy v (sgn * step) g
              let c' := cost n v'
              if c' < c then
                v := v'
                c := c'
                e := e.modify k (· + sgn * step)
                changed := true
      if !changed then break
    return (v, e)

/-- The effective representative modulo the fibres and the multiples of the fibres removed. -/
def normFib (n : ℕ) (v : Array Int) : Array Int × Array Int := Id.run do
  let m := v.size / n
  let mut w := v
  let mut cf : Array Int := Array.replicate m 0
  for i in [0:m] do
    let mut mn : Int := v[i * n]!
    for k in [0:n] do
      if v[i * n + k]! < mn then mn := v[i * n + k]!
    cf := cf.set! i mn
    for k in [0:n] do
      w := w.set! (i * n + k) (v[i * n + k]! - mn)
  return (w, cf)

end RelP

variable {F : Type} [Field F] [DecidableEq F]

/-- **The proposal** (untrusted). `quick` is a necessary test for "the divisor is principal"
(it may accept too much: the survivors are checked with `ker` and `relOK`); `pts` are the points
in the order of `ptA`, `ptB` (fibre `q / n`), `mqs` the multiplicities of the divisors `Γⱼ`.
Returns the relations `(λₖ, csₖ)` and, for each `Γⱼ`, `(Rⱼ, eⱼ)`. -/
def relPropose (ker : List (CPoly F) → Option (List F)) (quick : List ℕ → Bool) (cap : ℕ)
    (f : CPoly F) (n : ℕ) (pts : List (F × F)) (mqs : List (List ℕ)) :
    List (List ℕ × List F) × List (List ℕ × List ℤ) := Id.run do
  let d := f.length - 1
  let r := pts.length
  let none' : List (List ℕ × List F) × List (List ℕ × List ℤ) := ([], mqs.map fun v ↦ (v, []))
  if n = 0 ∨ r = 0 ∨ r % n ≠ 0 then return none'
  -- nothing to do when every divisor is already small
  if mqs.all fun v ↦ decide (v.sum ≤ 2 * (d + n)) then return none'
  let m := r / n
  let rel (lam : List ℕ) : Option (List F) :=
    let cols := colsNH f n d (List.zipWith (fun p (k : ℕ) ↦ (p.1, p.2, 1 * k)) pts lam)
      (1 * lam.sum)
    match ker cols with
    | some cs => if relOK cols cs then some cs else none
    | none => none
  -- the candidates: no complete fibre, degree at least 2, smallest degrees first
  let D := RelP.maxDeg r cap
  let cands := ((RelP.enumV r D).filter fun v ↦ decide (2 ≤ v.sum) &&
    (List.range m).all fun i ↦ (List.range n).any fun k ↦ v.getD (i * n + k) 0 == 0).mergeSort
      fun u w ↦ decide (u.sum ≤ w.sum)
  let mut gens : Array (List ℕ × List F) := #[]
  -- at most 80 exact tests: a quick test that accepts too much must not cost thousands of them
  let mut nex := 0
  for v in cands do
    if gens.size ≥ 64 || nex ≥ 80 then break
    -- a candidate that contains a relation already found brings nothing new to the descent
    if gens.any fun g ↦ (List.zipWith (fun (x y : ℕ) ↦ decide (y ≤ x)) v g.1).all id then continue
    if quick v then
      nex := nex + 1
      match rel v with
      | some cs => gens := gens.push (v, cs)
      | none => pure ()
  if gens.isEmpty then return none'
  -- the descent, component by component
  let run (gens : Array (List ℕ × List F)) : Array (Array Int × Array Int × Array Int) :=
    let gv : Array (Array Int) := gens.map fun g ↦ (g.1.map fun (k : ℕ) ↦ (k : Int)).toArray
    (mqs.map fun v ↦
      let v0 : Array Int := ((List.range r).map fun q ↦ ((v.getD q 0 : ℕ) : Int)).toArray
      let (v1, e) := RelP.descend n gv v0
      let (w, cf) := RelP.normFib n v1
      (w, e, cf)).toArray
  let mut res := run gens
  -- second phase: a multiple of what is left (primitive part) may be principal (torsion points)
  for _ in [0:2] do
    let mut added := false
    for (w, _, _) in res do
      let wl := w.toList.map Int.toNat
      if wl.sum ≥ 2 then
        let g := wl.foldl Nat.gcd 0
        let v := wl.map (· / g)
        let dv := v.sum
        if gens.any fun t ↦ decide (t.1.map (· * (v.sum)) = v.map (· * (t.1.sum))) then continue
        for k in [1:24 / dv + 1] do
          let kv := v.map (· * k)
          if kv.sum ≥ 2 && quick kv then
            match rel kv with
            | some cs =>
              gens := gens.push (kv, cs)
              added := true
              break
            | none => pure ()
    if !added then break
    res := run gens
  let mut used : Array Bool := Array.replicate gens.size false
  let mut usedF : Array Bool := Array.replicate m false
  for (_, e, cf) in res do
    for k in [0:gens.size] do
      if e[k]! ≠ 0 then used := used.set! k true
    for i in [0:m] do
      if cf[i]! ≠ 0 then usedF := usedF.set! i true
  -- the fibres that are used
  let mut fibs : Array (ℕ × List ℕ × List F) := #[]
  for i in [0:m] do
    if usedF[i]! then
      let lam := (List.range r).map fun q ↦ if q / n = i then 1 else 0
      match rel lam with
      | some cs => fibs := fibs.push (i, lam, cs)
      | none => return none'
  let ks := (List.range gens.size).filter fun k ↦ used[k]!
  let rels : List (List ℕ × List F) :=
    (ks.map fun k ↦ gens[k]!) ++ fibs.toList.map fun t ↦ t.2
  let comps : List (List ℕ × List ℤ) := res.toList.map fun (w, e, cf) ↦
    (w.toList.map Int.toNat, (ks.map fun k ↦ e[k]!) ++ fibs.toList.map fun t ↦ cf[t.1]!)
  return (rels, comps)

/-- The quick tests over a number field (data, computed once): "principal modulo `p`" for the
first two primes of `redPs` with a reduction that is defined and injective on the points. -/
def relQuickNF {M : CPoly ℚ} (f : CPoly (NFC.NF M)) (n : ℕ) (pts : List (NFC.NF M × NFC.NF M)) :
    List (List ℕ → Bool) :=
  let d := f.length - 1
  (redPs.filterMap fun p ↦
    if hp : p.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      match nfRedAt (M := M) (M.map Rat.num) p with
      | some R =>
        if f.all R.ok && pts.all (fun q ↦ R.ok q.1 && R.ok q.2 && R.red q.2 != 0) &&
            ((pts.map fun q ↦ (R.red q.1, R.red q.2)).Nodup : Bool) then
          let fp := f.map R.red
          let pp := pts.map fun q ↦ (R.red q.1, R.red q.2)
          some fun (lam : List ℕ) ↦
            kerTest p (colsNH fp n d
              ((List.zipWith (fun (q : ZMod p × ZMod p) (k : ℕ) ↦ (q.1, q.2, k)) pp lam).filter
                fun q ↦ decide (q.2.2 ≠ 0)) lam.sum)
        else none
      | none => none
    else none).take 2

/-- **The proposal over a number field.** -/
def relProposeNF (M : CPoly ℚ) [Fact (Irreducible (toPoly M))]
    (ker : List (CPoly (NFC.NF M)) → Option (List (NFC.NF M))) (f : CPoly (NFC.NF M)) (n : ℕ)
    (pts : List (NFC.NF M × NFC.NF M)) (mqs : List (List ℕ)) :
    List (List ℕ × List (NFC.NF M)) × List (List ℕ × List ℤ) :=
  -- nothing to do when every divisor is already small (before any reduction is computed)
  if mqs.all fun v ↦ decide (v.sum ≤ 2 * (f.length - 1 + n)) then ([], mqs.map fun v ↦ (v, []))
  else
    let tests := relQuickNF f n pts
    -- without a test modulo a prime every candidate would be tested exactly
    if tests.isEmpty then ([], mqs.map fun v ↦ (v, [])) else
    let r := relPropose ker (fun lam ↦ tests.all fun t ↦ t lam) 4000 f n pts mqs
    -- the relations are used only when they make every divisor small: a partial reduction
    -- (degree 24 to 20, with larger multiplicities) costs more than the reduction to one point
    -- of `Mixed/TorsReduce.lean` on the divisor as it stands
    if r.2.all fun c ↦ decide (c.1.sum ≤ 2 * (f.length - 1 + n)) then r
    else ([], mqs.map fun v ↦ (v, []))

/-- The proposer of the front ends over a number field; the second kernel is the multimodular
kernel on all its primes (`Mixed/KerNFWide.lean`). -/
instance relProposerNF (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] :
    RelProposer (NFC.NF M) :=
  ⟨fun f n pts mqs ↦ relProposeNF M (Sup.KerNF.kerNF M) f n pts mqs, Sup.KerNF.kerNFw M⟩

end Sup
