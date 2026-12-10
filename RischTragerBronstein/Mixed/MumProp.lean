import RischTragerBronstein.Mixed.MumSound

/-!
# The proposals for the Mumford torsion check (a109, untrusted)

For each candidate prime `p` (`MP.atPrime`): the roots of each component modulo `p` by trial (all
`deg uₖ` of them, distinct, else the prime is skipped), base points and the non-speciality
certificate (`findBase`, `solveLam`), the order `m` of the reduced class by Cantor's algorithm
(`Cantor.order`), the branch `V` modulo `U = ∏ (x − r)^{m mₖ}` by Newton's iteration from the
Lagrange interpolant of the ordinates, and `(A, B)` by the extended Euclidean algorithm on
`(U, V)` stopped at the first remainder of degree `≤ T/2`. `MP.propose` takes the first good
primes, a pair whose orders are incompatible (`m_p ∤ t`), the branch `Vₜ` for the negative test.
Nothing here is trusted: `mumCheck` checks it all.
-/

namespace Sup.MP

open Sup.Cantor

/-- `a mod p` as a natural number. -/
def ratN (p : ℕ) (c : ℚ) : ℕ :=
  let n := c.num % (p : ℤ)
  let d := c.den % p
  (n.toNat * Cantor.inv p d) % p

def polyN (p : ℕ) (c : List ℚ) : MP := Cantor.trim (c.toArray.map (ratN p))
def polyZ (p : ℕ) (c : List ℤ) : MP := Cantor.trim (c.toArray.map fun a ↦ (a % (p : ℤ)).toNat)

def evalN (p : ℕ) (a : MP) (x : ℕ) : ℕ := a.foldr (fun c acc ↦ (c + x * acc) % p) 0

/-- `∏ (x − r)^e`. -/
def prodPowsN (p : ℕ) (rs : List (ℕ × ℕ)) : MP :=
  rs.foldl (fun acc re ↦ (List.range re.2).foldl (fun a _ ↦ mul p a #[(p - re.1 % p) % p, 1]) acc)
    #[1]

/-- The Lagrange interpolant of `(rᵢ, sᵢ)`. -/
def interp (p : ℕ) (pts : List (ℕ × ℕ)) : MP :=
  pts.foldl (fun acc pt ↦
    let others := pts.filter (fun q ↦ q.1 != pt.1)
    let num := others.foldl (fun a q ↦ mul p a #[(p - q.1 % p) % p, 1]) #[1]
    let den := others.foldl (fun a q ↦ a * ((pt.1 + p - q.1 % p) % p) % p) 1
    add p acc (num.map fun c ↦ c * pt.2 % p * inv p den % p)) #[]

/-- `V` with `V² ≡ f` modulo `U`, by Newton from `V₀`. -/
def newton (p : ℕ) (f U V0 : MP) (iters : ℕ) : MP :=
  (List.range iters).foldl (fun V _ ↦
    let x := xgcd p V U
    let Vi := x.2.1
    let w := (divMod p (add p (mul p V V) f) U).2
    let h := (divMod p (mul p w Vi) U).2
    h.map fun c ↦ c * inv p 2 % p) ((divMod p V0 U).2)

def log2up (n : ℕ) : ℕ := (List.range 64).find? (fun k ↦ n ≤ 2 ^ k) |>.getD 64

/-- `(A, B)`: the first remainder `rᵢ = sᵢ U + tᵢ V` with `2 deg rᵢ ≤ T`, `A = rᵢ`, `B = −tᵢ`. -/
def euclidAB (p : ℕ) (U V : MP) (T : ℕ) : MP × MP :=
  let rec go : ℕ → MP × MP × MP × MP → MP × MP
    | 0, x => (x.2.1, x.2.2.2.map fun c ↦ (p - c) % p)
    | fuel + 1, (r0, r1, t0, t1) =>
      if 2 * (r1.size - 1) ≤ T || r1.size == 0 then (r1, t1.map fun c ↦ (p - c) % p) else
      let qr := divMod p r0 r1
      go fuel (r1, qr.2, t1, sub p t0 (mul p qr.1 t1))
  go (U.size + 2) (U, (divMod p V U).2, #[], #[1])

/-- The roots of `u` modulo `p` by trial. -/
def rootsMod (p : ℕ) (u : List ℤ) : List ℕ :=
  let a := polyZ p u
  (List.range p).filter fun r ↦ evalN p a r == 0

/-- The reduced points `(r, w(r), m)` and the roots per component, if every component splits
modulo `p` into distinct roots with nonzero ordinates. -/
def ptsAt (f : CPoly ℚ) (cs : List MO.MComp) (p : ℕ) :
    Option (List (List ℕ) × List (ℕ × ℕ × ℕ)) :=
  if !(Nat.Prime p) || p == 2 then none else
  let fN := polyN p f
  if fN.size != f.length then none else
  let rts := cs.map fun c ↦ rootsMod p c.1
  if (List.zip rts cs).any (fun x ↦ x.1.length + 1 != x.2.1.length) then none else
  if cs.any (fun c ↦ (c.1.getLastD 0) % (p : ℤ) == 0) then none else
  let pts : List (ℕ × ℕ × ℕ) := (List.zip rts cs).flatMap fun x ↦
    x.1.map fun r ↦ (r, evalN p (polyN p x.2.2.1) r, x.2.2.2)
  if pts.any (fun x ↦ x.2.1 == 0) then none else
  if (pts.map (·.1)).eraseDups.length != pts.length then none else
  some (rts, pts)

/-- The base points and certificate at `p` (`findBase`, `solveLam`). -/
def baseAt (f : CPoly ℚ) (p : ℕ) (avoid : List ℕ) :
    Option (List ℕ × List ℕ × List (List ℕ)) :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    let d := f.length - 1
    let g := ((2 - 1) * (d - 1) + 1) / 2
    let fr : CPoly (ZMod p) := f.map (Jac.ratMod p)
    match findBase fr 2 g (avoid.map fun r : ℕ ↦ (r : ZMod p)) with
    | some (xs, ys) =>
      (solveLam d 2 g xs ys (-1 : ZMod p)).map fun lam ↦
        (xs.map ZMod.val, ys.map ZMod.val, lam.map (List.map ZMod.val))
    | none => none
  else none

/-- A candidate prime: the points, the base data, the order (at most `maxOrd`). -/
structure Cand where
  p : ℕ
  rts : List (List ℕ)
  pts : List (ℕ × ℕ × ℕ)
  xs : List ℕ
  ys : List ℕ
  lam : List (List ℕ)
  m : ℕ

def candAt (f : CPoly ℚ) (cs : List MO.MComp) (maxOrd p : ℕ) : Option Cand :=
  match ptsAt f cs p with
  | none => none
  | some (rts, pts) =>
    match baseAt f p (pts.map (·.1)) with
    | none => none
    | some (xs, ys, lam) =>
      (Cantor.order p (polyN p f).toList pts maxOrd).map fun m ↦ ⟨p, rts, pts, xs, ys, lam, m⟩

/-- The branch modulo `∏ (x − r)^{e m}`. -/
def branchAt (f : CPoly ℚ) (c : Cand) (e : ℕ) : MP × MP :=
  let p := c.p
  let U := prodPowsN p (c.pts.map fun x ↦ (x.1, e * x.2.2))
  let maxe := c.pts.foldl (fun a x ↦ max a (e * x.2.2)) 1
  let V := newton p (polyN p f) U (interp p (c.pts.map fun x ↦ (x.1, x.2.1))) (log2up maxe + 1)
  (U, V)

/-- The full data at a prime, with the Mumford certificate of `m Γ̄`. -/
def mprimeOf (f : CPoly ℚ) (c : Cand) : MO.MPrime :=
  let UV := branchAt f c c.m
  let T := c.m * c.pts.foldl (fun a x ↦ a + x.2.2) 0
  let AB := euclidAB c.p UV.1 UV.2 T
  let fN := polyN c.p f
  let Q1 := (divMod c.p (sub c.p (mul c.p UV.2 UV.2) fN) UV.1).1
  let Q2 := (divMod c.p (add c.p AB.1 (mul c.p AB.2 UV.2)) UV.1).1
  ⟨c.p, c.rts, c.xs, c.ys, c.p - 1, c.lam, c.m, UV.2.toList, AB.1.toList, AB.2.toList,
    Q1.toList, Q2.toList⟩

/-- **The proposal**: among the first `np` candidates of `ps`, the pair `(p, q)` of smallest
`m_p + m_q` with `m_p ∤ t` and `t ∑ mₖ ≤ tMax`; the branch `Vₜ` at `p`. -/
def propose (f : CPoly ℚ) (cs : List MO.MComp) (ps : List ℕ) (np maxOrd tMax : ℕ) :
    Option (MO.MPrime × MO.MPrime × List ℕ) :=
  let cands := (ps.filterMap (candAt f cs maxOrd)).take np
  let tot := fun (c : Cand) ↦ c.pts.foldl (fun a x ↦ a + x.2.2) 0
  let pairs := cands.flatMap fun P ↦ cands.filterMap fun Q ↦
    if P.p == Q.p then none else
    let t := Nat.gcd (P.m * P.p ^ (P.m + Q.m)) (Q.m * Q.p ^ (P.m + Q.m))
    if t % P.m != 0 && t * tot P ≤ tMax then some (P, Q, t) else none
  match pairs.foldl (fun (b : Option (Cand × Cand × ℕ)) x ↦
      match b with
      | none => some x
      | some y => if x.1.m + x.2.1.m < y.1.m + y.2.1.m then some x else some y) none with
  | none => none
  | some (P, Q, t) => some (mprimeOf f P, mprimeOf f Q, (branchAt f P t).2.toList)

end Sup.MP
