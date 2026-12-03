import RischTragerBronstein.Mixed.ConstCurveFast

/-!
# The data of the tower front end (untrusted)

`PQ.build f D`: for `y² = f` and the poles of `D` (its part prime to `f`), the orbits of poles
whose roots and ordinates lie in `ℚ(√d)` for one squarefree integer `d` (factors of degree at
most 2 over `ℚ`), the field `ℚ[θ]/(M₂)` of the other poles and their ordinates (`PF.buildField`,
degree at most 8), and a prime `p` where `ℚ[θ]/(M₂)` has a reduction (`nfRedAt`) and `d` is not
a square modulo `p` (the certificate `nsqCert` of `TowerField.lean`). Nothing here is trusted:
`supPtsQ` checks the field, the certificate, the roots and the ordinates.
-/

open Polynomial CPoly CPoly.Kron EllQuad NFC

namespace Sup.PQ

/-- The squarefree integer in the square class of a nonzero rational (trial division). -/
def sqfreeInt (q : ℚ) : ℤ := Id.run do
  let n : ℤ := q.num * q.den
  let mut m : ℕ := n.natAbs
  let mut r : ℕ := 1
  let mut k : ℕ := 2
  while k * k ≤ m do
    if m % (k * k) == 0 then
      m := m / (k * k)
    else if m % k == 0 then
      r := r * k
      m := m / k
      k := k + 1
    else
      k := k + 1
  return (if n < 0 then -1 else 1) * ((r * m : ℕ) : ℤ)

/-- Arithmetic in `ℚ(√d)` on pairs. -/
def mulD (d : ℚ) (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 * y.1 + d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- `f(a + b√d)`. -/
def evalD (d : ℚ) (f : CPoly ℚ) (x : ℚ × ℚ) : ℚ × ℚ :=
  f.foldr (fun c acc ↦ let m := mulD d x acc; (m.1 + c, m.2)) (0, 0)

/-- A square root in `ℚ(√d)`. -/
def sqrtD (d : ℚ) (z : ℚ × ℚ) : Option (ℚ × ℚ) :=
  if z.2 = 0 then
    match EllAlgo.qsqrt z.1 with
    | some s => some (s, 0)
    | none => (EllAlgo.qsqrt (z.1 / d)).map fun t ↦ (0, t)
  else
    match EllAlgo.qsqrt (z.1 * z.1 - d * z.2 * z.2) with
    | none => none
    | some r =>
      [(z.1 + r) / 2, (z.1 - r) / 2].findSome? fun X ↦
        (EllAlgo.qsqrt X).bind fun s ↦
          if s = 0 then none else
          let t := z.2 / (2 * s)
          if mulD d (s, t) (s, t) = z then some (s, t) else none

/-- The roots of a factor of degree 1 or 2 in `ℚ(√d)` (`none` otherwise). -/
def rootsD (d : ℚ) (F : CPoly ℚ) : Option (List (ℚ × ℚ)) :=
  match CPoly.trim F with
  | [c0, c1] => if c1 = 0 then none else some [(-c0 / c1, 0)]
  | [c0, c1, c2] =>
    if c2 = 0 then none else
    let Δ := c1 * c1 - 4 * c0 * c2
    (EllAlgo.qsqrt (Δ / d)).bind fun t ↦
      if t = 0 then none else
      some [(-c1 / (2 * c2), t / (2 * c2)), (-c1 / (2 * c2), -t / (2 * c2))]
  | _ => none

/-- The candidate `d` of a factor: the square class of `f` at a rational root, of the
discriminant for a quadratic factor. -/
def candD (f F : CPoly ℚ) : Option ℤ :=
  match CPoly.trim F with
  | [c0, c1] =>
    if c1 = 0 then none else
    let v := Kron.evalC f (-c0 / c1)
    if v = 0 || (EllAlgo.qsqrt v).isSome then none else some (sqfreeInt v)
  | [c0, c1, c2] =>
    let Δ := c1 * c1 - 4 * c0 * c2
    if Δ = 0 then none else some (sqfreeInt Δ)
  | _ => none

/-- The roots and ordinates of a factor in `ℚ(√d)`, when they all lie there. -/
def ptsD (d : ℚ) (f F : CPoly ℚ) : Option (List ((ℚ × ℚ) × (ℚ × ℚ))) :=
  (rootsD d F).bind fun rs ↦ rs.mapM fun r ↦ (sqrtD d (evalD d f r)).map fun b ↦ (r, b)

/-- A prime `p < 5000` for `nsqCert`: `ℚ[θ]/(M₂)` has a reduction there and `d` is not a square
modulo `p`. -/
def certPrime (M2 : CPoly ℚ) (d : ℤ) : Option ℕ :=
  (List.range 5000).find? fun p ↦
    p.Prime && p != 2 && d % p != 0 &&
      (List.range p).all (fun x ↦ ((x : ℤ) * x - d) % p != 0) &&
      (nfRedAt (M := M2) (M2.map Rat.num) p).isSome

/-- **The data of the tower front end** (untrusted): `(M₂, d, p, roots, ordinates)`, the roots and
ordinates as pairs of representatives of their two parts. -/
def build (f D : CPoly ℚ) :
    Option (CPoly ℚ × ℚ × ℕ × List (CPoly ℚ × CPoly ℚ) × List (CPoly ℚ × CPoly ℚ)) := do
  let S := sqfreePart (CPoly.trim (Jac.nbPartK f D))
  if (CPoly.trim S).length ≤ 1 then none
  let facs := (← ZFB.factorZB (toZP S)).map fun Fz ↦ Fz.map fun a : ℤ ↦ (a : ℚ)
  let d : ℤ ← facs.findSome? (candD f)
  let dq : ℚ := d
  let one := facs.filterMap fun F ↦ (ptsD dq f F).map fun ps ↦ (F, ps)
  let two := facs.filter fun F ↦ !(one.any fun o ↦ o.1 == F)
  if two.isEmpty then none
  let D2 := two.foldl CPoly.mul [1]
  let (M2, rts2, ods2) ← PF.buildField 8 f D2
  let pc ← certPrime M2 d
  let pts1 := one.flatMap fun o ↦ o.2
  pure (M2, dq, pc,
    pts1.map (fun q ↦ ([q.1.1], [q.1.2])) ++ rts2.map (fun r ↦ (r, [])),
    pts1.map (fun q ↦ ([q.2.1], [q.2.2])) ++ ods2.map (fun o ↦ (o, [])))

end Sup.PQ
