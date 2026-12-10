import RischTragerBronstein.Mixed.MobOracle
import RischTragerBronstein.Mixed.MumChainProp

/-!
# The proposals for the oracle on the model (a118, untrusted)

At a candidate prime `p`: a simple root `r` of `ḡ` modulo `p`, the model `mobC f̄ r` (degree 5),
the roots of each component (distinct, `≠ r`, nonzero ordinates), the points
`(1/(x − r), w(x)/(x − r)³)` on the model, base points and the non-speciality certificate on the
model (`findBase`, `solveLam`), the base pair and the exact order of the class (a111's
`MCP.orderOf`), the chains (a111's `MCP.chainFor` on the model). `propose`: the first pair of
candidates with `m_p ∤ tC` whose chains pass `mobCheckC`. Nothing here is trusted.
-/

namespace Sup.MobP

open Sup.Cantor CPoly CPoly.Kron

/-- A candidate prime on the model. -/
structure CandM where
  p : ℕ
  r : ℕ
  rts : List (List ℕ)
  xs : List ℕ
  ys : List ℕ
  lam : List (List ℕ)
  fm : MP
  G0 : MCP.Div
  V0 : MP
  ord : ℕ

/-- The candidate at a prime `p` (all modulo `p`). -/
def candAtP (p : ℕ) [Fact p.Prime] (f : CPoly ℚ) (gZ : List ℤ) (cs : List MO.MComp) :
    Option CandM := do
  guard (!(p == 2) = true)
  guard (Jac.pIntL p f = true)
  let fp : CPoly (ZMod p) := f.map (Jac.ratMod p)
  guard (!(fp.length != 7 || fp.getD 6 0 == 0) = true)
  let gp := Jac.castL p gZ
  let r ← (List.range p).find? fun (r : ℕ) ↦
    evalC gp (r : ZMod p) == 0 && evalC (CPoly.deriv gp) (r : ZMod p) != 0 &&
      evalC fp (r : ZMod p) == 0
  let fmZ : CPoly (ZMod p) := MO.fmP p f r
  guard (!(fmZ.length != 6 || fmZ.getD 5 0 == 0 || !(CPoly.squarefreeCheck fmZ)) = true)
  let fm : MP := Cantor.trim (fmZ.toArray.map ZMod.val)
  let rts := cs.map fun c ↦ MP.rootsMod p c.1
  guard (!((List.zip rts cs).any (fun x ↦ x.1.length + 1 != x.2.1.length)) = true)
  guard (!(cs.any (fun c ↦ (c.1.getLastD 0) % (p : ℤ) == 0)) = true)
  guard ((cs.all fun c ↦ Jac.pIntL p c.2.1) = true)
  guard (!((List.zip rts cs).any (fun x ↦ x.1.any fun xr ↦
      xr % p == r % p || evalC ((x.2.2.1).map (Jac.ratMod p)) (xr : ZMod p) == 0)) = true)
  let pts : List (ℕ × ℕ × ℕ) := (List.zip rts cs).flatMap fun x ↦
    x.1.map fun xr ↦
      let xz : ZMod p := (xr : ZMod p)
      let tz : ZMod p := (xz - (r : ZMod p))⁻¹
      let wz : ZMod p := evalC ((x.2.2.1).map (Jac.ratMod p)) xz
      ((tz.val), (wz * tz ^ 3).val, x.2.2.2)
  guard (!((pts.map (·.1)).eraseDups.length != pts.length) = true)
  guard (!((rts.flatten).eraseDups.length != rts.flatten.length) = true)
  let (xsZ, ysZ) ← Sup.findBase fmZ 2 2 (pts.map fun x ↦ (x.1 : ZMod p))
  let lamZ ← Sup.solveLam 5 2 2 xsZ ysZ (-1 : ZMod p)
  let U0 := MP.prodPowsN p (pts.map fun x ↦ (x.1, x.2.2))
  let Ub := MP.prodPowsN p (pts.map fun x ↦ (x.1, max x.2.2 1))
  let maxe := pts.foldl (fun a x ↦ max a x.2.2) 1
  let V0 := MP.newton p fm Ub (MP.interp p (pts.map fun x ↦ (x.1, x.2.1))) (MP.log2up maxe + 1)
  let G0 : MCP.Div := (U0, (divMod p V0 U0).2)
  let ord ← MCP.orderOf p 2 fm (MCP.reduce p 2 fm G0)
  some ⟨p, r, rts, xsZ.map ZMod.val, ysZ.map ZMod.val, lamZ.map (List.map ZMod.val), fm, G0, V0,
    ord⟩

/-- The candidate at `p`. -/
def candAt (f : CPoly ℚ) (gZ : List ℤ) (cs : List MO.MComp) (p : ℕ) : Option CandM :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    candAtP p f gZ cs
  else none

def primeOf (c : CandM) : Option MO.MobPrime := do
  let steps ← MCP.chainFor c.p 2 c.fm c.G0 c.ord
  some ⟨⟨c.p, c.rts, c.xs, c.ys, c.p - 1, c.lam, 0, [], [], [], [], []⟩, c.r, c.V0.toList, steps⟩

def tryPair (f : CPoly ℚ) (gZ : List ℤ) (cs : List MO.MComp) (P Q : CandM) :
    Option (MO.MobPrime × MO.MobPrime × List MO.CStepN) := do
  let t := MO.tC P.ord P.p Q.ord Q.p
  guard (!(t % P.ord == 0) = true)
  let Pp ← primeOf P
  let Pq ← primeOf Q
  let ns ← MCP.chainFor P.p 2 P.fm P.G0 t
  if MO.mobCheckC f gZ cs Pp Pq ns then some (Pp, Pq, ns) else none

/-- **The proposal**: the candidates in the order of `ps` (at most `np`), each new one paired with
the earlier ones (both orders). -/
def propose (f : CPoly ℚ) (gZ : List ℤ) (cs : List MO.MComp) (ps : List ℕ) (np : ℕ) :
    Option (MO.MobPrime × MO.MobPrime × List MO.CStepN) :=
  let rec go : List ℕ → ℕ → List CandM → Option (MO.MobPrime × MO.MobPrime × List MO.CStepN)
    | [], _, _ => none
    | _, 0, _ => none
    | p :: ps, n + 1, seen =>
      match candAt f gZ cs p with
      | none => go ps (n + 1) seen
      | some Q =>
        match seen.findSome? (fun P ↦ (tryPair f gZ cs P Q).orElse fun _ ↦ tryPair f gZ cs Q P) with
        | some c => some c
        | none => go ps n (seen ++ [Q])
  go ps np []

end Sup.MobP
