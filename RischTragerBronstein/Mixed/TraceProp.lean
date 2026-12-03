import RischTragerBronstein.Mixed.ConstPointProp

/-!
# A rational pole by a trace (a108): the untrusted proposals

Nothing here is proved; every output is checked by `TC.nsCert` (`ConstTrace.lean`).

* `TP.derivZ`: the derivative of an integer polynomial;
* `TP.certNS B S_k g`: the first odd prime `p < B` with a simple root `r` of `S_k` modulo `p` where
  `g` is a nonzero non-square (Euler's criterion), `(p, r)`.
-/

namespace Sup.TP

/-- The derivative of an integer polynomial (constant coefficient first). -/
def derivZ (a : List ℤ) : List ℤ :=
  (List.range (a.length - 1)).map fun i ↦ ((i + 1 : ℕ) : ℤ) * a.getD (i + 1) 0

/-- **The certificate of a non-square** (untrusted): `(p, r)`, `r` a simple root of `S_k`
modulo the odd prime `p < B`, `g(r)` a nonzero non-square modulo `p`. -/
def certNS (B : ℕ) (SZ gZ : List ℤ) : Option (ℕ × ℕ) :=
  let dS := derivZ SZ
  (primesBelow B).findSome? fun (p : ℕ) ↦
    if p ≤ 2 then none else
    if SZ.getLastD 0 % (p : ℤ) == 0 then none else
    (List.range p).findSome? fun r ↦
      if PP.evalModP p SZ r == 0 && PP.evalModP p dS r != 0 then
        let g := PP.evalModP p gZ r
        if g != 0 && Cantor.powMod p g (p / 2) != 1 then some (p, r) else none
      else none

end Sup.TP
