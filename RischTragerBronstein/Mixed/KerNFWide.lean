import RischTragerBronstein.Algebraic.SupKerNF

/-!
# The multimodular kernel with more primes (a186, untrusted)

`Sup.KerNF.kerNF` lifts the first relation among columns over `ℚ[θ]/(M)` from at most 32 primes of
31 bits (about 990 bits). The Hermite systems of the front ends after a quotient or a Möbius change
can have solutions beyond that (coefficients of 40 digits in a system of 36 rows), the proposal
fails and the callers fall back on the exact elimination over the field, which takes tens of
seconds. `kerNFn np` is the same loop on `np` primes; `kerNFw` uses the whole list (98 primes,
about 3000 bits). Nothing is proved and nothing needs to be: the callers check every proposal.
-/

namespace Sup.KerNF

/-- `Sup.KerNF.kerNF` with at most `np` primes of `bigPs` (the same proposal when `kerNF` gives one:
the loop is the same). -/
def kerNFn (np : ℕ) (M : CPoly ℚ) [Fact (Irreducible (CPoly.toPoly M))] (cols : List (CPoly (NFC.NF M))) : Option (List (NFC.NF M)) := Id.run do
  let d := M.length - 1
  if d == 0 || cols.isEmpty then return none
  let colsQ : Array (Array (CPoly ℚ)) :=
    cols.toArray.map fun v ↦ v.toArray.map fun x ↦ x.1
  let L := colsQ.foldl (fun m v ↦ max m v.size) 0
  let mut acc : Option (ℕ × ℕ × Array ℕ) := none   -- (f, Q, residues)
  let mut prev : Option (Array ℚ) := none
  for q in bigPs.take np do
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

/-- The kernel proposal on all the primes of `bigPs`. -/
def kerNFw (M : CPoly ℚ) [Fact (Irreducible (CPoly.toPoly M))] (cols : List (CPoly (NFC.NF M))) :
    Option (List (NFC.NF M)) := kerNFn bigPs.length M cols

end Sup.KerNF
