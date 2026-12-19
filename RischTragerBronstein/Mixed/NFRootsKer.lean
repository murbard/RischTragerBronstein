import RischTragerBronstein.Algebraic.NFRootsZ
import RischTragerBronstein.Algebraic.SupKerNF
import RischTragerBronstein.Algebraic.SupTorsRed

/-!
# Roots in a number field: the root of a norm factor by a kernel (a186, untrusted)

`NFC.rootsInZ` (Trager's norm method on Zassenhaus factors) reads the root that belongs to a factor
`Mz` of the norm from `gcd(g, Mz(X − s θ))`, a Euclidean algorithm over `ℚ[θ]/(f)` with rational
coefficients: nearly all the time of the root finder. Here the common factor `X − α` is read from a
relation of the columns `g Xⁱ` (`i < deg h − 1`), `h Xʲ` (`j < deg g − 1`), `h = Mz(X − s θ)`,
truncated below degree 2 — the multimodular `Sup.KerNF.kerNF` — and the candidate is kept only if
`g(α) = 0 = h(α)`; otherwise the factor is treated by the gcd as before, so no root of
`rootsInZ` is lost. Like `rootsInZ`, this only produces candidates (`Sup.nfRoots`: the callers check them).
-/

open CPoly CPoly.Kron

namespace NFC

variable (f : CPoly ℚ) [hf : Fact (Irreducible (toPoly f))]

/-- The roots read off the factors of the norm: by one kernel each, and by the gcd of
`rootsFromNZ` for a factor whose kernel gives no root of `g` (no proposal, or no root there). -/
def rootsFromNK (g : CPoly (NF f)) (s : ℚ) (N : CPoly ℚ) : List (NF f) :=
  (ZF.factorZ (toZP N)).filterMap fun Mz ↦
    let M : CPoly ℚ := Mz.map fun a : ℤ ↦ (a : ℚ)
    let h0 := shiftQ f M ((s : NF f) * gen f)
    let h := trim h0
    let m := g.length - 1
    let n := h.length - 1
    let full : List (CPoly (NF f)) :=
      ((List.range (n - 1)).map fun i ↦ List.replicate i 0 ++ g) ++
        (List.range (m - 1)).map fun j ↦ List.replicate j 0 ++ h
    let G : CPoly (NF f) :=
      if n = 1 then h
      else if m = 1 then g
      else
        match Sup.KerNF.kerNF f (full.map fun v ↦ v.drop 2) with
        | some cs => trim (Sup.lcombK cs full)
        | none => []
    let α := -(G.getD 0 0) / G.getD 1 1
    if G.length = 2 ∧ evalC g α = 0 ∧ evalC h α = 0 then some α
    else
      let G := trim (egcd g h0).1
      if degT G = 1 then some (-(G.getD 0 0) / G.getD 1 0) else none

/-- The roots of `g` in `K`: `rootsInZ` with `rootsFromNK`. -/
def rootsInK (g : CPoly (NF f)) : Option (List (NF f)) :=
  let g := trim g
  let try_ (t : CPoly ℚ → Bool) : Option (List (NF f)) :=
    (List.range (sBound f g)).findSome? fun i : ℕ ↦
      let N := normPoly f g ((i : ℚ) + 1)
      if t N then some (rootsFromNK f g ((i : ℚ) + 1) N) else none
  match try_ CPoly.SqfFast.modQ with
  | some r => some r
  | none => try_ CPoly.SqfFast.sqfQ

end NFC
