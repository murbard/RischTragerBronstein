import RischTragerBronstein.Mixed.TorsNeg
import RischTragerBronstein.Mixed.TorsChainProp
import RischTragerBronstein.Mixed.TorsBig

/-!
# Non-torsion certificates on curves of genus 1: the proposal (a192, untrusted)

Everything here is unverified search; its output is three `ChainCert`s and a divisor, checked by
`torsDecideNT` (`Mixed/TorsNeg.lean`).

On the reduced curve `yⁿ = f̄` over `𝔽_p` of genus 1 (`(n, deg f) = (2, 3)` or `(3, 2)`) every
class is a point or `0`, and `ChainProp.residual` is the group law: for points `S`, `T` the
function of least pole order vanishing on `S + T` has one more zero `U` (or none), and
`S + T + U` is a relation, `U ∼ −(S + T)`. A node `(S, c, z)` records `S = ∑ cᵢ Gᵢ + ∑ z_k R_k`
as divisors on the affine points, `Gᵢ` the points of the given divisor `Γ̄ = ∑ mᵢ Gᵢ`.

* `smul`: `k · S` by doubling (one relation per step: the sign of the class alternates);
* `certPos`: the order of `Γ̄` in `E(𝔽_p)` (from `#E(𝔽_p)`, divided by its prime factors) with
  its chain; `certNeg`: the point `t · Γ̄ ≠ 0` with its chain;
* `negHint`: among the first good primes, the pair with the smallest `t`, and a prime where
  `t Γ̄ ≠ 0`;
* `torsBigNF`: the instance of `TorsBig` over a number field, by `torsOracleNT_spec`.

Whatever the degree of `Γ`, the relations have degree at most `3` and their number is
`O(∑ log mᵢ + log p)`.
-/

open Polynomial CPoly CPoly.Kron

namespace Sup

namespace NegProp

open ChainProp

/-- A class with its expression: the point (an index in the table, `none` for `0`) is
`∑ cᵢ Gᵢ + ∑ z_k R_k` as a divisor. -/
structure Nd where
  pt : Option ℕ
  c : Array ℤ
  z : Array ℤ

/-- The curve modulo `p` with its tables. -/
structure Cx where
  p : ℕ
  g : ℕ
  nV : ℕ
  ms : Array (ℕ × ℕ × ℕ)
  J : Array (Array (Array ℕ))

/-- The relations found so far. -/
abbrev RM := StateT (Array (Array (ℕ × ℕ))) Option

/-- `−(x + y)`: at most one new relation. -/
def addNeg (cx : Cx) (x y : Nd) : RM Nd := do
  let c := zComb (-1) x.c (-1) y.c
  let z := zComb (-1) x.z (-1) y.z
  let A : Array (ℕ × ℕ) :=
    match x.pt, y.pt with
    | none, none => #[]
    | some i, none => #[(i, 1)]
    | none, some j => #[(j, 1)]
    | some i, some j => dAdd cx.nV #[(i, 1)] #[(j, 1)]
  if A.isEmpty then return ⟨none, c, z⟩
  match residual cx.p cx.g cx.ms cx.J A with
  | none => failure
  | some D =>
    if D.size > 1 || D.any (fun x ↦ x.2 != 1) then failure
    let k := (← get).size
    modify fun s ↦ s.push (dAdd cx.nV A D)
    return ⟨(D[0]?).map (·.1), c, zComb 1 z 1 (zUnit k)⟩

/-- `−x`. -/
def negN (cx : Cx) (x : Nd) : RM Nd := addNeg cx x ⟨none, #[], #[]⟩

/-- `k x`. -/
def smul (cx : Cx) (k : ℕ) (b : Nd) : RM Nd := do
  if k == 0 then return ⟨none, #[], #[]⟩
  let nb ← negN cx b
  let bits := (Nat.toDigits 2 k).map fun ch ↦ ch == '1'
  let mut acc := b
  let mut neg := false
  for bit in bits.drop 1 do
    acc ← addNeg cx acc acc
    neg := !neg
    if bit then
      acc ← addNeg cx acc (if neg then nb else b)
      neg := !neg
  if neg then acc ← negN cx acc
  return acc

/-- The class of `Γ = ∑ mᵢ Gᵢ` (`G`: indices and multiplicities). -/
def gammaNd (cx : Cx) (G : Array (ℕ × ℕ)) : RM Nd := do
  let mut acc : Nd := ⟨none, #[], #[]⟩
  for i in [0:G.size] do
    let b : Nd := ⟨some G[i]!.1, zUnit i, #[]⟩
    let s ← smul cx G[i]!.2 b
    let t ← addNeg cx acc s
    acc ← negN cx t
  return acc

/-- The prime factors of `N` (with repetition). -/
def pfacs (N : ℕ) : List ℕ := Id.run do
  let mut out : List ℕ := []
  let mut rest := N
  let mut l := 2
  for _ in [0:N] do
    if rest ≤ 1 then break
    if l * l > rest then
      out := rest :: out
      break
    if rest % l == 0 then
      out := l :: out
      rest := rest / l
    else l := l + 1
  return out

/-- The table of the curve, the points of `Γ` in it. -/
def setup (p : ℕ) [Fact p.Prime] (f : CPoly (ZMod p)) (n : ℕ)
    (Γ : List (ZMod p × ZMod p × ℕ)) : Option (Cx × Array (ℕ × ℕ) × Array (ℕ × ℕ)) := Id.run do
  let fN : Array ℕ := (f.map ZMod.val).toArray
  let d := fN.size - 1
  let g := (n - 1) * (d - 1) / 2
  let V := points p n fN
  let mut G0 : Array (ℕ × ℕ) := #[]
  for q in Γ do
    if q.2.2 != 0 then
      match V.findIdx? fun P ↦ P.1 == q.1.val && P.2 == q.2.1.val with
      | none => return none
      | some i =>
        if G0.any fun x ↦ x.1 == i then return none
        G0 := G0.push (i, q.2.2)
  let ms := monos n d (4 * g)
  let J := V.map fun P ↦ ptJets p n fN ms P.1 P.2 (4 * g + 1)
  return some (⟨p, g, V.size, ms, J⟩, V, G0)

/-- The certificate from the relations `rels` with the coefficients `z`, the divisor `D` (indices
in the table) and the multiple `N`: the points of `Γ` first, then the points used; the labels are
the positions. -/
def assemble (p : ℕ) [Fact p.Prime] (f : CPoly (ZMod p)) (n : ℕ) (V : Array (ℕ × ℕ))
    (G0 : Array (ℕ × ℕ)) (rels : Array (Array (ℕ × ℕ))) (z : Array ℤ) (D : Array (ℕ × ℕ))
    (N : ℕ) : Option (ChainCert × List ℕ) := Id.run do
  let mut lab : Array (Option ℕ) := Array.replicate V.size none
  let mut order : Array ℕ := #[]
  for x in G0 do
    if (lab[x.1]!).isNone then
      lab := lab.set! x.1 (some order.size)
      order := order.push x.1
  for k in [0:rels.size] do
    if z.getD k 0 != 0 then
      for x in rels[k]! do
        if (lab[x.1]!).isNone then
          lab := lab.set! x.1 (some order.size)
          order := order.push x.1
  for x in D do
    if (lab[x.1]!).isNone then
      lab := lab.set! x.1 (some order.size)
      order := order.push x.1
  let nL := order.size
  let Vc : List (ℕ × ℕ × ℕ) := (List.range nL).map fun j ↦ (V[order[j]!]!.1, V[order[j]!]!.2, j)
  let dense : Array (ℕ × ℕ) → List ℕ := fun E ↦
    (E.foldl (fun (a : Array ℕ) x ↦ a.set! ((lab[x.1]!).getD 0) x.2) (Array.replicate nL 0)).toList
  let Vz : List (ZMod p × ZMod p × ℕ) := Vc.map fun v ↦ ((v.1 : ZMod p), (v.2.1 : ZMod p), v.2.2)
  let mut out : List (List ℕ × ℤ × List ℕ) := []
  for k in [0:rels.size] do
    if z.getD k 0 != 0 then
      let R := dense rels[k]!
      let Γk := chNZ (chDiv Vz R)
      let cols := colsNH f n (f.length - 1) Γk (Γk.map fun q ↦ q.2.2).sum
      match KerP.kerModP p (cols.map fun v ↦ v.map ZMod.val) with
      | none => return none
      | some cs => out := (R, z.getD k 0, cs) :: out
  return some ({ V := Vc, m := dense G0, rels := out, N := N }, dense D)

/-- **The order of `Γ̄` with its chain** (untrusted). -/
def certPos (p : ℕ) [Fact p.Prime] (f : CPoly (ZMod p)) (n : ℕ)
    (Γ : List (ZMod p × ZMod p × ℕ)) : Option ChainCert := do
  let (cx, V, G0) ← setup p f n Γ
  if cx.g != 1 || G0.isEmpty then failure
  let (R, rels0) ← (gammaNd cx G0).run #[]
  let M := OrdHint.ptCount p n (f.map ZMod.val)
  let isZ : ℕ → Bool := fun k ↦
    match (smul cx k R).run rels0 with
    | some (x, _) => x.pt.isNone
    | none => false
  if !isZ M then failure
  let ord := (pfacs M).foldl (fun o l ↦ if o % l == 0 && isZ (o / l) then o / l else o) M
  let (Z, rels) ← (smul cx ord R).run rels0
  if Z.pt.isSome then failure
  -- `0 = ord ∑ mᵢ Gᵢ + ∑ z_k R_k`
  (assemble p f n V G0 rels (zComb (-1) Z.z 0 #[]) #[] ord).map (·.1)

/-- **The point `t Γ̄ ≠ 0` with its chain** (untrusted). -/
def certNeg (p : ℕ) [Fact p.Prime] (f : CPoly (ZMod p)) (n : ℕ)
    (Γ : List (ZMod p × ZMod p × ℕ)) (t : ℕ) : Option (ChainCert × List ℕ) := do
  let (cx, V, G0) ← setup p f n Γ
  if cx.g != 1 || G0.isEmpty then failure
  let (T, rels) ← (do let R ← gammaNd cx G0; smul cx t R : RM Nd).run #[]
  match T.pt with
  | none => failure
  | some j =>
    -- `[j] = t ∑ mᵢ Gᵢ + ∑ z_k R_k`
    assemble p f n V G0 rels (zComb (-1) T.z 0 #[]) #[(j, 1)] t

variable {K : Type*} [Field K] [DecidableEq K]
variable (redAt : (p : ℕ) → Option (RedFns p K)) (cp : CertProv K)

/-- The positive certificate at `p`. -/
def posAt (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) (p : ℕ) : Option (ℕ × ChainCert) :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    match redAt p with
    | some R =>
      (certPos p (fK.map R.red) n (l.map fun q ↦ (R.red q.1, R.red q.2.1, q.2.2))).map
        fun c ↦ (p, c)
    | none => none
  else none

/-- The negative certificate at `p` for the multiple `t`. -/
def negAt (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) (t p : ℕ) :
    Option (ℕ × ChainCert × List ℕ) :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    match redAt p with
    | some R =>
      (certNeg p (fK.map R.red) n (l.map fun q ↦ (R.red q.1, R.red q.2.1, q.2.2)) t).map
        fun c ↦ (p, c)
    | none => none
  else none

/-- **The proposal** (untrusted): genus 1; the first `np` checked primes of good reduction of
`ps`, the orders of the reduced class there, the pair of smallest
`t = gcd(N_p p^e, N_q q^e)`, and the first of the primes where `t Γ̄ ≠ 0`. -/
def negHint (ps : List ℕ) (np : ℕ) (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) :
    Option (ℕ × ℕ × ℕ × ChainCert × ChainCert × ChainCert × List ℕ) :=
  let d := fK.length - 1
  if ((n = 2 ∧ d = 3) ∨ (n = 3 ∧ d = 2)) ∧ (l.map fun q ↦ q.2.2).sum ≠ 0 then
    let α : Fin l.length → K := fun q ↦ (l.get q).1
    let β : Fin l.length → K := fun q ↦ (l.get q).2.1
    let good := firstGood (fun p ↦ goodPrime redAt cp fK n α β p) np ps
    let pos := good.filterMap (posAt redAt fK n l)
    let pairs := pos.flatMap fun a ↦ (pos.filter fun b ↦ decide (a.1 < b.1)).map fun b ↦ (a, b)
    match pairs with
    | [] => none
    | pr0 :: rest =>
      let best := rest.foldl (fun x y ↦ if tOfC y.1 y.2 < tOfC x.1 x.2 then y else x) pr0
      let t := tOfC best.1 best.2
      match good.findSome? (negAt redAt fK n l t) with
      | some (ℓ, cn, D) => some (best.1.1, best.2.1, ℓ, best.1.2, best.2.2, cn, D)
      | none => none
  else none

end NegProp

/-! ### The oracle over a number field -/

/-- The primes of the proposal. -/
def negPs : List ℕ := (List.range 1000).filter fun p ↦ decide p.Prime && decide (5 ≤ p)

/-- **The non-torsion oracle over a number field**: `torsOracleNT` on the proposal `negHint`. -/
def torsNegNF (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] (fK : CPoly (NFC.NF M)) (n : ℕ)
    (l : List (NFC.NF M × NFC.NF M × ℕ)) : Option (Option ℕ) :=
  if M.all (fun q ↦ decide (q.den = 1)) then
    torsOracleNT (nfRedAt (M := M) (M.map Rat.num)) (searchCert fK n)
      (NegProp.negHint (nfRedAt (M := M) (M.map Rat.num)) (searchCert fK n) negPs 4 fK n) fK n l
  else none

theorem torsNegNF_spec (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] (fK : CPoly (NFC.NF M))
    (n : ℕ) (hsq : Squarefree (CPoly.toPoly fK)) (hcop : Nat.Coprime n (fK.length - 1)) :
    TorsSpecN fK n (torsNegNF M fK n) := by
  unfold torsNegNF
  split_ifs with hM
  · have hint : ∀ q ∈ M, q.den = 1 := fun q hq ↦ by
      simpa using List.all_eq_true.mp hM q hq
    have hmZ : toPoly M = (toPoly (M.map Rat.num)).map (Int.castRingHom ℚ) :=
      (Kron.polyZ_map M hint).symm
    exact torsOracleNT_spec _ _ (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) _ hsq hcop
  · exact torsSpecN_none fK n

/-- **The oracle for large residue divisors over a number field.** -/
instance torsBigNF (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] : TorsBig (NFC.NF M) :=
  ⟨torsNegNF M, fun fK n hsq hcop ↦ torsNegNF_spec M fK n hsq hcop⟩

end Sup
