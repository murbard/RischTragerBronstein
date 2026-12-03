import RischTragerBronstein.Mixed.ConstPieceProp

/-!
# One pole at a time: the untrusted proposals (a104)

Nothing here is proved; every output is checked by `ConstPoint.lean`.

* `PP.adjoinOne`: one root of a polynomial over the current field `ℚ[θ]/(M)` (a linear factor
  of its norm if there is one, else a root of the factor of least degree adjoined, as
  `PF.rootsAll`, without going on to the splitting field);
* `PP.orbitField f S_T`: the field `ℚ(α, β)` of one point `(α, β)`, `S_T(α) = 0`, `β² = f(α)`;
* `PP.invL f S T`: `L` with `f L ≡ T` modulo `S`, `deg L < deg S`;
* `PP.certP`: a prime `p` where `S` splits into distinct roots, `f` is a nonzero square at
  every root but one root `r₀` of `S_T`, where it is not a square.
-/

open Polynomial CPoly CPoly.Kron EllQuad NFC

namespace Sup.PP

open Sup.PF

/-- **One root of `h`** over the field of the state (adjoined if needed, degree at most `cap`):
the new state, its last element the root. -/
def adjoinOne (cap : ℕ) (st : St) (h : CPoly (CPoly ℚ)) : Option St :=
  haveI : Fact (Irreducible (toPoly st.M)) := ⟨Kron.irredQ_sound st.M st.hM⟩
  let hK : CPoly (NF st.M) := trim (h.map (NFC.mk st.M))
  if degT hK = 0 then none
  else if degT hK = 1 then
    some ⟨st.M, st.hM, st.els ++ [(-(hK.getD 0 0) / hK.getD 1 0).1]⟩
  else
    match goodS st.M hK with
    | none => none
    | some s =>
      let N := normPoly st.M hK s
      match ZFB.factorZB (toZP N) with
      | none => none
      | some facsZ =>
      let facs := facsZ.map fun Fz ↦ Fz.map fun a : ℤ ↦ (a : ℚ)
      let Gs := facs.map fun F ↦ (F, trim (egcd hK (shiftQ st.M F ((s : NF st.M) * gen st.M))).1)
      let lin := (Gs.filter fun G ↦ degT G.2 = 1).map fun G ↦ -(G.2.getD 0 0) / G.2.getD 1 0
      match lin with
      | r :: _ => some ⟨st.M, st.hM, st.els ++ [r.1]⟩
      | [] =>
        let cands := Gs.filter fun G ↦ 2 ≤ degT G.2
        match cands.foldl (fun (b : Option (CPoly ℚ × CPoly (NF st.M))) G ↦
            match b with
            | none => some G
            | some b => if degT G.2 < degT b.2 then some G else some b) none with
        | none => none
        | some (F, _) =>
          if cap < Kron.degC F then none else
          if hF : Kron.irredQ F = true then
            haveI : Fact (Irreducible (toPoly F)) := ⟨Kron.irredQ_sound F hF⟩
            let Gθ := trim (egcd (liftK (K := NF F) st.M) (hPolyC hK (gen F) s)).1
            if degT Gθ ≠ 1 then none else
            let θ' : NF F := -(Gθ.getD 0 0) / Gθ.getD 1 0
            let mpK : CPoly ℚ → NF F := fun c ↦ evalQK c θ'
            let α' : NF F := gen F - (s : NF F) * θ'
            some ⟨F, hF, st.els.map (fun c ↦ (mpK c).1) ++ [α'.1]⟩
          else none

/-- **The field of one point** `(α, β)`: `S_T(α) = 0`, `β² = f(α)`; `(M₁, α, β)`
(representatives in `ℚ[θ]/(M₁)`). -/
def orbitField (cap : ℕ) (f ST : CPoly ℚ) : Option (CPoly ℚ × CPoly ℚ × CPoly ℚ) := do
  let st0 ← (if h0 : Kron.irredQ [0, 1] = true then some (⟨[0, 1], h0, []⟩ : St) else none)
  let st1 ← adjoinOne cap st0 (ST.map fun q ↦ [q])
  have : Fact (Irreducible (toPoly st1.M)) := ⟨Kron.irredQ_sound st1.M st1.hM⟩
  let α := st1.els.getD 0 []
  let c : CPoly ℚ := (Kron.evalC (liftK (K := NF st1.M) f) (NFC.mk st1.M α)).1
  let st2 ← adjoinOne cap st1 [(c.map Neg.neg), [], [1]]
  pure (st2.M, st2.els.getD 0 [], st2.els.getD 1 [])

/-- `L` with `f L ≡ T` modulo `S` and `deg L < deg S` (by the extended Euclid algorithm). -/
def invL (f S T : CPoly ℚ) : CPoly ℚ :=
  let e := egcd f S
  let g := trim e.1
  if g.length ≠ 1 then [] else
  trim (divMod (CPoly.smul (g.getD 0 1)⁻¹ (CPoly.mul T e.2.1)) S).2

/-! ### The certificate prime -/

/-- The roots of a polynomial modulo `p` (`MP`, constant coefficient first), by trial. -/
def rootsModP (p : ℕ) (a : Cantor.MP) : List ℕ :=
  (List.range p).filter fun r ↦
    (a.foldr (fun (c acc : ℕ) ↦ (c + r * acc) % p) 0) == 0

/-- `x^e` modulo `a` modulo `p`. -/
def powXMod (p : ℕ) (a : Cantor.MP) (e : ℕ) : Cantor.MP := Id.run do
  let mut r : Cantor.MP := #[1]
  let mut b : Cantor.MP := (Cantor.divMod p #[0, 1] a).2
  let mut e := e
  for _ in [0:64] do
    if e % 2 == 1 then r := (Cantor.divMod p (Cantor.mul p r b) a).2
    b := (Cantor.divMod p (Cantor.mul p b b) a).2
    e := e / 2
  return r

/-- `S` modulo `p` has `deg S` distinct roots (`gcd(x^p − x, S) = S`). -/
def splitsModP (p : ℕ) (a : Cantor.MP) : Bool :=
  let xp := powXMod p a p
  let g := (Cantor.xgcd p (Cantor.sub p xp #[0, 1]) a).1
  g.size == a.size

/-- The value modulo `p`. -/
def evalModP (p : ℕ) (a : List ℤ) (r : ℕ) : ℕ :=
  (a.foldr (fun (c acc : ℤ) ↦ (c + (r : ℤ) * acc) % (p : ℤ)) 0).toNat

/-- **The certificate prime** (untrusted): the first odd prime below `B` not dividing the
leading coefficients, where `S` splits into distinct roots, the values of `f` at the roots are
nonzero, a square at every root but one root `r₀` of `S_T`, a non-square there. `(p, roots, r₀)`. -/
def certP (B : ℕ) (SZ STZ fZ : List ℤ) : Option (ℕ × List ℕ × ℕ) :=
  (primesBelow B).findSome? fun (p : ℕ) ↦
    if p ≤ 2 then none else
    if SZ.getLastD 0 % (p : ℤ) == 0 || fZ.getLastD 0 % (p : ℤ) == 0 then none else
    let a : Cantor.MP := Cantor.trim (SZ.toArray.map fun c ↦ (c % (p : ℤ)).toNat)
    if a.size != SZ.length then none else
    if !splitsModP p a then none else
    let rs := rootsModP p a
    if rs.length + 1 != SZ.length then none else
    let leg : ℕ → ℕ := fun r ↦ Cantor.powMod p (evalModP p fZ r) (p / 2)
    if rs.any (fun r ↦ evalModP p fZ r == 0) then none else
    let bad := rs.filter fun r ↦ leg r != 1
    match bad with
    | [r0] => if evalModP p STZ r0 == 0 then some (p, rs, r0) else none
    | _ => none

end Sup.PP
