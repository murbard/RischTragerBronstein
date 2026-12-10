import RischTragerBronstein.Mixed.RelMum

/-!
# The elementary side for sums of Mumford pairs with multiplicities (a109)

a108's `relPropM` looks for `U = p + q θ` vanishing once on one pole orbit `(S_T, Y₀)`, `A ≡ Y₀²`
modulo `S_T`. Here the divisor is `∑ₖ nₖ (Sₖ, ±Yₖ)`: several orbits (rational poles with a
rational square root of `A` among them), each with a multiplicity `nₖ ≥ 1` and a sign. It is
again a Mumford pair over `ℚ`: `(∏ Sₖ^{nₖ}, Y)` with `Y ≡ ±Yₖ` modulo `Sₖ^{nₖ}`, `Y² ≡ A` modulo
`∏ Sₖ^{nₖ}` (Hensel's lift of `Yₖ` by Newton's iteration, then the Chinese remainder theorem), so
a108's `searchM` finds `U` on it by linear algebra over `ℚ`, and `relCheck` checks everything.
**Untrusted** up to `relPropMN`; `uDecideRelMN` runs `relE` / `relRun` on the proposals and
**`uDecideRelMN_ok`** is the proof of `uDecideRelM_ok`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace RelPMN

open PellManin.Fast UE RelP RelPE RelPM

/-- `a⁻¹` modulo `m` (untrusted). -/
def invMod (a m : CPoly ℚ) : Option (CPoly ℚ) :=
  let e := CPoly.egcd a m
  let g := CPoly.trim e.1
  if g.length ≠ 1 then none else
  some (CPoly.trim (CPoly.divMod (CPoly.smul (g.getD 0 1)⁻¹ e.2.1) m).2)

/-- `pⁿ`. -/
def powC (p : CPoly ℚ) (n : ℕ) : CPoly ℚ := (List.range n).foldl (fun acc _ ↦ CPoly.mul acc p) [1]

/-- `Y` with `Y² ≡ A` modulo `Sᴺ` and `Y ≡ Y₀` modulo `S` (Newton's iteration). -/
def henselSqrt (A S Y0 : CPoly ℚ) (N : ℕ) : Option (CPoly ℚ) :=
  let M := powC S N
  let steps := (List.range 6).find? (fun k ↦ N ≤ 2 ^ k) |>.getD 6
  (List.range steps).foldlM (fun Y _ ↦ do
    let i ← invMod (CPoly.smul 2 Y) M
    let d := CPoly.mul (CPoly.sub (CPoly.mul Y Y) A) i
    pure (CPoly.trim (CPoly.divMod (CPoly.sub Y d) M).2)) (CPoly.trim (CPoly.divMod Y0 M).2)

/-- The Chinese remainder theorem: `r ≡ r₁` modulo `m₁`, `r ≡ r₂` modulo `m₂`. -/
def crt (r1 m1 r2 m2 : CPoly ℚ) : Option (CPoly ℚ) := do
  let i ← invMod m1 m2
  let k := CPoly.trim (CPoly.divMod (CPoly.mul (CPoly.sub r2 r1) i) m2).2
  pure (CPoly.trim (CPoly.divMod (CPoly.add r1 (CPoly.mul m1 k)) (CPoly.mul m1 m2)).2)

/-- The Mumford pair of `∑ nₖ (Sₖ, sgnₖ Yₖ)`. -/
def pairOf (A : CPoly ℚ) (orbs : List (CPoly ℚ × CPoly ℚ)) (ns : List ℤ) :
    Option (CPoly ℚ × CPoly ℚ) :=
  (List.zip orbs ns).foldlM (fun (acc : CPoly ℚ × CPoly ℚ) x ↦ do
    let ((S, Y0), n) := x
    if n = 0 then some acc else
    let Y1 := if n < 0 then CPoly.smul (-1) Y0 else Y0
    let Yn ← henselSqrt A S Y1 n.natAbs
    let Sn := powC S n.natAbs
    let Y ← crt acc.2 acc.1 Yn Sn
    pure (CPoly.trim (CPoly.mul acc.1 Sn), Y)) ([1], [])

/-- The multiplicity vectors: entries in `[-4, 4]`, the first nonzero entry positive, total degree
`∑ |nₖ| deg Sₖ ≤ 12`, by increasing total degree; the vectors `±eₖ` (a108's search) left out. -/
def vecs (degs : List ℕ) : List (List ℤ) :=
  let rng : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]
  let all := degs.foldr (fun _ acc ↦ rng.flatMap fun n ↦ acc.map (n :: ·)) [[]]
  let tot := fun (v : List ℤ) ↦ ((List.zip v degs).map fun x ↦ x.1.natAbs * x.2).sum
  let ok := fun (v : List ℤ) ↦
    (match v.find? (· ≠ 0) with
     | some n => 0 < n
     | none => false) && tot v ≤ 12 && (v.map Int.natAbs).sum ≥ 2
  ((all.filter ok).mergeSort fun a b ↦ tot a ≤ tot b).take 40

/-- **The proposals** (untrusted): the orbits of the denominator of `e₁ A` with a square root of
`A` modulo them (at most 4, one of degree at least 2), the multiplicity vectors `vecs`, the pair
of each (`pairOf`), a108's `searchM` on it; the first `U` found. -/
def relPropMN (e : UE) : List Prop3 :=
  let nd := e.nodes.eraseDups
  if nd.length ≠ 2 then [] else
  match nd.find? (fun n ↦ match n with
    | .root 2 _ => true
    | _ => false), nd.find? (fun n ↦ match n with
    | .exp _ => true
    | _ => false) with
  | some (.root k aU), some (.exp b) =>
    let R := UE.root k aU
    let T := UE.exp b
    let r : Option (List Prop3) := do
      let bp ← polyOf b
      let b' ← ofQ ((bp.drop 1).zip (List.range bp.length) |>.map fun a ↦ a.1 * (a.2 + 1)) [1]
      if fz b' then none
      let Ae ← ev2 T .x [] aU
      if !(Ae.1.2 == [fone]) then none
      let A := Ae.1.1
      if A.length < 4 then none
      let Aq ← qOfK A
      let ev ← ev2 T R A e
      if !ev.1.1.isEmpty || ev.2.1.isEmpty then none
      let e1 := ev.2
      let eA := tmul e1 (tOfK A)
      let den ← qOfK eA.2
      let facs ← ZFB.factorZB (NFC.toZP (CPoly.trim den))
      let facsQ : List (CPoly ℚ) := facs.map fun Fz ↦ CPoly.trim (Fz.map fun a : ℤ ↦ (a : ℚ))
      let orbs := (facsQ.filter fun S ↦ 2 ≤ S.length && decide (S ≠ [0, 1])).filterMap
        fun S ↦ (sqrtMod S Aq).map fun Y0 ↦ (S, Y0)
      if orbs.isEmpty || 4 < orbs.length || orbs.all (fun o ↦ o.1.length < 3) then none
      let found := (vecs (orbs.map fun o ↦ o.1.length - 1)).foldl
        (fun (st : Option Prop3) v ↦ if st.isSome then st else
          match pairOf Aq orbs v with
          | some (S, Y) => (searchM T R b' A e1 S Y).head?
          | none => none) none
      pure found.toList
    r.getD []
  | _, _ => []

end RelPMN

/-! ### The decider -/

open REL

/-- **The relation case on a sum of Mumford pairs with multiplicities**: the proposals of
`relPropMN` in turn, each checked; *elementary* when the remainder is `0` (`relE`), else the
decision of `dF D` on the remainder. -/
def uDecideRelMN (D : UE → Option Bool) (e : UE) : Option Bool :=
  (RelPMN.relPropMN e).findSome? fun p ↦
    if p.2.1 = UE.cst 0 then relE p.1 e else relRun (dF D p.2.2) p.1 p.2.1 e

/-- **`uDecideRelMN` is correct** for every correct decider of the remainder. -/
theorem uDecideRelMN_ok (D : UE → Option Bool) (hD : UOK D) : UOK (uDecideRelMN D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold uDecideRelMN at h
  obtain ⟨p, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with h0
  · exact relE_spec p.1 e ans h x ρ hx hR
  · exact relRun_ok _ (dF_ok D hD p.2.2) p.1 p.2.1 e ans h K' F' hC hc x ρ hx hR hG

/-- **With the tool's deciders of the remainder**. -/
def uDecideRelMNX (e : UE) : Option Bool := uDecideRelMN relDE e

theorem uDecideRelMNX_ok : UOK uDecideRelMNX := uDecideRelMN_ok _ relDE_ok

/-- **`uDecideRelMNX` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideRelMNX_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (e : UE)
    (ans : Bool) (h : uDecideRelMNX e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideRelMNX_ok e ans h Kc E hC hconst x ρ hx hR hG

end Uni
