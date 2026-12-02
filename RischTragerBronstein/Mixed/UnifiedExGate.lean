import RischTragerBronstein.Mixed.UnifiedTrigSub

/-!
# A size gate before the linear system of `exDecide` (speed only)

`exDecide` proposes an antiderivative `q F + ∑ c log D` by a linear system over `ℚ`
(`EXS.sysRows`, untrusted) and checks the proposal (`exCheck`). The rows bring every column to the
product of all the distinct non-monomial denominators of the columns; on the reading of
`exp(x eˣ)((1 + x) eˣ cos x − sin x)` through `u = tan(x/2)` (`subTX`), nine denominators of 2 to
15 terms make that product a polynomial of tens of millions of terms, and `rtb --ref` ran for
minutes there.

* `EXS.sysCost e`: the number of products of terms that `sysRows` would form (for each column,
  the number of terms of its numerator times those of the other denominators), capped;
* `EXS.candsG e`: `EXS.cands e` when that number is at most `exBound`, else no proposal;
* `exDecideG e`: `exDecide` with `candsG` (**`exDecideG_spec`**: the proof of `exDecide_spec`,
  every proposal being checked by `exCheck`);
* `chainUG`, `subDTG`, `subTXG`: `chainU`, `subDT`, `subTX` with `exDecideG`
  (**`chainUG_ok`**, **`subDTG_ok`**, **`subTXG_spec`**, the statement of `subTX_spec`).

The gate only removes proposals, so an answer of `subTXG` is one of `subTX`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace EXS

/-- The bound on `sysCost` (products of terms) below which the system is built. -/
def exBound : ℕ := 400000

/-- The product of the sizes, stopped once it exceeds `cap`. -/
def prodCap (cap : ℕ) : List ℕ → ℕ
  | [] => 1
  | n :: l => let p := n * prodCap cap l; if cap < p then cap + 1 else p

/-- **The size of the system** of `sysRows`: for each column (and the target), the number of
terms of its numerator times the numbers of terms of the other non-monomial denominators. -/
def sysCost (cols : List EX.NF) (tgt : EX.NF) : ℕ :=
  let all := tgt :: cols
  let qs := (all.map (·.2.2)).dedup.filter (· ≠ EX.pone)
  (all.map fun r ↦ r.1.length *
    prodCap exBound ((qs.filter fun Q ↦ Q ≠ r.2.2).map List.length)).sum

/-- **The proposals of `cands`, with the size gate** before the linear system. -/
def candsG (e : UE) : List (UE × UE) :=
  let A := UE.x :: e.nodes
  let f := LD.nzA A
  let rl := LD.relA A f
  let ts := (terms e).dedup
  let recs := ts.filter (LD.ldTerm A)
  let unrec := ts.filter fun t ↦ !LD.ldTerm A t
  if unrec.isEmpty then [] else
  let cs := ((unrec.flatMap fun t ↦ [core t, .mul .x (core t)]) ++
    ((laNodes e).flatMap fun u ↦ [u, .mul u u, .mul .x u])).dedup
  let cc : List (UE × EX.NF) := cs.filterMap fun F ↦
    (dUE F).bind fun d ↦ (exNF e d).map fun r ↦ (F, r)
  let rc : List (UE × EX.NF) := recs.filterMap fun t ↦ (exNF e t).map fun r ↦ (t, r)
  if 24 < cc.length + rc.length then [] else
  match exNF e e with
  | none => []
  | some tgt =>
    if exBound < sysCost ((cc ++ rc).map (·.2)) tgt then [] else
    match solveLin (cc.length + rc.length) (sysRows rl ((cc ++ rc).map (·.2)) tgt) with
    | none => []
    | some sol =>
      [(sumC (cc.map (·.1)) (sol.take cc.length), sumC (rc.map (·.1)) (sol.drop cc.length))]

end EXS

/-- **`exDecide` with the size gate** (`EXS.candsG`). -/
def exDecideG (e : UE) : Option Bool :=
  if (EXS.candsG e).any (fun p ↦ exCheck e p.1 p.2) then some true else none

theorem exDecideG_spec {E : Type*} [Field E] [CharZero E] [Differential E] (e : UE) (ans : Bool)
    (h : exDecideG e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold exDecideG at h
  split_ifs at h with ht
  obtain rfl := Option.some.inj h
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp ht
  exact ⟨fun _ ↦ exCheck_hei x ρ e p.1 p.2 hR hx hp, fun _ ↦ rfl⟩

/-- `chainU` with `exDecideG`. -/
def chainUG (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (((((uDecideX search cert e).orElse fun _ ↦ uDecide0 e).orElse fun _ ↦ hexpDecide e).orElse
    fun _ ↦ epDecide e).orElse fun _ ↦ ldDecide e).orElse fun _ ↦ exDecideG e

lemma chainUG_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (chainUG search cert) := by
  have h1 : UOK (uDecideX search cert) := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideX_spec search cert e ans h hC hc x ρ hx hR hG
  have h2 : UOK uDecide0 := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecide0_spec e ans h hC hc x ρ hx hR hG
  have h3 : UOK hexpDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    hexpDecide_spec e ans h hC x ρ hx hR hG
  have h4 : UOK epDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _ ↦
    epDecide_spec e ans h x ρ hx hR
  have h5 : UOK ldDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _ ↦
    ldDecide_spec e ans h x ρ hx hR
  have h6 : UOK exDecideG := fun e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _ ↦
    exDecideG_spec e ans h x ρ hx hR
  exact ((((h1.orElse h2).orElse h3).orElse h4).orElse h5).orElse h6

/-- `subDT` with `chainUG`. -/
def subDTG (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : TE → Option Bool :=
  hDecideG (fun e ↦ (stripG (chainUG search cert) e).orElse fun _ ↦ chainUG search cert e)

lemma subDTG_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : TDOK (subDTG search cert) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x S C ρ hx hS hCd hSC hR hG ↦
    hDecideG_spec _ ((stripG_spec _ (chainUG_ok search cert)).orElse (chainUG_ok search cert))
      e ans h hC hc x S C ρ hx hS hCd hSC hR hG

/-- **`subTX` with the size gate of `exDecide`**. -/
def subTXG (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (k : SubK) (e : TE) :
    Option Bool :=
  subT (subDTG search cert) k e

/-- **`subTXG` is correct** (the statement of `subTX_spec`). -/
theorem subTXG_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (k : SubK) (e : TE)
    (ans : Bool) (h : subTXG search cert k e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1)
    (hS : S′ = (TE.val x S C ρ k.b)′ * C) (hCd : C′ = -((TE.val x S C ρ k.b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ (shadowT e k.b))
    (hG : TE.Gen Kc x S C ρ (shadowT e k.b)) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) :=
  subT_spec _ (subDTG_ok search cert) k e ans h hC hconst x S C ρ hx hS hCd hSC hR hG

end Uni
