import RischTragerBronstein.Mixed.IbpAtan

/-!
# Integration by parts against an arctangent, with the candidate's factors cancelled (a163)

`e^{−√x} asin(x)/√x`: after `x = w²` (`uDecideRtG`) the coefficient of the arctangent is
`r = 2w · e^{−w} · (1/w)`, and a160's candidate `antiEP` (polynomials times one exponential of a
linear argument) does not see the polynomial `2w · (1/w) = 2`. `antiEP2` cancels the pairs of
factors `f`, `1/f` of the product first (`cancelInv`), then proposes `antiEP`'s candidate. The
candidate is untrusted (`R′ = r` is checked by `eqCheck` in `ibpATry`), so the proofs are those of
a160: `ibpAG2_ok`, `ibpADecide2_ok`, `ibpADecide2_spec`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- The pairs `f`, `1/f` of a list of factors removed (at most `n` pairs). -/
def cancelInv : ℕ → List UE → List UE
  | 0, fs => fs
  | n + 1, fs =>
    match fs.find? (fun f ↦ match f with | .inv g => fs.contains g | _ => false) with
    | some (.inv g) => cancelInv n ((fs.erase (.inv g)).erase g)
    | _ => fs

/-- **The candidate antiderivative** of `antiEP`, the factors `f`, `1/f` of each product
cancelled first (untrusted: `R′ = r` is checked by `eqCheck`). -/
def antiEP2 : UE → Option UE
  | .add a b => do pure (.add (← antiEP2 a) (← antiEP2 b))
  | .neg a => do pure (.neg (← antiEP2 a))
  | r =>
    let fs := mulFactors r
    antiEP (mulOf (cancelInv fs.length fs))

/-- **Integration by parts against an arctangent** with the candidate `antiEP2`. -/
def ibpAG2 (D : UE → Option Bool) (e : UE) : Option Bool :=
  let ns := e.nodes.eraseDups
  ns.findSome? fun t ↦
    match t with
    | .atan a =>
      match linThN (.atan a) e with
      | some (some r, _) =>
        (antiEP2 r).bind fun R ↦
          ns.findSome? fun u ↦
            match u with
            | .root n b => ibpATry D e a R n b
            | _ => none
      | _ => none
    | _ => none

lemma ibpAG2_ok (D : UE → Option Bool) (hD : UOK D) : UOK (ibpAG2 D) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold ibpAG2 at h
  obtain ⟨t, -, ht⟩ := List.exists_of_findSome?_eq_some h
  split at ht
  · split at ht
    · obtain ⟨R, -, hR'⟩ := Option.bind_eq_some_iff.mp ht
      obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some hR'
      split at hu
      · exact ibpATry_spec D hD e _ R _ _ ans hu hC hconst x ρ hx hR hG
      · cases hu
    · cases ht
  · cases ht

/-- **`ibpAG2` with the deciders `ibpD`**, in `x` and in `w = root(x, k)`
(`e^{−√x} asin(x)/√x`). -/
def ibpADecide2 (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (ibpAG2 (ibpD search cert) e).orElse fun _ ↦
    twFirst (fun k ↦ uDecideRtG (ibpAG2 (ibpD search cert)) k e) (rootXKs e)

lemma ibpADecide2_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (ibpADecide2 search cert) :=
  (ibpAG2_ok _ (ibpD_ok search cert)).orElse
    (twFirst_ok (fun k ↦ uDecideRtG (ibpAG2 (ibpD search cert)) k)
      (fun k ↦ tqRtG_ok _ (ibpAG2_ok _ (ibpD_ok search cert)) k) rootXKs)

/-- **`ibpADecide2` is correct**, for every search and every certificate function. -/
theorem ibpADecide2_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : ibpADecide2 search cert e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  ibpADecide2_ok search cert e ans h Kc E hC hconst x ρ hx hR hG

end Uni
