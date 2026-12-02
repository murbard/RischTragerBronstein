import RischTragerBronstein.Mixed.UnifiedSqrtLaurent
import RischTragerBronstein.Mixed.UnifiedTowerSearch

/-!
# A square root over an exponential above other exponentials and logarithms, with poles

`e = e₁ √a` with `a` a polynomial in `T = exp b` whose coefficients, like those of `e₁`, contain
other exponentials and logarithms (`√(e⁵ˣ − e³ˣ + log² x)/(log x (eˣ − 1))`). The front ends
with poles build the tower of the nodes in the order of their first occurrence in the radicand,
then in the coefficient, and solve at the last node; the candidates of `sqrtPACands` exist for
one node only. Here:

* the radicand is rewritten `0 · z + ∑ᵢ cᵢ T^(kᵢ − m)` (`lauData` with the prefix `z`, the sum of
  the other nodes), so that `T` is the last node of the tower (`lau_core`: the same field, the
  same value);
* the poles are proposed by `sqrtPMCands` (untrusted): the other nodes replaced by polynomials
  in `x`, the poles of the coefficient in `T` computed over `ℚ(x)` by `TW.polesOf`, the
  constant ones kept;
* `runSqrtPM`: `runSqrtPD`, `runSqrtPEv`, then `runSqrtPL` with two poles or more, and with one
  pole `runSqrtPP` at the bounds `1, 2` (`runSqrtPL` alone with two poles or more and another
  node in the radicand); each of them checks the poles it is given.

`uDecideLauM` and **`uDecideLauM_spec`** (the shape of `uDecideS_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- The polynomial `x^(i + 2) + i + 3` that stands for the node number `i` (untrusted). -/
def lvStand (i : ℕ) : EE :=
  EE.add ((List.replicate (i + 1) EE.x).foldl EE.mul EE.x) (EE.cst ((i : ℚ) + 3))

/-- The nodes other than `T` replaced by their stand-ins (untrusted). -/
def lvSub (T : EE) (os : List EE) : EE → EE
  | EE.x => EE.x
  | EE.y => EE.y
  | EE.cst c => EE.cst c
  | EE.add a b => EE.add (lvSub T os a) (lvSub T os b)
  | EE.mul a b => EE.mul (lvSub T os a) (lvSub T os b)
  | EE.neg a => EE.neg (lvSub T os a)
  | EE.inv a => EE.inv (lvSub T os a)
  | EE.exp a => if EE.exp a = T then T else lvStand (os.idxOf (EE.exp a))
  | EE.log a => if EE.log a = T then T else lvStand (os.idxOf (EE.log a))

/-- **The candidates** for the node `√aU` and the constant poles of the coefficient of the root
in `T = exp b`, the other nodes being replaced by polynomials. Untrusted: the deciders of
`runSqrtPM` check them. -/
def sqrtPMCands (b : UE) (e : UE) : Option (UE × List EE) :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] =>
    match toEEt aU, toSEr (.root 2 aU) e, toEEt (.exp b) with
    | some ae, some se, some T =>
      let e01 := se.split ae
      if e01.1 ≠ EE.cst 0 then none else
      let os := (EE.add ae e01.2).nodesOf.filter fun n ↦ n ≠ T
      let e1' := lvSub T os e01.2
      match eeToT T (lvSub T os ae) with
      | some (An, _) =>
        (polesOf T true An ((reduceT T e1').getD e1')).bind fun cs ↦
          if cs.all (fun c ↦ match c with
            | EE.cst _ => true
            | _ => false) then some (aU, cs) else none
      | none => none
    | _, _, _ => none
  | _ => none

/-- **The deciders with given poles.** With two poles or more and another node in the
radicand (`heavy`), the certificate of a combination of the poles alone (`runSqrtPL`): the searches of the
other certificates run on the codes over the other nodes and take tens of seconds when they
fail. Otherwise the certificates `runSqrtPD`, `runSqrtPEv` (they answer on disjoint inputs, by
the parity of the degree), then `runSqrtPL` with two poles or more, and with one pole the cubic
solver and the algebraic certificate at the bounds `1, 2` (`runSqrtPP`). -/
def runSqrtPM (heavy : Bool) (aU : UE) (cs : List EE) (e : UE) : Option Bool :=
  if 2 ≤ cs.length ∧ heavy = true then runSqrtPL aU cs e else
  ((runSqrtPD aU cs e).orElse fun _ ↦ runSqrtPEv aU cs e).orElse fun _ ↦
    if 2 ≤ cs.length then runSqrtPL aU cs e
    else [1, 2].findSome? fun N ↦ runSqrtPP aU cs N e

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runSqrtPM` is correct**, for every list of poles. -/
theorem runSqrtPM_spec (heavy : Bool) (aU : UE) (cs : List EE) (e : UE) (ans : Bool)
    (h : runSqrtPM heavy aU cs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtPM at h
  by_cases hl0 : 2 ≤ cs.length ∧ heavy = true
  · rw [if_pos hl0] at h
    exact runSqrtPL_spec aU cs e ans h hC x ρ hx hR hG
  rw [if_neg hl0] at h
  rcases h2 : runSqrtPD aU cs e with _ | b
  · rw [h2] at h
    rcases h3 : runSqrtPEv aU cs e with _ | b
    · rw [h3] at h
      simp only [Option.orElse_none] at h
      split_ifs at h with hl
      · exact runSqrtPL_spec aU cs e ans h hC x ρ hx hR hG
      · obtain ⟨N, -, hN⟩ := List.exists_of_findSome?_eq_some h
        exact runSqrtPP_spec aU cs N e ans hN hC x ρ hx hR hG
    · rw [h3] at h
      obtain rfl : b = ans := by simpa using h
      exact runSqrtPEv_spec aU cs e b h3 hC x ρ hx hR hG
  · rw [h2] at h
    obtain rfl : b = ans := by simpa using h
    exact runSqrtPD_spec aU cs e b h2 hC x ρ hx hR hG

/-- **A square root over `exp b` above the other nodes**: the radicand rewritten with the
prefix `0 · z` (`lauData`), then `runSqrtPM` with the poles of `sqrtPMCands`, or `uDecideKP`
(no pole). -/
def uDecideLauM (b z e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 a] => (lauData b z a e).bind fun p ↦
      ((sqrtPMCands b p.2).bind fun c ↦
        runSqrtPM (decide (2 ≤ a.nodes.eraseDups.length)) c.1 c.2 p.2).orElse fun _ ↦ uDecideKP p.2
  | _ => none

/-- The rewriting of `uDecideLauM` applies (a gate for the tool; nothing is proved about it). -/
def lauMOK (b z e : UE) : Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 a] => (lauData b z a e).isSome
  | _ => false

/-- **`uDecideLauM` is correct** (the shape of `uDecideS_spec`), for every `b` and `z`. -/
theorem uDecideLauM_spec (b z e : UE) (ans : Bool) (h : uDecideLauM b z e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideLauM at h
  split at h
  · rename_i a _
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ρ', hR', hG', hval⟩ := lau_core (Kc := Kc) b z a e p.1 p.2 hp x ρ hR hG
    rw [← hval]
    rcases h1 : (sqrtPMCands b p.2).bind fun c ↦
        runSqrtPM (decide (2 ≤ a.nodes.eraseDups.length)) c.1 c.2 p.2 with _ | b'
    · rw [h1] at h
      exact uDecideKP_spec p.2 ans (by simpa using h) hC hconst x ρ' hx hR' hG'
    · rw [h1] at h
      obtain rfl : b' = ans := by simpa using h
      obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp h1
      exact runSqrtPM_spec _ c.1 c.2 p.2 b' hc hC x ρ' hx hR' hG'
  · cases h

end Uni
