import RischTragerBronstein.Mixed.UnifiedExpSumLog
import RischTragerBronstein.Mixed.UnifiedExpSumBaseClass

/-!
# Sums of exponentials without sines and cosines: the deciders over `ℚ(i)` on real inputs

The deciders `xpDecideC`, `xlDecide` want the node `i = root(−1, 2)` in the expression (the
constants are `ℚ(i)`), which an input without sine and cosine does not have
(`log x (exp(x²) + eˣ)`). `runTrigN` adjoins `i` to the field inside its theorem; it is applied
to the expression `e + 0 · cos(0)`: the argument `0` has the sine `0` and the cosine `1` in
every field.

* **`Uni.runReal`** (`runReal_spec`): for a correct decision function `D` (`UOK D`), an answer of
  `runReal D e` is the decision for `e`, in every differential field generated over its
  constants by `x` and the values of the nodes of `e`;
* `Uni.xlDecideR`, `Uni.xpDecideR`: `runReal xlDecide`, `runReal xpDecideC` under the gate on the
  size of the expansion.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- `e + 0 · cos(0)`, as an expression with sines and cosines of the argument `0`. -/
def realN (e : UE) : UTN := .add (.u e) (.mul (.u (.cst 0)) (.cosK 0 1))

/-- **A decider over `ℚ(i)` on an expression without `i`**: `runTrigN D` on `e + 0 · cos(0)`. -/
def runReal (D : UE → Option Bool) (e : UE) : Option Bool := runTrigN D [.cst 0] (realN e)

/-- **Sums of exponentials of polynomials over `ℚ(x)(log u)`** (no sine or cosine). -/
def xlDecideR (e : UE) : Option Bool :=
  if xcount e ≤ 256 then runReal xlDecide e else none

/-- **Sums of exponentials of polynomials over `ℚ(x)`** (no sine or cosine). -/
def xpDecideR (e : UE) : Option Bool :=
  if xcount e ≤ 256 then runReal xpDecideC e else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma shadow_realN_nodes (e : UE) (s : UE) :
    s ∈ ((realN e).shadow [.cst 0]).nodes ↔ s ∈ e.nodes := by
  simp [realN, UTN.shadow, UTN.sumL, UTN.core, UE.nodes]

/-- **`runReal D` is correct** for a correct `D` (the shape of `uDecideS_spec`). -/
theorem runReal_spec (D : UE → Option Bool) (hD : UOK D) (e : UE) (ans : Bool)
    (h : runReal D e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  have hR' : Realizes x ρ ((realN e).shadow [.cst 0]) := by
    obtain ⟨r1, r2, r3, r4, r5⟩ := hR
    refine ⟨fun n a hm ↦ r1 n a ((shadow_realN_nodes e _).mp hm),
      fun a hm ↦ r2 a ((shadow_realN_nodes e _).mp hm),
      fun a hm ↦ r3 a ((shadow_realN_nodes e _).mp hm),
      fun a hm ↦ r4 a ((shadow_realN_nodes e _).mp hm),
      fun c hm ↦ r5 c ((shadow_realN_nodes e _).mp hm)⟩
  have hz0 : (UE.val x ρ (.cst 0))′ = 0 := by
    change (((0 : ℚ) : E))′ = 0
    exact Differential.deriv_ratCast_L _
  have key := runTrigN_spec D hD [.cst 0] (realN e) ans h hC x ρ (fun _ ↦ 0) (fun _ ↦ 1) hx hR'
    (fun j hj ↦ by
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      change (0 : E)′ = (UE.val x ρ (.cst 0))′ * 1
      rw [hz0, map_zero, zero_mul])
    (fun j hj ↦ by
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      change (1 : E)′ = -((UE.val x ρ (.cst 0))′ * 0)
      simp)
    (fun j _ ↦ by norm_num)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      rintro w (rfl | ⟨s, hs, rfl⟩)
      · exact subset_adjoin Kc _ (Set.mem_insert _ _)
      · exact subset_adjoin Kc _ (Set.mem_insert_of_mem _
          (Or.inr ⟨s, (shadow_realN_nodes e s).mpr hs, rfl⟩)))
  have hv : (realN e).val x ρ (fun _ ↦ (0 : E)) (fun _ ↦ (1 : E)) = UE.val x ρ e := by
    simp [realN, UTN.val, UE.val]
  rw [hv] at key
  exact key

theorem xlDecideR_spec (e : UE) (ans : Bool) (h : xlDecideR e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xlDecideR at h
  split_ifs at h
  exact runReal_spec xlDecide xlDecide_ok e ans h hC x ρ hx hR hG

theorem xpDecideR_spec (e : UE) (ans : Bool) (h : xpDecideR e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xpDecideR at h
  split_ifs at h
  exact runReal_spec xpDecideC xpDecideC_ok e ans h hC x ρ hx hR hG

end Spec

end Uni
