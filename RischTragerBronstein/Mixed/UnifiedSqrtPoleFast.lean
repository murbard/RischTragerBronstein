import RischTragerBronstein.Mixed.UnifiedSqrtPolePellL
import RischTragerBronstein.Mixed.UnifiedSqrtPell
import RischTragerBronstein.Mixed.UnifiedSqrtEven

/-!
# A square root over an exponential or a logarithm, with poles: the certificates alone

`uDecideSPPF`: on the first candidate of `sqrtPACands` (the node `√aU` and the poles of the
coefficient of the root, computed by the library and checked), the three Manin certificates
`runSqrtPL` (a combination of the poles, at least two poles), `runSqrtPD` (one pole, a radicand
of odd degree) and `runSqrtPEv` (a radicand of even degree), in this order, and nothing else: no
torsion oracle, no search bound. Each of them fails fast, so the function can be run before
`uDecideS` with the tool's certificate search, whose certificate `sqrtTowerP` runs the torsion
oracle of the curve without a limit (`√(T(T − 1)(T − 4) + x²)/(x(T − 1)(T − 4))`, `T = e²ˣ`:
no answer within 100 s, while the certificate of a combination of the poles takes 0.2 s).

`uDecideSPA`: the chain of the tool's route `powP` as one function (`uDecideSPPL`, `uDecideSPPD`,
`uDecideSPPE`, `uDecideKP`, then `uDecideKE`), for the routes that normalize the expression first. The same shape
of correctness theorem (`uDecideSPPF_spec`, `uDecideSPA_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- **The three Manin certificates** on the first candidate of the library (`sqrtPACands`):
a combination of the poles, one pole in odd degree, even degree. No torsion oracle. -/
def uDecideSPPF (e : UE) : Option Bool :=
  (sqrtPACands e).head?.bind fun c ↦
    ((runSqrtPL c.1 c.2.1 e).orElse fun _ ↦ runSqrtPD c.1 c.2.1 e).orElse fun _ ↦
      runSqrtPEv c.1 c.2.1 e

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideSPPF` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideSPPF_spec (e : UE) (ans : Bool) (h : uDecideSPPF e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp h
  rcases h1 : runSqrtPL c.1 c.2.1 e with _ | b
  · rw [h1] at hc
    rcases h2 : runSqrtPD c.1 c.2.1 e with _ | b
    · rw [h2] at hc
      exact runSqrtPEv_spec c.1 c.2.1 e ans (by simpa using hc) hC x ρ hx hR hG
    · rw [h2] at hc
      obtain rfl : b = ans := by simpa using hc
      exact runSqrtPD_spec c.1 c.2.1 e b h2 hC x ρ hx hR hG
  · rw [h1] at hc
    obtain rfl : b = ans := by simpa using hc
    exact runSqrtPL_spec c.1 c.2.1 e b h1 hC x ρ hx hR hG

/-- **The chain of the tool's route `powP` for one square root over one exponential**: the
certificate of a combination of the poles, the certificate with `diff` steps and then the
deciders of `uDecideSPP` (the cubic solver, the algebraic certificate; a torsion oracle at three
bounds), the even degree, the pole-free case in odd degree, the pole-free case in even degree. -/
def uDecideSPA (e : UE) : Option Bool :=
  ((((uDecideSPPL e).orElse fun _ ↦ uDecideSPPD e).orElse fun _ ↦ uDecideSPPE e).orElse fun _ ↦
    uDecideKP e).orElse fun _ ↦ uDecideKE e

/-- **`uDecideSPA` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideSPA_spec (e : UE) (ans : Bool) (h : uDecideSPA e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSPA at h
  rcases h1 : uDecideSPPL e with _ | b
  · rw [h1] at h
    rcases h2 : uDecideSPPD e with _ | b
    · rw [h2] at h
      rcases h3 : uDecideSPPE e with _ | b
      · rw [h3] at h
        rcases h4 : uDecideKP e with _ | b
        · rw [h4] at h
          exact uDecideKE_spec e ans (by simpa using h) hC hconst x ρ hx hR hG
        · rw [h4] at h
          obtain rfl : b = ans := by simpa using h
          exact uDecideKP_spec e b h4 hC hconst x ρ hx hR hG
      · rw [h3] at h
        obtain rfl : b = ans := by simpa using h
        exact uDecideSPPE_spec e b h3 hC hconst x ρ hx hR hG
    · rw [h2] at h
      obtain rfl : b = ans := by simpa using h
      exact uDecideSPPD_spec e b h2 hC hconst x ρ hx hR hG
  · rw [h1] at h
    obtain rfl : b = ans := by simpa using h
    exact uDecideSPPL_spec e b h1 hC hconst x ρ hx hR hG

end Uni
