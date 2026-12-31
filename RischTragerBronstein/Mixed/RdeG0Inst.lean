import RischTragerBronstein.Mixed.RdeG0Line
import RischTragerBronstein.Algebraic.NFInstances

/-!
# The parametric Risch equation over `C(x)`: the instances `C = ℚ` and `C = ℚ(i)`

`CPoly.prdeG` is generic in the computable constant field `R` (`Field`, `DecidableEq`, `CharZero`,
`HasRatRoots`, `HasNatTest`). Here it is instantiated at `ℚ` (`prdeQ`) and at the number field
`ℚ(i) = NFC.NF [1, 0, 1]` (`prdeQI`), with the specifications in a realization: a differential
field `E`, a field of constants `Kc` containing the image of `R`, `x` transcendental over `Kc`,
`x′ = 1`. The returned basis is a basis over `R` of the `R`-null space of the linear system (it
spans the `Kc`-null space); for `R = ℚ(i)` its coefficients are in `ℚ(i)`, not in `ℚ`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace CPoly.RdeG0

/-- `X² + 1`. -/
abbrev MI : CPoly ℚ := [1, 0, 1]

lemma irrI : Kron.irredQ MI = true := by decide +kernel

instance : Fact (Irreducible (toPoly MI)) := ⟨Kron.irredQ_sound _ irrI⟩

/-- `ℚ(i)`. -/
abbrev QI := NFC.NF MI

/-- `a + b i`. -/
def gi (a b : ℚ) : QI := NFC.mk MI [a, b]

/-- **The parametric Risch equation over `ℚ(x)`**, arbitrary coefficient. -/
def prdeQ (f : CPoly ℚ × CPoly ℚ) (ws : List (CPoly ℚ × CPoly ℚ)) :
    List (List ℚ × (CPoly ℚ × CPoly ℚ)) := prdeG f ws

/-- **The parametric Risch equation over `ℚ(i)(x)`**, arbitrary coefficient. -/
def prdeQI (f : CPoly QI × CPoly QI) (ws : List (CPoly QI × CPoly QI)) :
    List (List QI × (CPoly QI × CPoly QI)) := prdeG f ws

variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Soundness over `ℚ(i)`.** -/
theorem prdeQI_sound (ι : QI →+* Kc) (hC : ∀ c : Kc, c′ = 0) (x : E) (htr : Transcendental Kc x)
    (hx : x′ = 1) (f : CPoly QI × CPoly QI) (ws : List (CPoly QI × CPoly QI)) :
    ∀ r ∈ prdeQI f ws, (evAt ι x r.2)′ + evAt ι x f * evAt ι x r.2 =
      ∑ j ∈ Finset.range ws.length,
        algebraMap Kc E (ι (r.1.getD j 0)) * evAt ι x (ws.getD j ([], [1])) :=
  prdeG_sound_x ι hC x htr hx f ws

/-- **Completeness over `ℚ(i)`**: every solution in `Kc⟮x⟯`, parameters in `Kc ⊇ ℚ(i)`, is a
`Kc`-combination of the returned pairs. -/
theorem prdeQI_complete (ι : QI →+* Kc) (hC : ∀ c : Kc, c′ = 0) (x : E)
    (htr : Transcendental Kc x) (hx : x′ = 1) (f : CPoly QI × CPoly QI)
    (ws : List (CPoly QI × CPoly QI)) (c : List Kc) (z : E) (hz : z ∈ Kc⟮x⟯)
    (hE : z′ + evAt ι x f * z = ∑ j ∈ Finset.range ws.length,
      algebraMap Kc E (c.getD j 0) * evAt ι x (ws.getD j ([], [1]))) :
    ∃ β : List Kc,
      (∀ j, j < ws.length → c.getD j 0 = ∑ k ∈ Finset.range (prdeQI f ws).length,
        β.getD k 0 * ι (((prdeQI f ws).getD k ([], ([], [1]))).1.getD j 0)) ∧
      z = ∑ k ∈ Finset.range (prdeQI f ws).length,
        algebraMap Kc E (β.getD k 0) * evAt ι x ((prdeQI f ws).getD k ([], ([], [1]))).2 :=
  prdeG_complete_x ι hC x htr hx f ws c z hz hE

/-- **Soundness over `ℚ`.** -/
theorem prdeQ_sound (hC : ∀ c : Kc, c′ = 0) (x : E) (htr : Transcendental Kc x)
    (hx : x′ = 1) (f : CPoly ℚ × CPoly ℚ) (ws : List (CPoly ℚ × CPoly ℚ)) :
    ∀ r ∈ prdeQ f ws, (evAt (algebraMap ℚ Kc) x r.2)′ +
        evAt (algebraMap ℚ Kc) x f * evAt (algebraMap ℚ Kc) x r.2 =
      ∑ j ∈ Finset.range ws.length, algebraMap Kc E (algebraMap ℚ Kc (r.1.getD j 0)) *
        evAt (algebraMap ℚ Kc) x (ws.getD j ([], [1])) :=
  prdeG_sound_x (algebraMap ℚ Kc) hC x htr hx f ws

/-- **Completeness over `ℚ`**, for every field of constants `Kc`. -/
theorem prdeQ_complete (hC : ∀ c : Kc, c′ = 0) (x : E) (htr : Transcendental Kc x) (hx : x′ = 1)
    (f : CPoly ℚ × CPoly ℚ) (ws : List (CPoly ℚ × CPoly ℚ)) (c : List Kc) (z : E)
    (hz : z ∈ Kc⟮x⟯)
    (hE : z′ + evAt (algebraMap ℚ Kc) x f * z = ∑ j ∈ Finset.range ws.length,
      algebraMap Kc E (c.getD j 0) * evAt (algebraMap ℚ Kc) x (ws.getD j ([], [1]))) :
    ∃ β : List Kc,
      (∀ j, j < ws.length → c.getD j 0 = ∑ k ∈ Finset.range (prdeQ f ws).length,
        β.getD k 0 * algebraMap ℚ Kc (((prdeQ f ws).getD k ([], ([], [1]))).1.getD j 0)) ∧
      z = ∑ k ∈ Finset.range (prdeQ f ws).length, algebraMap Kc E (β.getD k 0) *
        evAt (algebraMap ℚ Kc) x ((prdeQ f ws).getD k ([], ([], [1]))).2 :=
  prdeG_complete_x (algebraMap ℚ Kc) hC x htr hx f ws c z hz hE

end CPoly.RdeG0
