import RischTragerBronstein.Mixed.PowRead228
import RischTragerBronstein.Mixed.GermEq183
import RischTragerBronstein.Mixed.GoodPoint

/-!
# The reading checker `feq` beside sines and cosines (a242)

`Uni.HR.feq t a b` (a228, `PowRead228`) proves that two expressions of `Uni.UE` have the same
complex function near a rational point `t`. The expressions with sines and cosines
(`Uni.RM.UET`) are read through Euler's formulas (`UET.toUE`, the same function:
`UET.fv_toUE`), so the checker applies to the readings:

* `Uni.HR.feqT t a b := feq t a.toUE b.toUE`, **`feqT_spec`**: `a.fv` and `b.fv` agree near `t`;
* **`hei_feqT`**: then the two expressions have an elementary integral together, each over the
  differential field generated over `ℂ` by the germs at `t` of `x` and of the node functions of
  its reading through Euler's formulas (`hei_feq`).

The reciprocal of a cosine read through Euler's formulas is refused by `Uni.RM.goodChk`, which
also proves analyticity of the whole expression; the theorems above need `Good` only, which
puts no condition on a reciprocal:

* `Uni.HR.goodW t e`: `goodChk` below the sums, products, opposites and reciprocals at the top
  of `e`; **`goodW_spec`**: `Good t ov0 e`.

Used by the tool for the radicals of radicands equal up to a constant factor (`a155RadText`)
when the integrand has sines or cosines.
-/

open Differential Filter Topology

namespace Uni.HR

open Uni.RM Uni.GE

/-- **`feq` on the readings through Euler's formulas.** -/
def feqT (t : ℚ) (a b : UET) : Bool := feq t a.toUE b.toUE

/-- **`feqT` proves the equality of the complex functions near `t`.** -/
theorem feqT_spec {t : ℚ} {a b : UET} (h : feqT t a b = true) :
    a.fv =ᶠ[𝓝 (t : ℂ)] b.fv := by
  have h1 := feq_spec a.toUE b.toUE h
  filter_upwards [h1] with z hz
  rw [← UET.fv_toUE a z, ← UET.fv_toUE b z]
  exact hz

/-- **A reading checked by `feqT` is a reading of the function**: the input and the reading
have an elementary integral together, each in the germ field of its reading through Euler's
formulas. -/
theorem hei_feqT {t : ℚ} {a b : UET} (h : feqT t a b = true) (hg : Good (t : ℂ) ov0 a.toUE)
    (hg' : Good (t : ℂ) ov0 b.toUE) :
    HasElementaryIntegral (gR (t : ℂ) ov0 a.toUE) ↔
      HasElementaryIntegral (gR (t : ℂ) ov0 b.toUE) :=
  hei_feq h hg hg'

/-- **The conditions `Good` alone**: `goodChk` at the nodes, nothing asked of the sums, products,
opposites and reciprocals above them (`Good` asks nothing of them). -/
def goodW (t : ℚ) : UE → Bool
  | .add a b => goodW t a && goodW t b
  | .mul a b => goodW t a && goodW t b
  | .neg a => goodW t a
  | .inv a => goodW t a
  | .x => true
  | .cst _ => true
  | .root n a => goodChk [] t (.root n a)
  | .exp a => goodChk [] t (.exp a)
  | .log a => goodChk [] t (.log a)
  | .atan a => goodChk [] t (.atan a)

theorem goodW_spec {t : ℚ} : ∀ e : UE, goodW t e = true → Good (t : ℂ) ov0 e
  | .add a b, h => by
    simp only [goodW, Bool.and_eq_true] at h
    exact ⟨goodW_spec a h.1, goodW_spec b h.2⟩
  | .mul a b, h => by
    simp only [goodW, Bool.and_eq_true] at h
    exact ⟨goodW_spec a h.1, goodW_spec b h.2⟩
  | .neg a, h => by
    simp only [goodW] at h
    exact goodW_spec a h
  | .inv a, h => by
    simp only [goodW] at h
    exact goodW_spec a h
  | .x, _ => trivial
  | .cst _, _ => trivial
  | .root n a, h => by
    simp only [goodW] at h
    exact goodChk_spec (fun _ _ h ↦ by cases h) h
  | .exp a, h => by
    simp only [goodW] at h
    exact goodChk_spec (fun _ _ h ↦ by cases h) h
  | .log a, h => by
    simp only [goodW] at h
    exact goodChk_spec (fun _ _ h ↦ by cases h) h
  | .atan a, h => by
    simp only [goodW] at h
    exact goodChk_spec (fun _ _ h ↦ by cases h) h

/-- **The reading with the checks of the tool**: `feqT` and `goodW` on both sides. -/
theorem hei_feqTW {t : ℚ} {a b : UET} (h : feqT t a b = true) (hg : goodW t a.toUE = true)
    (hg' : goodW t b.toUE = true) :
    HasElementaryIntegral (gR (t : ℂ) ov0 a.toUE) ↔
      HasElementaryIntegral (gR (t : ℂ) ov0 b.toUE) :=
  hei_feqT h (goodW_spec _ hg) (goodW_spec _ hg')

end Uni.HR
