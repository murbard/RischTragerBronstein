/-
(a257) **An exponent that is exactly `∑ log(cⱼ) qⱼ(x)`** — the exact test behind the readings
`c^(k x) = exp(k log(c) x)` of the command-line tool.

The tool used to accept an exponent `a` as `k·log(c)·x` when the two expressions obtained by
replacing `log c` by `1` and by `2` were `k x` and `2 k x`: every `(k λ + m (λ − 1)(λ − 2)) x`
passed (`exp(ε x)/x` answered "elementary"). Here the test is an identity of polynomials in
atoms, with a theorem about the complex functions:

* `cval`, `cval_spec` — the rational value of an expression in rational numbers;
* `nlog`, `fv_nlog` — the logarithms of such expressions written `log(q)` (the same function);
* `linU cqs` — the expression `∑ⱼ log(cⱼ)·qⱼ(x)`, the `qⱼ` polynomials given by their
  coefficients (`polyU`, `fv_polyU`);
* `linChk a cqs`, **`linChk_spec`** — `Uni.HR.peq (nlog a) (linU cqs)`: then `a` and
  `∑ⱼ log(cⱼ)·qⱼ(x)` are the same function on `ℂ`;
* **`linChk_one`** — the case `a = k·log(c)·x`.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import RischTragerBronstein.Mixed.PowRead228

namespace Uni.LL257

open Uni.RM Uni.GE Uni.HR

/-- The rational value of an expression in rational numbers (`1/0 = 0`, as for the functions). -/
def cval : UE → Option ℚ
  | .cst q => some q
  | .add a b =>
    match cval a, cval b with
    | some p, some q => some (p + q)
    | _, _ => none
  | .mul a b =>
    match cval a, cval b with
    | some p, some q => some (p * q)
    | _, _ => none
  | .neg a => (cval a).map fun p ↦ -p
  | .inv a => (cval a).map fun p ↦ p⁻¹
  | _ => none

theorem cval_spec (z : ℂ) : ∀ (a : UE) (q : ℚ), cval a = some q → fv ov0 a z = (q : ℂ)
  | .cst c, q, h => by
    obtain rfl : c = q := by simpa [cval] using h
    rfl
  | .add a b, q, h => by
    simp only [cval] at h
    split at h
    · next p r ha hb =>
      obtain rfl := Option.some.inj h
      show fv ov0 a z + fv ov0 b z = ((p + r : ℚ) : ℂ)
      rw [cval_spec z a p ha, cval_spec z b r hb, Rat.cast_add]
    · cases h
  | .mul a b, q, h => by
    simp only [cval] at h
    split at h
    · next p r ha hb =>
      obtain rfl := Option.some.inj h
      show fv ov0 a z * fv ov0 b z = ((p * r : ℚ) : ℂ)
      rw [cval_spec z a p ha, cval_spec z b r hb, Rat.cast_mul]
    · cases h
  | .neg a, q, h => by
    simp only [cval, Option.map_eq_some_iff] at h
    obtain ⟨p, ha, rfl⟩ := h
    show -fv ov0 a z = ((-p : ℚ) : ℂ)
    rw [cval_spec z a p ha, Rat.cast_neg]
  | .inv a, q, h => by
    simp only [cval, Option.map_eq_some_iff] at h
    obtain ⟨p, ha, rfl⟩ := h
    show (fv ov0 a z)⁻¹ = ((p⁻¹ : ℚ) : ℂ)
    rw [cval_spec z a p ha, Rat.cast_inv]
  | .x, _, h => by simp [cval] at h
  | .root _ _, _, h => by simp [cval] at h
  | .exp _, _, h => by simp [cval] at h
  | .log _, _, h => by simp [cval] at h
  | .atan _, _, h => by simp [cval] at h

/-- The logarithms of expressions in rational numbers written `log(q)`. -/
def nlog : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (nlog a) (nlog b)
  | .mul a b => .mul (nlog a) (nlog b)
  | .neg a => .neg (nlog a)
  | .inv a => .inv (nlog a)
  | .root n a => .root n (nlog a)
  | .exp a => .exp (nlog a)
  | .log a =>
    match cval a with
    | some q => .log (.cst q)
    | none => .log (nlog a)
  | .atan a => .atan (nlog a)

theorem fv_nlog : ∀ e : UE, fv ov0 (nlog e) = fv ov0 e
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by
    show fv ov0 (nlog a) + fv ov0 (nlog b) = fv ov0 a + fv ov0 b
    rw [fv_nlog a, fv_nlog b]
  | .mul a b => by
    show fv ov0 (nlog a) * fv ov0 (nlog b) = fv ov0 a * fv ov0 b
    rw [fv_nlog a, fv_nlog b]
  | .neg a => by
    show -fv ov0 (nlog a) = -fv ov0 a
    rw [fv_nlog a]
  | .inv a => by
    show (fv ov0 (nlog a))⁻¹ = (fv ov0 a)⁻¹
    rw [fv_nlog a]
  | .root n a => by
    funext z
    show fv ov0 (nlog a) z ^ ((n : ℂ)⁻¹) = fv ov0 a z ^ ((n : ℂ)⁻¹)
    rw [fv_nlog a]
  | .exp a => by
    funext z
    show Complex.exp (fv ov0 (nlog a) z) = Complex.exp (fv ov0 a z)
    rw [fv_nlog a]
  | .log a => by
    funext z
    rw [nlog]
    split
    · next q hq =>
      show Complex.log (fv ov0 (.cst q) z) = Complex.log (fv ov0 a z)
      rw [cval_spec z a q hq]
      rfl
    · show Complex.log (fv ov0 (nlog a) z) = Complex.log (fv ov0 a z)
      rw [fv_nlog a]
  | .atan a => by
    funext z
    show Complex.arctan (fv ov0 (nlog a) z) = Complex.arctan (fv ov0 a z)
    rw [fv_nlog a]

/-- The expression of a polynomial given by its coefficients (Horner). -/
def polyU : List ℚ → UE
  | [] => .cst 0
  | c :: r => .add (.cst c) (.mul .x (polyU r))

/-- The value of a polynomial given by its coefficients. -/
noncomputable def polyV (z : ℂ) : List ℚ → ℂ
  | [] => 0
  | c :: r => (c : ℂ) + z * polyV z r

theorem fv_polyU (z : ℂ) : ∀ q : List ℚ, fv ov0 (polyU q) z = polyV z q
  | [] => by
    show ((0 : ℚ) : ℂ) = 0
    simp
  | c :: r => by
    show (c : ℂ) + z * fv ov0 (polyU r) z = (c : ℂ) + z * polyV z r
    rw [fv_polyU z r]

/-- The expression `∑ⱼ log(cⱼ)·qⱼ(x)`. -/
def linU : List (ℚ × List ℚ) → UE
  | [] => .cst 0
  | cq :: r => .add (.mul (.log (.cst cq.1)) (polyU cq.2)) (linU r)

/-- The value of `∑ⱼ log(cⱼ)·qⱼ(z)`. -/
noncomputable def linV (z : ℂ) : List (ℚ × List ℚ) → ℂ
  | [] => 0
  | cq :: r => Complex.log (cq.1 : ℂ) * polyV z cq.2 + linV z r

theorem fv_linU (z : ℂ) : ∀ l : List (ℚ × List ℚ), fv ov0 (linU l) z = linV z l
  | [] => by
    show ((0 : ℚ) : ℂ) = 0
    simp
  | cq :: r => by
    show Complex.log ((cq.1 : ℚ) : ℂ) * fv ov0 (polyU cq.2) z + fv ov0 (linU r) z = _
    rw [fv_polyU, fv_linU z r]
    rfl

/-- **The exact test**: `a`, its logarithms of rational numbers written `log(q)`, is
`∑ⱼ log(cⱼ)·qⱼ(x)` as a polynomial in atoms (`Uni.HR.peq`). -/
def linChk (a : UE) (cqs : List (ℚ × List ℚ)) : Bool := peq (nlog a) (linU cqs)

/-- **An exponent accepted by `linChk` is the function `∑ⱼ log(cⱼ)·qⱼ(z)`**, everywhere. -/
theorem linChk_spec {a : UE} {cqs : List (ℚ × List ℚ)} (h : linChk a cqs = true) (z : ℂ) :
    fv ov0 a z = linV z cqs := by
  rw [← fv_nlog a, peq_spec h z, fv_linU]

/-- **The case of one base**: `a = k·log(c)·x`. -/
theorem linChk_one {a : UE} {c k : ℚ} (h : linChk a [(c, [0, k])] = true) (z : ℂ) :
    fv ov0 a z = (k : ℂ) * Complex.log (c : ℂ) * z := by
  rw [linChk_spec h z]
  show Complex.log (c : ℂ) * (((0 : ℚ) : ℂ) + z * ((k : ℂ) + z * 0)) + 0 = _
  push_cast
  ring

end Uni.LL257
