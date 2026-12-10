import RischTragerBronstein.Mixed.UnifiedBirat
import RischTragerBronstein.Mixed.ConstQuartKap

/-!
# A cube root of a cubic, read on a model `W² = Δ(s)` by a projection (a124)

`∫ R(x, y) dx` on `y³ = P(x)`, `deg P = 3` (a curve of genus 1 with three places at infinity):
the decision of the tool went through the field of a branch point and the torsion search there
(minutes). Here, from a rational point `(x₀, c)` of the curve (the point at infinity when the
leading coefficient is a cube `c³`, else `x₀` with `P(x₀) = c³`, `c = 0` at a rational root), the
projection `s = (y − c)/(x − x₀)` (resp. `s = y − c x`) is a birational map onto
`W² = Δ(s)`, `deg Δ ≤ 4`: with `T = 1/(x − x₀)` (resp. `T = x`), `y′ = y T` (resp. `y`) and
`Q(T) = q₃T³ + q₂T² + q₁T + q₀` (`q₃ = c³`), `y′³ = Q(T)` becomes, with `y′ = cT + s`,
`A(s) T² + B(s) T + C(s) = 0`, `A = 3c²s − q₂`, `B = 3cs² − q₁`, `C = s³ − q₀`, so
`W = 2A(s)T + B(s)` has `W² = B² − 4AC`. The data are proposed here (untrusted) and checked by
the three identities of `biratRun` (zero tests in the normal forms of the nodes); any correct
decider then runs on the model.

* `Cube.cbrtQ` (a rational cube root), `Cube.cubeProp` (the data and the rational point of the
  model), `Cube.quartAtProp` (a83's cubic model of a quartic from a given rational point);
* `birat_ok` (`biratRun_spec` in the shape `UOK`), `cubeRun D e`, **`cubeRun_ok`**,
  `quartAtRun`, **`quartAtRun_ok`**, `cubeRunW` (both steps, a cubic model at the end),
  **`cubeRunW_ok`**: `UOK D → UOK (cubeRunW D)`;
* `Cube.revProp`, `revRun`, **`revRun_ok`**: a square root of even degree `d` read in
  `u = 1/(x − x₀)`, `w = y u^{d/2}`, `w² = uᵈ P(x₀ + 1/u)`: the two points at infinity become the
  points above `u = 0`, poles of the new integrand, which the deciders with poles certify (a118's
  model of a sextic at an irrational root: `OneRad.lean`).
-/

namespace Uni

open UE CPoly

/-- `uᵏ` as an expression (`u · u · … · 1`). -/
def powXU (u : UE) : ℕ → UE
  | 0 => .cst 1
  | k + 1 => .mul u (powXU u k)

namespace Cube

/-- The integer cube root of `n`, if `n` is a cube (binary search). -/
def icbrt (n : ℕ) : Option ℕ :=
  let rec go (lo hi : ℕ) : ℕ → Option ℕ
    | 0 => none
    | fuel + 1 =>
      if hi < lo then none else
      let m := (lo + hi) / 2
      if m ^ 3 = n then some m
      else if m ^ 3 < n then go (m + 1) hi fuel else go lo (m - 1) fuel
  go 0 (n + 1) 200

/-- A rational cube root of `q`, if there is one (untrusted). -/
def cbrtQ (q : ℚ) : Option ℚ := do
  let a ← icbrt q.num.natAbs
  let b ← icbrt q.den
  pure (if q < 0 then -(a : ℚ) / b else (a : ℚ) / b)

/-- `T³ P(x₀ + 1/T)` for a cubic `P` (the reversed polynomial of `P(x + x₀)`). -/
def revQ (p : CPoly ℚ) (x0 : ℚ) : CPoly ℚ :=
  let sh := Q4.shiftQ p x0
  (List.range 4).reverse.map fun i ↦ sh.getD i 0

/-- **The data of the projection** for the node `r = ∛p`, `p` a cubic (untrusted):
`(Xv, Wv, PU, Vx, Yx)` as `biratRun` reads them. -/
def cubeProp (p : CPoly ℚ) (r : UE) : Option ((UE × UE × UE × UE × UE) × Option ℚ) := do
  let p := CPoly.trim p
  if p.length ≠ 4 then none
  -- the rational point: at infinity (leading coefficient a cube), at a rational root, or at a
  -- small `x₀` with `p(x₀)` a rational cube
  let cands : List ℚ := [0, 1, -1, 2, -2, 3, -3, 1/2, -1/2, 4, -4, 5, -5, 1/3, -1/3, 3/2, -3/2,
    6, -6, 2/3, -2/3, 7, -7, 8, -8, 1/4, -1/4, 9, -9, 10, -10]
  let pt : Option (Option ℚ × ℚ) :=
    match cbrtQ (p.getD 3 0) with
    | some c => some (none, c)
    | none =>
      (cands.find? fun c ↦ Kron.evalC p c = 0).map (fun x0 ↦ (some x0, 0)) |>.orElse fun _ ↦
        cands.findSome? fun x0 ↦ (cbrtQ (Kron.evalC p x0)).map fun c ↦ (some x0, c)
  let (x0o, c) ← pt
  let Q : CPoly ℚ := match x0o with
    | none => p
    | some x0 => revQ p x0
  let q0 := Q.getD 0 0
  let q1 := Q.getD 1 0
  let q2 := Q.getD 2 0
  let Ap : CPoly ℚ := CPoly.trim [-q2, 3 * c ^ 2]
  let Bp : CPoly ℚ := CPoly.trim [-q1, 0, 3 * c]
  let Cp : CPoly ℚ := [-q0, 0, 0, 1]
  let Δ : CPoly ℚ := CPoly.trim (CPoly.sub (CPoly.mul Bp Bp) (CPoly.smul 4 (CPoly.mul Ap Cp)))
  if Ap = [] then none
  let (T, yp) : UE × UE := match x0o with
    | none => (.x, r)
    | some x0 =>
      let T : UE := .inv (.add .x (.cst (-x0)))
      (T, .mul r T)
  let Xv : UE := .add yp (.mul (.cst (-c)) T)
  let Wv : UE := .add (.mul (.cst 2) (.mul (UE.hornerU Ap Xv) T)) (UE.hornerU Bp Xv)
  let PU : UE := UE.hornerU Δ .x
  let Wt : UE := .root 2 PU
  let Tx : UE := .mul (.add Wt (.neg (UE.hornerU Bp .x))) (.inv (.mul (.cst 2) (UE.hornerU Ap .x)))
  let (Vx, Yx) : UE × UE := match x0o with
    | none => (Tx, .add (.mul (.cst c) Tx) .x)
    | some x0 => (.add (.cst x0) (.inv Tx), .add (.cst c) (.mul .x (.inv Tx)))
  -- the rational point `(s₀, B(s₀))` of the quartic model (`A(s₀) = 0`), none for a cubic model
  pure ((Xv, Wv, PU, Vx, Yx), if c = 0 then none else some (q2 / (3 * c ^ 2)))

/-- **The cubic model of a quartic `y² = q(s)` from a given rational point `(s₀, ±β)`**
(untrusted; a83's `quartProp` with the point given): at a root `s₀`, `T = 1/(s − s₀)`, `W = y T²`;
else `T = 1/(s − s₀)`, `Y = y T²` on a quartic with the square leading coefficient `q(s₀)`, then
a83's `sqModel`, composed by `sbs`. -/
def quartAtProp (q : CPoly ℚ) (r : UE) (x0 : ℚ) : Option (UE × UE × UE × UE × UE) :=
  if (CPoly.trim q).length ≠ 5 then none else
  let Tv : UE := .inv (.add .x (.cst (-x0)))
  if Kron.evalC q x0 = 0 then
    let PU := UE.hornerU (Q4.mobQ q x0) .x
    let Wt : UE := .root 2 PU
    some (Tv, .mul r (.mul Tv Tv), PU, .add (.cst x0) (.inv .x),
      .mul Wt (.mul (.inv .x) (.inv .x)))
  else
    let q' := Q4.mobQ q x0
    let r' := Q4.rootOf q'
    match Q4.sqModel q' r' with
    | some (Xh, Wh, PU, Vh, Yh) =>
      let Yv : UE := .mul r (.mul Tv Tv)
      match UE.sbs Tv Yv r' Xh, UE.sbs Tv Yv r' Wh with
      | some Xv, some Wv =>
        some (Xv, Wv, PU, .add (.cst x0) (.inv Vh), .mul Yh (.mul (.inv Vh) (.inv Vh)))
      | _, _ => none
    | none => none

/-- `uᵈ p(x₀ + 1/u)` for a polynomial `p` of degree at most `d` (the reversed polynomial of
`p(x + x₀)` padded to degree `d`). -/
def revD (p : CPoly ℚ) (d : ℕ) (x0 : ℚ) : CPoly ℚ :=
  let sh := Q4.shiftQ p x0
  CPoly.trim ((List.range (d + 1)).reverse.map fun i ↦ sh.getD i 0)

/-- **The data of `u = 1/(x − x₀)`** on `y² = p(x)`, `deg p = d` even: `w = y uᵈᐟ²`,
`w² = uᵈ p(x₀ + 1/u)`; the points at infinity go to `u = 0` (untrusted). -/
def revProp (p : CPoly ℚ) (r : UE) (x0 : ℚ) : Option (UE × UE × UE × UE × UE) := do
  let p := CPoly.trim p
  let d := p.length - 1
  if d % 2 = 1 ∨ d < 4 then none
  let Xv : UE := .inv (.add .x (.cst (-x0)))
  let Wv : UE := .mul r (Uni.powXU Xv (d / 2))
  let PU : UE := UE.hornerU (revD p d x0) .x
  let Wt : UE := .root 2 PU
  pure (Xv, Wv, PU, .add (.cst x0) (.inv .x), .mul Wt (.inv (Uni.powXU .x (d / 2))))

end Cube

/-- `biratRun` is correct for a decider in the shape of `UOK`. -/
theorem birat_ok (D : UE → Option Bool) (hD : UOK D) (r Xv Wv PU Vx Yx : UE) :
    UOK (biratRun D r Xv Wv PU Vx Yx) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  exact biratRun_spec D (fun e₀ ans' h' K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      hD e₀ ans' h' K' F' hC' hc' x' ρ' hx' hR' hG')
    _ _ _ _ _ _ e ans h hC hconst x ρ hx hR hG

/-- **One cube root of a cubic, on the model of the projection**: `D s₀` on the model (`s₀` the
abscissa of the rational point of a quartic model, `none` for a cubic model). -/
def cubeRun (D : Option ℚ → UE → Option Bool) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 3 a] =>
    (polyOf a).bind fun p ↦
      (Cube.cubeProp p (.root 3 a)).bind fun d ↦
        biratRun (D d.2) (.root 3 a) d.1.1 d.1.2.1 d.1.2.2.1 d.1.2.2.2.1 d.1.2.2.2.2 e
  | _ => none

/-- **`cubeRun` is correct** for every correct `D`. -/
theorem cubeRun_ok (D : Option ℚ → UE → Option Bool) (hD : ∀ s, UOK (D s)) :
    UOK (cubeRun D) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold cubeRun at h
  split at h
  · obtain ⟨p, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact birat_ok _ (hD d.2) _ _ _ _ _ _ e ans h K F hC hconst x ρ hx hR hG
  · cases h

/-- **A quartic `y² = q` read on a cubic model from the rational point at `s₀`**, then `D`. -/
def quartAtRun (D : UE → Option Bool) (s0 : ℚ) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 2 a] =>
    (polyOf a).bind fun q ↦
      (Cube.quartAtProp (CPoly.trim q) (.root 2 a) s0).bind fun d ↦
        biratRun D (.root 2 a) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 e
  | _ => none

/-- **`quartAtRun` is correct** for every correct `D`. -/
theorem quartAtRun_ok (D : UE → Option Bool) (hD : UOK D) (s0 : ℚ) : UOK (quartAtRun D s0) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold quartAtRun at h
  split at h
  · obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact birat_ok _ hD _ _ _ _ _ _ e ans h K F hC hconst x ρ hx hR hG
  · cases h

/-- **A square root of even degree read in `u = 1/(x − x₀)`**: the points at infinity become the
points above `u = 0`, poles of the new integrand; then `D`. -/
def revRun (D : UE → Option Bool) (x0 : ℚ) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 2 a] =>
    (polyOf a).bind fun p ↦
      (Cube.revProp p (.root 2 a) x0).bind fun d ↦
        biratRun D (.root 2 a) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 e
  | _ => none

/-- **`revRun` is correct** for every correct `D`. -/
theorem revRun_ok (D : UE → Option Bool) (hD : UOK D) (x0 : ℚ) : UOK (revRun D x0) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold revRun at h
  split at h
  · obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact birat_ok _ hD _ _ _ _ _ _ e ans h K F hC hconst x ρ hx hR hG
  · cases h

/-- **A cube root of a cubic on a cubic model**: the projection, then (for a quartic model) the
model of a83 from its rational point; `D` there. -/
def cubeRunW (D : UE → Option Bool) (e : UE) : Option Bool :=
  cubeRun (fun s ↦ match s with
    | none => D
    | some s0 => quartAtRun D s0) e

theorem cubeRunW_ok (D : UE → Option Bool) (hD : UOK D) : UOK (cubeRunW D) :=
  cubeRun_ok _ fun s ↦ match s with
    | none => hD
    | some s0 => quartAtRun_ok D hD s0

end Uni
