import RischTragerBronstein.Mixed.ConstMumRoute

/-!
# Sextics with a rational Weierstrass point through the quintic model (a111)

`y² = q(v)`, `deg q = 6`, `q(x₀) = 0` for a rational `x₀`: with `X = 1/(v − x₀)`,
`W = y/(v − x₀)³`, the curve is `W² = X⁶ q(x₀ + 1/X)`, of degree 5 (`mob6`). `sexProp`
(untrusted) proposes the data, `biratRun` checks the three identities by zero tests and runs
a109's `uDecideSHMu` (Mumford pairs, a111's Cantor chains) on the model:

* `uDecideS6Mu`, **`uDecideS6Mu_spec`**;
* `uDecideSQ6Mu` (odd degree, the quartic's cubic model, the sextic's quintic model),
  **`uDecideSQ6Mu_spec`**;
* `uDecideCMu6 = uDecideE0G uDecideSQ6Mu` (`g(exp x)` as `g(v)/v`), **`uDecideCMu6_spec`**.

Every answer is *not elementary*. A sextic without a rational root has no model of odd degree
over `ℚ` and is not treated.
-/

namespace Uni

open UE CPoly Curves.MT.Front Differential Sup

/-- `X⁶ p(x₀ + 1/X)` (the reversed polynomial of `p(x + x₀)`, `deg p ≤ 6`). -/
def mob6 (p : CPoly ℚ) (x0 : ℚ) : CPoly ℚ :=
  let sh := Q4.shiftQ p x0
  CPoly.trim ((List.range 7).reverse.map fun i ↦ sh.getD i 0)

/-- A rational root of `q` among small fractions. -/
def ratRoot (q : CPoly ℚ) : Option ℚ :=
  let cands : List ℚ := [0, 1, -1, 2, -2, 1/2, -1/2, 3, -3, 1/3, -1/3, 3/2, -3/2, 4, -4, 1/4,
    -1/4, 5, -5, 2/3, -2/3, 6, -6]
  cands.find? fun c ↦ Kron.evalC q c = 0

/-- **The quintic model of a sextic** at a rational root (untrusted): `X = 1/(v − x₀)`,
`W = y X³`, `v = x₀ + 1/X`, `y = W/X³`. -/
def sexProp (q : CPoly ℚ) (r : UE) : Option (UE × UE × UE × UE × UE) :=
  if (CPoly.trim q).length ≠ 7 then none else
  match ratRoot q with
  | some x0 =>
    let Tv : UE := .inv (.add .x (.cst (-x0)))
    let PU := UE.hornerU (mob6 q x0) .x
    let Wt : UE := .root 2 PU
    some (Tv, .mul r (.mul Tv (.mul Tv Tv)), PU, .add (.cst x0) (.inv .x),
      .mul Wt (.mul (.inv .x) (.mul (.inv .x) (.inv .x))))
  | none => none

/-- **A sextic with constant coefficients and a rational root, residues on one line**: the
quintic model, then `uDecideSHMu` on it (`biratRun`). -/
def uDecideS6Mu (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 2 a] =>
    (polyOf a).bind fun q0 ↦
      (sexProp (CPoly.trim q0) (.root 2 a)).bind fun md ↦
        biratRun uDecideSHMu (.root 2 a) md.1 md.2.1 md.2.2.1 md.2.2.2.1 md.2.2.2.2 e
  | _ => none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideS6Mu` is correct.** -/
theorem uDecideS6Mu_spec (e : UE) (ans : Bool) (h : uDecideS6Mu e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideS6Mu at h
  split at h
  · obtain ⟨q0, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨md, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact biratRun_spec uDecideSHMu
      (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
        uDecideSHMu_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
      _ _ _ _ _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- Odd degree, the quartic's cubic model, the sextic's quintic model. -/
def uDecideSQ6Mu (e : UE) : Option Bool := (uDecideSQMu e).orElse fun _ ↦ uDecideS6Mu e

theorem uDecideSQ6Mu_spec (e : UE) (ans : Bool) (h : uDecideSQ6Mu e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSQ6Mu at h
  rcases orElse_some_T h with h | h
  · exact uDecideSQMu_spec e ans h hC hconst x ρ hx hR hG
  · exact uDecideS6Mu_spec e ans h hC hconst x ρ hx hR hG

/-- **`g(exp x)` on a constant curve, residues on one line** (`g(v)/v`; odd degree, a quartic
through its cubic model, or a sextic with a rational root through its quintic model): answers
only *not elementary*. -/
def uDecideCMu6 (e : UE) : Option Bool := uDecideE0G uDecideSQ6Mu e

/-- **`uDecideCMu6` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideCMu6_spec (e : UE) (ans : Bool) (h : uDecideCMu6 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideE0G_spec uDecideSQ6Mu
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideSQ6Mu_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
