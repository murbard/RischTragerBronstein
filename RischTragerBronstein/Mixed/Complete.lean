import RischTragerBronstein.Mixed.UnifiedSubE
import RischTragerBronstein.Mixed.UnifiedSubA
import RischTragerBronstein.Mixed.UnifiedSubst
import RischTragerBronstein.Mixed.UnifiedHalf
import RischTragerBronstein.Mixed.UnifiedTan
import RischTragerBronstein.Mixed.CurveGeneral
import RischTragerBronstein.Mixed.UnifiedInv
import RischTragerBronstein.Mixed.UnifiedRoot2
import RischTragerBronstein.Computable.HexpDegenerate

/-!
# Where completeness stands: one total decision on the largest class covered today

The target of the section "The completeness theorem" of the README is one total function
`integrate` on all elementary expressions with one theorem. This file assembles what the library
proves **today without a `none`**: a decidable class `Problem.cls` and a function

  `(p : Problem) → p.cls = true → Bool` (`Problem.decideClass`)

(no bound, no certificate argument, no search argument, no `Option`) with

  `Problem.decide_spec : p.Model Kc E v → (p.decideClass h = true ↔ HasElementaryIntegral v)`

in every differential field `E` over its constants `Kc` in which `v` is a value of the problem
(`Problem.Model`: `x′ = 1`, the nodes realized, `E` generated over `Kc` by `x` and the values of
the nodes). Nothing new is proved about integration: the theorem is an assembly of
`uDecide_spec`/`uDecide_total` (the class `uClass`), of the six readings whose
theorems hold for every decision function (`uDecideE0_spec`, `uDecideL0_spec`,
`uDecideA0_spec`, `uDecideL_spec`, `uDecideInv_spec`, `uDecideR2_spec`), of the two
trigonometric readings (`hDecideG_spec`, `tDecTanG_spec`) applied to `uDecide`, and of the
total decision on a geometrically irreducible curve (`algDecide_spec`, `algTotal`). Each class
is "the reading checks pass, and the read expression is in `uClass`": a check on the expression,
not a run of the integrator.

The class (`Problem.cls`):

* `Problem.uni e`, `e : UE` (`x`, `ℚ`, `+`, `·`, `−`, `⁻¹`, `root`, `exp`, `log`, `atan`):
  * `uClass e` — rational functions; towers of `exp`/`log` over `ℚ(x)` with independent nodes
    (`frontOK`); one root of a squarefree polynomial, of `c qᵏ`, or of a rational function;
    one root of a squarefree polynomial with a tower of `exp`/`log` over it (`radTower`,
    independent tower); two roots, one of a linear polynomial; two square roots of
    polynomials; three or more square roots of polynomials (`multiT`);
  * `clsE0 e` — `e = g(exp x)` with `g(v)/v ∈ uClass`;
  * `clsL0 e` — `e = g(log x)/x` with `g(u) ∈ uClass`;
  * `clsA0 e` — `e = g(atan x)/(1 + x²)` with `g(u) ∈ uClass`;
  * `clsL e`  — `e` in `log x`, the change of variable `u = log x` landing in `uClass`;
  * `clsInv e` — one radical of a polynomial with a rational root `r`, `s = 1/(x − r)` landing in
    `uClass` (`uDecideInv_spec`);
  * `clsR2 e` — two radicals of one radicand with coprime orders, read as powers of one radical
    in `uClass` (`uDecideR2_spec`);
* `Problem.trig e`, `e : TE` (`x`, `sin x`, `cos x`, nodes): `u = tan(x/2)` (`clsHalf`) or
  `t = tan x` (`clsTan`) landing in `uClass`;
* `Problem.curve F e`, `e` rational in `x`, `y` with `F(x, y) = 0` monic in `y`, certified
  geometrically irreducible by `curveCertC` (Eisenstein at an integer `|c| ≤ 20` or one place at
  infinity), `frontOKc F e`, no `exp`/`log` node (`clsCurve`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open UE

/-- No search for certificates. -/
def noSearch : (α : Type) → (UCert → Option α) → Option α := fun _ _ ↦ none

lemma uDecideS_noSearch (e : UE) : uDecideS noSearch e = uDecide e := rfl

/-! ### The classes, read from the expression -/

/-- The checks of `uDecideE0` (`e = g(exp x)`). -/
def chkE0 (e : UE) : Bool :=
  decide (tauE (sigE e) = e) && decide (UE.exp .x ∈ e.nodes) &&
    decide (UE.log .x ∉ (sigE e).nodes) && rootsPos (sigE e)

/-- `e = g(exp x)` and `g(v)/v` is in `uClass`. -/
def clsE0 (e : UE) : Bool := chkE0 e && uClass (expSubE e)

/-- The checks of `uDecideL0` (`e = g(log x)/x`, `g = x e`). -/
def chkL0 (e g : UE) : Bool :=
  logSubOK g && decide (g.nodes = e.nodes) && decide (UE.exp .x ∉ (sigL g).nodes) &&
    rootsPos (sigL g)

/-- `e = g(log x)/x` and `g(u)` is in `uClass`. -/
def clsL0 (e : UE) : Bool :=
  match divX e with
  | some g => chkL0 e g && uClass (sigL g)
  | none => false

/-- The checks of `uDecideA0` (`e = g(atan x)/(1 + x²)`). -/
def chkA0 (e g : UE) : Bool :=
  decide (tauA (sigA g) = g) && decide (UE.atan .x ∈ g.nodes) && decide (g.nodes = e.nodes) &&
    rootsPos (sigA g)

/-- `e = g(atan x)/(1 + x²)` and `g(u)` is in `uClass`. -/
def clsA0 (e : UE) : Bool :=
  match divX2 e with
  | some g => chkA0 e g && uClass (sigA g)
  | none => false

/-- The change of variable `u = log x` lands in `uClass`. -/
def clsL (e : UE) : Bool := logSubOK e && uClass (logSubE e)

/-- The candidates of `uDecideInv`: one radical `ⁿ√a`, `a` a polynomial, and its rational
roots `r`. -/
def invCands (e : UE) : List (ℚ × ℕ × UE) :=
  match e.nodes.eraseDups with
  | [.root n a] =>
    match polyOf a with
    | some p => (CPoly.ratRootsF p).map fun r ↦ (r, n, a)
    | none => []
  | _ => []

/-- The checks of `uDecideInv`. -/
def chkInv (n : ℕ) (a e : UE) (ze : UE × UE) : Bool :=
  e.nodes.all (fun m ↦ decide (m = UE.root n a)) && decide (UE.root n a ∈ e.nodes) &&
    ze.2.nodes.all (fun m ↦ decide (m = ze.1)) && decide (ze.1 ∈ ze.2.nodes)

/-- `s = 1/(x − r)` lands in `uClass`. -/
def clsInvAt (r : ℚ) (n : ℕ) (a e : UE) : Bool :=
  match polyOf a with
  | some p =>
    match invRadE r n a p e with
    | some ze => chkInv n a e ze && uClass ze.2
    | none => false
  | none => false

/-- One radical of a polynomial with a rational root `r`: `s = 1/(x − r)` lands in `uClass`. -/
def clsInv (e : UE) : Bool := (invCands e).any fun c ↦ clsInvAt c.1 c.2.1 c.2.2 e

/-- The candidates of `uDecideR2`: two radicals of one radicand with coprime orders. -/
def r2Cands (e : UE) : List (ℕ × ℕ × UE) :=
  match e.nodes.eraseDups with
  | [.root j₁ a₁, .root j₂ a₂] =>
    if a₁ = a₂ ∧ Nat.gcd j₁ j₂ = 1 ∧ 1 < j₁ ∧ 1 < j₂ then [(j₁, j₂, a₁)] else []
  | _ => []

/-- The checks of `uDecideR2`. -/
def chkR2 (j₁ j₂ : ℕ) (c d : ℤ) (a e : UE) (p : CPoly ℚ) (e' : UE) : Bool :=
  decide (c * j₁ + d * j₂ = 1) && decide (0 < j₁) && decide (0 < j₂) && !CPoly.isZero p &&
    e.nodes.all (fun n ↦ decide (n = .root j₁ a) || decide (n = .root j₂ a)) &&
    decide (UE.root j₁ a ∈ e.nodes) && decide (UE.root j₂ a ∈ e.nodes) &&
    e'.nodes.all (fun n ↦ decide (n = .root (j₁ * j₂) a)) &&
    decide (UE.root (j₁ * j₂) a ∈ e'.nodes)

/-- The radical of order `j₁ j₂` lands in `uClass`. -/
def clsR2At (j₁ j₂ : ℕ) (a e : UE) : Bool :=
  match polyOf a with
  | some p =>
    match r2Sig j₁ j₂ a e with
    | some e' => chkR2 j₁ j₂ (Nat.gcdA j₁ j₂) (Nat.gcdB j₁ j₂) a e p e' && uClass e'
    | none => false
  | none => false

/-- Two radicals of one radicand with coprime orders, as powers of one radical in `uClass`. -/
def clsR2 (e : UE) : Bool := (r2Cands e).any fun c ↦ clsR2At c.1 c.2.1 c.2.2 e

/-- **The class of unified expressions decided totally.** -/
def uClassC (e : UE) : Bool :=
  uClass e || clsE0 e || clsL0 e || clsA0 e || clsL e || clsInv e || clsR2 e

/-! ### Totality of each route -/

theorem uDecideE0_total (e : UE) (h : clsE0 e = true) : (uDecideE0 noSearch e).isSome = true := by
  simp only [clsE0, Bool.and_eq_true] at h
  unfold uDecideE0
  split_ifs with h1
  · exact uDecideS_total _ _ h.2
  · exact absurd h.1 h1

theorem uDecideL0_total (e : UE) (h : clsL0 e = true) : (uDecideL0 noSearch e).isSome = true := by
  unfold clsL0 at h
  unfold uDecideL0
  rcases hd : divX e with _ | g
  · rw [hd] at h; cases h
  · rw [hd] at h
    simp only [Bool.and_eq_true] at h
    rw [Option.bind_some]
    split_ifs with h1
    · exact uDecideS_total _ _ h.2
    · exact absurd h.1 h1

theorem uDecideA0_total (e : UE) (h : clsA0 e = true) : (uDecideA0 noSearch e).isSome = true := by
  unfold clsA0 at h
  unfold uDecideA0
  rcases hd : divX2 e with _ | g
  · rw [hd] at h; cases h
  · rw [hd] at h
    simp only [Bool.and_eq_true] at h
    rw [Option.bind_some]
    split_ifs with h1
    · exact uDecideS_total _ _ h.2
    · exact absurd h.1 h1

theorem uDecideL_total (e : UE) (h : clsL e = true) : (uDecideL noSearch e).isSome = true := by
  simp only [clsL, Bool.and_eq_true] at h
  unfold uDecideL
  rw [if_pos h.1]
  exact uDecideS_total _ _ h.2

/-! ### The decision on unified expressions -/

/-- The routes in order: `uDecide`, then the four changes of variable, each with `uDecide` on
the read expression. -/
def uDecideC5 (e : UE) : Option Bool :=
  ((((uDecide e).orElse fun _ ↦ uDecideE0 noSearch e).orElse fun _ ↦ uDecideL0 noSearch e).orElse
    fun _ ↦ uDecideA0 noSearch e).orElse fun _ ↦ uDecideL noSearch e

/-- `uDecideInv` at the first rational root that answers. -/
def decInv (e : UE) : Option Bool :=
  (invCands e).findSome? fun c ↦ uDecideInv noSearch c.1 c.2.1 c.2.2 e

/-- `uDecideR2` for two radicals of one radicand with coprime orders. -/
def decR2 (e : UE) : Option Bool :=
  (r2Cands e).findSome? fun c ↦ uDecideR2 noSearch c.1 c.2.1 (Nat.gcdA c.1 c.2.1)
    (Nat.gcdB c.1 c.2.1) c.2.2 e

/-- The routes in order: `uDecide`, the four changes of variable, then the two radical
normalizations, each with `uDecide` on the read expression. -/
def uDecideC (e : UE) : Option Bool :=
  ((uDecideC5 e).orElse fun _ ↦ decInv e).orElse fun _ ↦ decR2 e

lemma isSome_orElse_left {a : Option Bool} {b : Unit → Option Bool} (h : a.isSome = true) :
    (a.orElse b).isSome = true := by
  cases a with
  | none => cases h
  | some _ => rfl

lemma isSome_orElse_right {a : Option Bool} {b : Unit → Option Bool} (h : (b ()).isSome = true) :
    (a.orElse b).isSome = true := by
  cases a with
  | none => exact h
  | some _ => rfl

lemma findSome_isSome_of_any {β : Type} {l : List β} {f : β → Option Bool} {k : β → Bool}
    (hk : ∀ c, k c = true → (f c).isSome = true) (h : l.any k = true) :
    (l.findSome? f).isSome = true := by
  induction l with
  | nil => cases h
  | cons c l ih =>
    rw [List.findSome?_cons]
    cases hf : f c with
    | some b => rfl
    | none =>
      simp only [List.any_cons, Bool.or_eq_true] at h
      rcases h with h | h
      · have := hk c h; rw [hf] at this; cases this
      · exact ih h

theorem uDecideInv_total (r : ℚ) (n : ℕ) (a e : UE) (h : clsInvAt r n a e = true) :
    (uDecideInv noSearch r n a e).isSome = true := by
  unfold clsInvAt at h
  unfold uDecideInv
  rcases hp : polyOf a with _ | p
  · rw [hp] at h; cases h
  · rw [hp] at h
    dsimp only at h
    rw [Option.bind_some]
    rcases hz : invRadE r n a p e with _ | ze
    · rw [hz] at h; cases h
    · rw [hz] at h
      simp only [Bool.and_eq_true] at h
      rw [Option.bind_some]
      split_ifs with h1
      · exact uDecideS_total _ _ h.2
      · exact absurd h.1 h1

theorem uDecideR2_total (j₁ j₂ : ℕ) (a e : UE) (h : clsR2At j₁ j₂ a e = true) :
    (uDecideR2 noSearch j₁ j₂ (Nat.gcdA j₁ j₂) (Nat.gcdB j₁ j₂) a e).isSome = true := by
  unfold clsR2At at h
  unfold uDecideR2
  rcases hp : polyOf a with _ | p
  · rw [hp] at h; cases h
  · rw [hp] at h
    dsimp only at h
    rw [Option.bind_some]
    rcases hz : r2Sig j₁ j₂ a e with _ | e'
    · rw [hz] at h; cases h
    · rw [hz] at h
      simp only [Bool.and_eq_true] at h
      rw [Option.bind_some]
      split_ifs with h1
      · exact uDecideS_total _ _ h.2
      · exact absurd h.1 h1

theorem uDecideC5_total (e : UE)
    (h : (uClass e || clsE0 e || clsL0 e || clsA0 e || clsL e) = true) :
    (uDecideC5 e).isSome = true := by
  simp only [Bool.or_eq_true] at h
  unfold uDecideC5
  rcases h with (((h | h) | h) | h) | h
  · exact isSome_orElse_left (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left
      (uDecide_total e h))))
  · exact isSome_orElse_left (isSome_orElse_left (isSome_orElse_left (isSome_orElse_right
      (uDecideE0_total e h))))
  · exact isSome_orElse_left (isSome_orElse_left (isSome_orElse_right (uDecideL0_total e h)))
  · exact isSome_orElse_left (isSome_orElse_right (uDecideA0_total e h))
  · exact isSome_orElse_right (uDecideL_total e h)

theorem uDecideC_total (e : UE) (h : uClassC e = true) : (uDecideC e).isSome = true := by
  unfold uClassC at h
  unfold uDecideC
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact isSome_orElse_left (isSome_orElse_left (uDecideC5_total e (by
      simp only [Bool.or_eq_true]; exact h)))
  · exact isSome_orElse_left (isSome_orElse_right
      (findSome_isSome_of_any (fun c hc ↦ uDecideInv_total c.1 c.2.1 c.2.2 e hc) h))
  · exact isSome_orElse_right
      (findSome_isSome_of_any (fun c hc ↦ uDecideR2_total c.1 c.2.1 c.2.2 e hc) h)

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma orElse_eq_some {a : Option Bool} {b : Unit → Option Bool} {ans : Bool}
    (h : a.orElse b = some ans) : a = some ans ∨ b () = some ans := by
  cases a with
  | none => exact Or.inr h
  | some c => exact Or.inl h

/-- **Every answer of `uDecideC5` is the decision.** -/
theorem uDecideC5_spec (e : UE) (ans : Bool) (h : uDecideC5 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideC5 at h
  rcases orElse_eq_some h with h | h
  · rcases orElse_eq_some h with h | h
    · rcases orElse_eq_some h with h | h
      · rcases orElse_eq_some h with h | h
        · exact uDecide_spec e ans h hC hconst x ρ hx hR hG
        · exact uDecideE0_spec noSearch e ans h hC hconst x ρ hx hR hG
      · exact uDecideL0_spec noSearch e ans h hC hconst x ρ hx hR hG
    · exact uDecideA0_spec noSearch e ans h hC hconst x ρ hx hR hG
  · exact uDecideL_spec noSearch e ans h hC hconst x ρ hx hR hG

/-- **Every answer of `uDecideC` is the decision.** -/
theorem uDecideC_spec (e : UE) (ans : Bool) (h : uDecideC e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideC at h
  rcases orElse_eq_some h with h | h
  · rcases orElse_eq_some h with h | h
    · exact uDecideC5_spec e ans h hC hconst x ρ hx hR hG
    · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
      exact uDecideInv_spec noSearch c.1 c.2.1 c.2.2 e ans hc hC hconst x ρ hx hR hG
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    exact uDecideR2_spec noSearch c.1 c.2.1 _ _ c.2.2 e ans hc hC hconst x ρ hx hR hG

/-- `uDecide` in the shape required by the readings `hDecideG`, `tDecTanG`. -/
theorem uDecide_correct (e₀ : UE) (ans : Bool) (h : uDecide e₀ = some ans)
    (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K'] [Differential F']
    [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : UE.Realizes x ρ e₀) (hG : UE.Gen K' x ρ e₀) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀) :=
  uDecide_spec e₀ ans h hC hconst x ρ hx hR hG

/-! ### Trigonometric expressions: `u = tan(x/2)` and `t = tan x` -/

/-- `u = tan(x/2)` lands in `uClass`. -/
def clsHalf (e : TE) : Bool :=
  match TE.sig e with
  | some e' => halfOK e e' && uClass (.mul dxdu e')
  | none => false

/-- `t = tan x` lands in `uClass`. -/
def clsTan (e : TE) : Bool :=
  match tanSig e with
  | some e' => tanOK e e' && uClass (tanE e')
  | none => false

/-- **The class of trigonometric expressions decided totally.** -/
def tClassC (e : TE) : Bool := clsHalf e || clsTan e

/-- The two readings, each followed by `uDecide`. -/
def tDecideC (e : TE) : Option Bool :=
  (hDecideG uDecide e).orElse fun _ ↦ tDecTanG uDecide e

theorem hDecideU_total (e : TE) (h : clsHalf e = true) : (hDecideG uDecide e).isSome = true := by
  unfold clsHalf at h
  unfold hDecideG
  rcases hd : TE.sig e with _ | e'
  · rw [hd] at h; cases h
  · rw [hd] at h
    simp only [Bool.and_eq_true] at h
    rw [Option.bind_some, if_pos h.1]
    exact uDecide_total _ h.2

theorem tDecTanU_total (e : TE) (h : clsTan e = true) : (tDecTanG uDecide e).isSome = true := by
  unfold clsTan at h
  unfold tDecTanG
  rcases hd : tanSig e with _ | e'
  · rw [hd] at h; cases h
  · rw [hd] at h
    simp only [Bool.and_eq_true] at h
    rw [Option.bind_some, if_pos h.1]
    exact uDecide_total _ h.2

theorem tDecideC_total (e : TE) (h : tClassC e = true) : (tDecideC e).isSome = true := by
  simp only [tClassC, Bool.or_eq_true] at h
  unfold tDecideC
  rcases h with h | h
  · exact isSome_orElse_left (hDecideU_total e h)
  · exact isSome_orElse_right (tDecTanU_total e h)

theorem tDecideC_spec (e : TE) (ans : Bool) (h : tDecideC e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = C) (hCd : C′ = -S)
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) := by
  unfold tDecideC at h
  rcases orElse_eq_some h with h | h
  · exact hDecideG_spec uDecide uDecide_correct e ans h
      hC hconst x S C ρ hx hS hCd hSC hR hG
  · exact tDecTanG_spec uDecide uDecide_correct e ans h
      hC hconst x S C ρ hx hS hCd hSC hR hG

end Uni

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

/-- The certificate of geometric irreducibility of a curve (the same search as the tool's
`curveCert`): one place at infinity, or Eisenstein's criterion at an integer `|c| ≤ 20`. -/
def curveCertC (Fq : BPoly ℚ) : Option (Bool × ℚ) :=
  if curveChk Fq true 0 then some (true, 0)
  else ((List.range 41).map fun i : ℕ ↦ ((i : ℚ) - 20)).findSome? fun c ↦
    if curveChk Fq false c then some (false, c) else none

lemma curveCertC_chk {Fq : BPoly ℚ} {b : Bool} {c : ℚ} (h : curveCertC Fq = some (b, c)) :
    curveChk Fq b c = true := by
  unfold curveCertC at h
  split_ifs at h with h0
  · cases h; exact h0
  · obtain ⟨c', -, hc'⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at hc' with h1
    cases hc'; exact h1

/-- **The class on a curve**: the curve is certified, the expression is rational in `x`, `y`
(no `exp`, `log` node) and passes `frontOKc`. -/
def clsCurve (Fq : BPoly ℚ) (e : EE) : Bool :=
  (curveCertC Fq).isSome && frontOKc Fq e && e.nf && e.nodesOf.isEmpty

/-- The decision on the curve: `algDecide` with the certificate of `curveCertC`. -/
def decideCurve (Fq : BPoly ℚ) (e : EE) : Option Bool :=
  (curveCertC Fq).bind fun bc ↦ algDecide Fq bc.1 bc.2 e

theorem decideCurve_total (Fq : BPoly ℚ) (e : EE) (h : clsCurve Fq e = true) :
    (decideCurve Fq e).isSome = true := by
  simp only [clsCurve, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, hF⟩, hnf⟩, hno⟩ := h
  obtain ⟨⟨b, c⟩, hbc⟩ := Option.isSome_iff_exists.mp hc
  have hchk := curveCertC_chk hbc
  unfold decideCurve
  rw [hbc, Option.bind_some]
  unfold algDecide
  rw [dif_pos hchk]
  unfold algTotal
  rw [dif_pos hF, if_pos (by simp [hnf, hno])]
  rfl

theorem decideCurve_spec (Fq : BPoly ℚ) (e : EE) (ans : Bool) (h : decideCurve Fq e = some ans)
    {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (hx : x′ = 1)
    (hy : (((toB Fq).map (mapRingHom (algebraMap ℚ Kc))).map (aeval x).toRingHom).eval y = 0)
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) :
    ans = true ↔ HasElementaryIntegral (evRaw x y e) := by
  unfold decideCurve at h
  obtain ⟨⟨b, c⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact algDecide_spec Fq b c e ans h hC hconst x y hx hy hgen

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT Curves.MT.Front Sup

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-! ### One input type, one class, one function, one theorem -/

/-- **An integration problem**: a unified expression; a trigonometric expression in `x`,
`sin x`, `cos x`; or a rational expression in `x`, `y` on the curve `F(x, y) = 0`. -/
inductive Problem
  | uni (e : UE)
  | trig (e : TE)
  | curve (F : Sup.BPoly ℚ) (e : EE)

namespace Problem

/-- **The class decided totally today** (a decidable check on the input). -/
def cls : Problem → Bool
  | .uni e => uClassC e
  | .trig e => tClassC e
  | .curve F e => clsCurve F e

/-- The decision with `none` outside the class. -/
def run : Problem → Option Bool
  | .uni e => uDecideC e
  | .trig e => tDecideC e
  | .curve F e => decideCurve F e

theorem run_total (p : Problem) (h : p.cls = true) : p.run.isSome = true := by
  cases p with
  | uni e => exact uDecideC_total e h
  | trig e => exact tDecideC_total e h
  | curve F e => exact decideCurve_total F e h

/-- **The total decision**: on the class, `elementary` (`true`) or `not elementary` (`false`).
No bound, no certificate, no search, no `Option`. -/
def decideClass (p : Problem) (h : p.cls = true) : Bool := p.run.get (p.run_total h)

/-- **The models of a problem**: `v` is the value of `p` in the differential field `E` over its
constants `Kc` — `x′ = 1`, the nodes realized by their defining equations (`root`: `θⁿ = a`;
`exp`: `θ′ = a′ θ`, `θ ≠ 0`; `log`: `θ′ = a′/a`; `atan`: `θ′ = a′/(1 + a²)`), `sin x`, `cos x`
with `S′ = C`, `C′ = −S`, `S² + C² = 1`, `y` a root of `F(x, ·)`, and `E` generated over `Kc` by
`x` and these values. -/
def Model (Kc E : Type u) [Field Kc] [Field E] [Algebra Kc E] [Differential E] [CharZero Kc]
    [CharZero E] :
    Problem → E → Prop
  | .uni e, v => ∃ (x : E) (ρ : UE → E), x′ = 1 ∧ UE.Realizes x ρ e ∧ UE.Gen Kc x ρ e ∧
      v = UE.val x ρ e
  | .trig e, v => ∃ (x S C : E) (ρ : TE → E), x′ = 1 ∧ S′ = C ∧ C′ = -S ∧ S ^ 2 + C ^ 2 = 1 ∧
      TE.Realizes x S C ρ e ∧ TE.Gen Kc x S C ρ e ∧ v = TE.val x S C ρ e
  | .curve F e, v => ∃ (x y : E), x′ = 1 ∧
      (((toB F).map (Polynomial.mapRingHom (algebraMap ℚ Kc))).map
        (Polynomial.aeval x).toRingHom).eval y = 0 ∧
      (∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) ∧ v = evRaw x y e

/-- **The completeness theorem on the class**: in every model, the total decision is `true`
exactly when the value has an elementary integral. -/
theorem decideClass_spec (p : Problem) (h : p.cls = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    p.decideClass h = true ↔ HasElementaryIntegral v := by
  have hs : p.run = some (p.decideClass h) := (Option.some_get _).symm
  cases p with
  | uni e =>
    obtain ⟨x, ρ, hx, hR, hG, rfl⟩ := hv
    exact uDecideC_spec e _ hs hC hconst x ρ hx hR hG
  | trig e =>
    obtain ⟨x, S, C, ρ, hx, hS, hCd, hSC, hR, hG, rfl⟩ := hv
    exact tDecideC_spec e _ hs hC hconst x S C ρ hx hS hCd hSC hR hG
  | curve F e =>
    obtain ⟨x, y, hx, hy, hgen, rfl⟩ := hv
    exact decideCurve_spec F e _ hs hC hconst x y hx hy hgen

/-- The class is decidable: `Problem.cls` is a Boolean function of the input. -/
instance : DecidablePred fun p : Problem ↦ p.cls = true := fun _ ↦ inferInstance

end Problem

end Uni
