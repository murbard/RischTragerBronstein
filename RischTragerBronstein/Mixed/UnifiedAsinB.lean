import RischTragerBronstein.Mixed.UnifiedEvenSub

/-!
# One arcsine over `y² = 1 − x⁴`: two forms of the radical, an expanded denominator, dependent
constant exponentials

* **`asnP1B`** (`asin(x²)²/(x + 1) + 2x asin(x²)/(√(1 − x⁴)(x + 1))`): the integrand writes the
  radical in two syntactic forms (three nodes, outside `asnP1Gate`); one of them replaced by the
  other on its real branch (`brRun`, `RealBranch`), then a93's `P1.p1D` (`asnP1BS_spec`).
* **a41#157**: the integrand `B′/(B² + 1)`, `B = x² + asin(x²) + exp(2/3) exp(√6/2)`, with the
  denominators expanded and `exp(4/3) exp(√6)` in place of `(exp(2/3) exp(√6/2))²`.
  - `exp(√6) = exp(√6/2)²` holds for the exponential function, not in every realization of the
    nodes: in the function semantics (`RealizesF`, whose `ExpRel` gives `exp(c₂) = exp(c₁)ᵏ` when
    `c₂ = k c₁`) the node `exp(c₂)` is replaced by the product `exp(c₁)ᵏ` (`xdRun`, `xdRun_okF`:
    `c₂ = k c₁` checked on linear forms `α + β a` in one atom `a`, `linA_val`); the relations
    carried to the new expression by `repl_F`;
  - the arctangent term is not visible in an expanded denominator `D = q₂ θ² + q₁ θ + q₀` (`θ` the
    arctangent): `B = θ + q₁/(2q₂)`, `c = q₀/q₂ − (q₁/(2q₂))²` checked constant at random points
    (untrusted, `sqCands`), and the integrand padded with `T − T`, `T = B′/(B² + c)` (`padRun`,
    `padRun_ok`: the same value and the same nodes), so that the existing search `AXS.cands` and
    the existing nonzero tests see the subterm `B·B + c`;
  - `axBCF`: `brRun` (one plan of `RealBranch`), the dependent exponentials, the constant nodes
    generalized (`cgN`), the padding, `axS` (`axBCF_spec`: in the function semantics under
    `RealBranch`; elementary only).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-! ### `P1.p1D` after the real branch of one radical -/

/-- **`P1.p1D` after one plan of `RealBranch`** (the two forms of `√(1 − x⁴)`). -/
def asnP1B (D0 : UE → Option Bool) (e : UE) : Option Bool :=
  match brFind e with
  | some pl =>
    if asnP1Gate (repl (.root pl.n pl.a) pl.term e) then brRun (P1.p1D D0) pl e else none
  | none => none

/-- **`asnP1B` is correct** under `RealBranch` for the plan of `brFind`, with `uDecideS` for the
remainder and any search. -/
theorem asnP1BS_spec (search : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : asnP1B (fun g ↦ uDecideS (search g) g) e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB : ∀ pl, brFind e = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold asnP1B at h
  split at h
  next pl hpl =>
    split_ifs at h
    have hD : UOK (P1.p1D (fun g ↦ uDecideS (search g) g)) := fun e ans h _ _ _ _ _ _ _ _ _ _
        hC hconst x ρ hx hR hG ↦ asnP1S_spec search e ans h hC hconst x ρ hx hR hG
    exact brRun_spec _ hD pl e ans h hC hconst x ρ hx hR hG (hB pl hpl)
  next => cases h

/-- **When to try `asnP1B`** (the tool's choice): one arctangent, two square roots, one of a
polynomial of degree at least `3`. -/
def asnP1BGate (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  decide (ns.length = 3) && (ns.any fun n ↦ match n with
    | .atan _ => true
    | _ => false) &&
  ns.any fun n ↦ match n with
    | .root 2 a => match polyOf a with
      | some P => decide (3 ≤ TP.pdeg P)
      | none => false
    | _ => false

/-! ### `asnEv` after the real branch of one radical -/

/-- **`asnEv` after one plan of `RealBranch`** (`exp(asin(x²))/√(1 − x⁴)`: the two forms of the
radical have the same image in `u`, refused by the injectivity check of the reading). -/
def asnEvB (D0 : UE → Option Bool) (e : UE) : Option Bool :=
  match brFind e with
  | some pl => brRun (asnEv D0) pl e
  | none => none

/-- **`asnEvB` is correct** under `RealBranch` for the plan of `brFind`, with `uDecideS` for the
remainder and any search. -/
theorem asnEvBS_spec (search : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : asnEvB (fun g ↦ uDecideS (search g) g) e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB : ∀ pl, brFind e = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold asnEvB at h
  split at h
  next pl hpl =>
    have hD : UOK (asnEv (fun g ↦ uDecideS (search g) g)) := fun e ans h _ _ _ _ _ _ _ _ _ _
        hC hconst x ρ hx hR hG ↦ asnEvS_spec search e ans h hC hconst x ρ hx hR hG
    exact brRun_spec _ hD pl e ans h hC hconst x ρ hx hR hG (hB pl hpl)
  next => cases h

/-! ### Correct in the function semantics -/

/-- **A decision function correct in the function semantics** (`RealizesF` in place of
`Realizes`). -/
def UOKF (D : UE → Option Bool) : Prop :=
  ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
    ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
    [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
    (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
    ∀ (x : F') (ρ : UE → F'), x′ = 1 → RealizesF x ρ e₀ → UE.Gen K' x ρ e₀ →
    (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀))

lemma UOK.toF {D : UE → Option Bool} (hD : UOK D) : UOKF D :=
  fun e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG ↦ hD e ans h K' F' hC hc x ρ hx hRF.1 hG

namespace XD

/-! ### Linear forms of constants in one atom -/

/-- `u = α + β a` (`a` an atom), when visible. -/
def linA (a : UE) (u : UE) : Option (ℚ × ℚ) :=
  if u = a then some (0, 1) else
  match u with
  | .cst q => some (q, 0)
  | .add b c => do
    let p ← linA a b
    let q ← linA a c
    pure (p.1 + q.1, p.2 + q.2)
  | .neg b => (linA a b).map fun p ↦ (-p.1, -p.2)
  | .mul b c => do
    let p ← linA a b
    let q ← linA a c
    if p.2 = 0 then pure (p.1 * q.1, p.1 * q.2)
    else if q.2 = 0 then pure (p.1 * q.1, p.2 * q.1) else none
  | .inv b => do
    let p ← linA a b
    if p.2 = 0 ∧ p.1 ≠ 0 then pure (p.1⁻¹, 0) else none
  | _ => none

lemma linA_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (a : UE) :
    ∀ (u : UE) (p : ℚ × ℚ), linA a u = some p →
      UE.val x ρ u = (p.1 : E) + (p.2 : E) * UE.val x ρ a := by
  intro u
  induction u with
  | x =>
    intro p h
    unfold linA at h
    split_ifs at h with hu
    · obtain rfl := Option.some.inj h; rw [← hu]; simp
  | cst q =>
    intro p h
    unfold linA at h
    split_ifs at h with hu
    · obtain rfl := Option.some.inj h; rw [← hu]; simp
    · obtain rfl := Option.some.inj h; simp [UE.val]
  | add b c ihb ihc =>
    intro p h
    unfold linA at h
    split_ifs at h with hu
    · obtain rfl := Option.some.inj h; rw [← hu]; simp
    · obtain ⟨p1, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨p2, h2, h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      rw [UE.val, ihb p1 h1, ihc p2 h2]; push_cast; ring
  | mul b c ihb ihc =>
    intro p h
    unfold linA at h
    split_ifs at h with hu
    · obtain rfl := Option.some.inj h; rw [← hu]; simp
    · obtain ⟨p1, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨p2, h2, h⟩ := Option.bind_eq_some_iff.mp h
      rw [UE.val, ihb p1 h1, ihc p2 h2]
      split_ifs at h with hp1 hp2
      · obtain rfl := Option.some.inj h; rw [hp1]; push_cast; ring
      · obtain rfl := Option.some.inj h; rw [hp2]; push_cast; ring
  | neg b ihb =>
    intro p h
    unfold linA at h
    split_ifs at h with hu
    · obtain rfl := Option.some.inj h; rw [← hu]; simp
    · obtain ⟨p1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [UE.val, ihb p1 h1]; push_cast; ring
  | inv b ihb =>
    intro p h
    unfold linA at h
    split_ifs at h with hu
    · obtain rfl := Option.some.inj h; rw [← hu]; simp
    · obtain ⟨p1, h1, h⟩ := Option.bind_eq_some_iff.mp h
      split_ifs at h with hp
      obtain rfl := Option.some.inj h
      rw [UE.val, ihb p1 h1, hp.1]
      push_cast; simp
  | root n b _ =>
    intro p h
    unfold linA at h
    split_ifs at h with hu
    · obtain rfl := Option.some.inj h; rw [← hu]; simp
  | exp b _ =>
    intro p h
    unfold linA at h
    split_ifs at h with hu
    · obtain rfl := Option.some.inj h; rw [← hu]; simp
  | log b _ =>
    intro p h
    unfold linA at h
    split_ifs at h with hu
    · obtain rfl := Option.some.inj h; rw [← hu]; simp
  | atan b _ =>
    intro p h
    unfold linA at h
    split_ifs at h with hu
    · obtain rfl := Option.some.inj h; rw [← hu]; simp

/-- `c₂ = k c₁` on the linear forms in the atom `a`. -/
def linK (a c₁ c₂ : UE) (k : ℕ) : Bool :=
  match linA a c₁, linA a c₂ with
  | some p, some q => decide (q.1 = k * p.1) && decide (q.2 = k * p.2)
  | _, _ => false

lemma linK_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) {a c₁ c₂ : UE} {k : ℕ}
    (h : linK a c₁ c₂ k = true) : UE.val x ρ c₂ = (k : E) * UE.val x ρ c₁ := by
  unfold linK at h
  split at h
  · rename_i p q hp hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [linA_val x ρ a _ p hp, linA_val x ρ a _ q hq, h.1, h.2]
    push_cast; ring
  · cases h

/-! ### `exp(c₂)` replaced by `exp(c₁)ᵏ` -/

/-- The term `exp(c₁)ᵏ`. -/
def xdT (c₁ : UE) (k : ℕ) : UE := depPowU (.exp c₁) (k - 1)

/-- The checks: both exponentials are nodes, `k ≥ 1`, `c₂ = k c₁`, the replacement. -/
def xdOK (a c₁ c₂ : UE) (k : ℕ) (e : UE) : Bool :=
  decide (1 ≤ k) && decide (UE.exp c₁ ∈ e.nodes) && decide (UE.exp c₂ ∈ e.nodes) &&
    linK a c₁ c₂ k && replOK (.exp c₂) (xdT c₁ k) (repl (.exp c₂) (xdT c₁ k) e) e

/-- **`D` after `exp(c₂) ↦ exp(c₁)ᵏ`.** -/
def xdRun (D : UE → Option Bool) (a c₁ c₂ : UE) (k : ℕ) (e : UE) : Option Bool :=
  if xdOK a c₁ c₂ k e then D (repl (.exp c₂) (xdT c₁ k) e) else none

lemma xdRun_okF (D : UE → Option Bool) (hD : UOKF D) (a c₁ c₂ : UE) (k : ℕ) :
    UOKF (xdRun D a c₁ c₂ k) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hRF hG
  unfold xdRun at h
  split_ifs at h with hok
  unfold xdOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hk, h1⟩, h2⟩, hlin⟩, hrep⟩ := hok
  have hrt : UE.val x ρ (xdT c₁ k) = UE.val x ρ (.exp c₂) := by
    have hER := hRF.2.1 c₂ c₁ h2 h1 1 k (by
      rw [linK_val x ρ hlin]; push_cast; ring)
    rw [zpow_one, zpow_natCast] at hER
    rw [xdT, val_depPowU, Nat.sub_add_cancel hk]
    exact hER.symm
  obtain ⟨hR', hG', hval⟩ := repl_core _ _ _ e hrep x ρ hRF.1 hG hrt
  obtain ⟨hE', hRo'⟩ := repl_F _ _ _ e hrep x ρ hRF hrt
  have key := hD _ ans h K' F' hC hconst x _ hx ⟨hR', hE', hRo'⟩ hG'
  rw [hval] at key
  exact key

/-- The plan (untrusted): two exponentials of constants with `c₂ = k c₁`, `k ≥ 2`, the atom
among the nodes of the arguments. -/
def xdPlan (e : UE) : Option (UE × UE × UE × ℕ) :=
  let cs : List UE := e.nodes.eraseDups.filterMap fun n ↦ match n with
    | .exp c => if cstX c then some c else none
    | _ => none
  cs.findSome? fun c₁ ↦ cs.findSome? fun c₂ ↦
    if c₁ = c₂ then none else
    ((c₁.nodes ++ c₂.nodes ++ [UE.x]).eraseDups).findSome? fun a ↦
      match linA a c₁, linA a c₂ with
      | some p, some q =>
        let k : ℚ := if p.1 ≠ 0 then q.1 / p.1 else if p.2 ≠ 0 then q.2 / p.2 else 0
        if k.den = 1 ∧ 2 ≤ k ∧ k ≤ 64 ∧ linK a c₁ c₂ k.num.toNat then
          some (a, c₁, c₂, k.num.toNat)
        else none
      | _, _ => none

/-- **The dependent exponentials of constants in turn** (at most `fuel`), then `D`. -/
def xdN (D : UE → Option Bool) : ℕ → UE → Option Bool
  | 0, e => D e
  | fuel + 1, e =>
    match xdPlan e with
    | some (a, c₁, c₂, k) => xdRun (xdN D fuel) a c₁ c₂ k e
    | none => D e

lemma xdN_okF (D : UE → Option Bool) (hD : UOKF D) : ∀ fuel, UOKF (xdN D fuel)
  | 0 => hD
  | fuel + 1 => by
    intro e ans h
    unfold xdN at h
    split at h
    · next a c₁ c₂ k _ => exact xdRun_okF _ (xdN_okF D hD fuel) a c₁ c₂ k e ans h
    · exact hD e ans h

end XD

/-! ### The padding `e + (T − T)` -/

namespace PAD

/-- `e + (T + −T)`: the same value. -/
def padE (e T : UE) : UE := .add e (.add T (.neg T))

/-- The nodes of `T` are nodes of `e`. -/
def padOK (e T : UE) : Bool := T.nodes.all fun n ↦ decide (n ∈ e.nodes)

/-- **`D` on the padded integrand.** -/
def padRun1 (D : UE → Option Bool) (T e : UE) : Option Bool :=
  if padOK e T then D (padE e T) else none

lemma padRun1_ok (D : UE → Option Bool) (hD : UOK D) (T : UE) : UOK (padRun1 D T) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold padRun1 at h
  split_ifs at h with hok
  simp only [padOK, List.all_eq_true, decide_eq_true_eq] at hok
  have hsub : ∀ n ∈ (padE e T).nodes, n ∈ e.nodes := by
    intro n hn
    simp only [padE, UE.nodes, List.mem_append] at hn
    rcases hn with hn | (hn | hn)
    · exact hn
    · exact hok n hn
    · exact hok n hn
  have hsup : ∀ n ∈ e.nodes, n ∈ (padE e T).nodes := fun n hn ↦ by
    simp only [padE, UE.nodes, List.mem_append]; exact Or.inl hn
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
  have hR' : Realizes x ρ (padE e T) :=
    ⟨fun n a hn ↦ hRr n a (hsub _ hn), fun a hn ↦ hRe a (hsub _ hn),
      fun a hn ↦ hRl a (hsub _ hn), fun a hn ↦ hRa a (hsub _ hn),
      fun c hn hc P hP ↦ hRt c (hsub _ hn) hc P hP⟩
  have hG' : Gen K' x ρ (padE e T) := fun z ↦
    adjoin.mono _ _ _ (Set.insert_subset_insert (Set.image_mono fun n hn ↦ hsup n hn)) (hG z)
  have key := hD _ ans h K' F' hC hconst x ρ hx hR' hG'
  have hval : UE.val x ρ (padE e T) = UE.val x ρ e := by
    simp only [padE, UE.val]; ring
  rw [hval] at key
  exact key

/-! The completed squares (untrusted). -/

def padd : List UE → List UE → List UE
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => .add a b :: padd p q

def pmulU : List UE → List UE → List UE
  | [], _ => []
  | a :: p, q => padd (q.map (.mul a)) (.cst 0 :: pmulU p q)

/-- `u` as a polynomial in the node `θ` with coefficients expressions, when visible. -/
def polyInT (θ : UE) (u : UE) : Option (List UE) :=
  if u = θ then some [.cst 0, .cst 1] else
  if !(u.nodes.contains θ) then some [u] else
  match u with
  | .add a b => do pure (padd (← polyInT θ a) (← polyInT θ b))
  | .mul a b => do pure (pmulU (← polyInT θ a) (← polyInT θ b))
  | .neg a => (polyInT θ a).map (·.map .neg)
  | _ => none

/-- The denominators of `e` outside the nodes. -/
def invsP : UE → List UE
  | .add a b => invsP a ++ invsP b
  | .mul a b => invsP a ++ invsP b
  | .neg a => invsP a
  | .inv a => a :: invsP a
  | _ => []

/-- **The completed squares**: `(B, c)` with `D = q₂ (B² + c)` for a denominator `D` of `e`
quadratic in an arctangent `θ`, `B = θ + q₁/(2 q₂)`, `c` a nonzero rational (constant at random
points modulo `ℓ`). -/
def sqCands (e : UE) : List (UE × ℚ) :=
  let A := UE.x :: e.nodes
  let pts := AX.AXS.points A 3 60
  let ths := e.nodes.eraseDups.filter fun n ↦ match n with
    | .atan _ => true
    | _ => false
  if pts.isEmpty then [] else
  ((invsP e).eraseDups.flatMap fun D ↦ ths.filterMap fun θ ↦ do
    let p ← polyInT θ D
    match p with
    | [q0, q1, q2] =>
      let h : UE := .mul q1 (.inv (.mul (.cst 2) q2))
      let cE : UE := .add (.mul q0 (.inv q2)) (.neg (.mul h h))
      let vs ← pts.mapM fun pt ↦ AX.AXS.evD A pt cE
      match vs with
      | (v, dv) :: rest =>
        if dv = 0 ∧ rest.all (fun r ↦ r.1 = v ∧ r.2 = 0) then
          (AX.AXS.ratRec v).bind fun c ↦ if c ≠ 0 then some (UE.add θ h, c) else none
        else none
      | [] => none
    | _ => none)

/-- The arctangent term `B′/(B² + c)`. -/
def atT (Bc : UE × ℚ) : Option UE :=
  (dUE Bc.1).map fun dB ↦ .mul dB (.inv (.add (.mul Bc.1 Bc.1) (.cst Bc.2)))

/-- **`D` on the integrand padded with one completed square** (the first that decides). -/
def padRun (D : UE → Option Bool) (e : UE) : Option Bool :=
  (sqCands e).findSome? fun Bc ↦ (atT Bc).bind fun T ↦ padRun1 D T e

lemma padRun_ok (D : UE → Option Bool) (hD : UOK D) : UOK (padRun D) := by
  intro e ans h
  unfold padRun at h
  obtain ⟨Bc, -, hBc⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨T, -, hT⟩ := Option.bind_eq_some_iff.mp hBc
  exact padRun1_ok D hD T e ans hT

end PAD

/-! ### a41#157 -/

/-- **`D` after one plan of `RealBranch`, in the function semantics.** -/
def brRunF (D : UE → Option Bool) (pl : BRPlan) (e : UE) : Option Bool :=
  if pl.ok e then D (repl (.root pl.n pl.a) pl.term e) else none

/-- **`brRunF` is correct** in the function semantics with `RealBranch`, for `D` correct in the
function semantics. -/
theorem brRunF_spec (D : UE → Option Bool) (hD : UOKF D) (pl : BRPlan) (e : UE) (ans : Bool)
    (h : brRunF D pl e = some ans) {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hRF : RealizesF x ρ e) (hG : Gen K' x ρ e)
    (hB : RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold brRunF at h
  split_ifs at h with hok
  simp only [BRPlan.ok, Bool.and_eq_true] at hok
  obtain ⟨_, hrep⟩ := hok
  have hrt : UE.val x ρ pl.term = UE.val x ρ (.root pl.n pl.a) := by
    change UE.val x ρ pl.term = ρ (.root pl.n pl.a)
    exact hB.symm
  obtain ⟨hR', hG', hval⟩ := repl_core _ _ _ e hrep x ρ hRF.1 hG hrt
  obtain ⟨hE', hRo'⟩ := repl_F _ _ _ e hrep x ρ hRF hrt
  have key := hD _ ans h K' F' hC hconst x _ hx ⟨hR', hE', hRo'⟩ hG'
  rw [hval] at key
  exact key

/-- **a41#157**: one plan of `RealBranch`, the dependent exponentials of constants written as
powers, the constant nodes generalized, the padding with a completed square, `axS`. -/
def axBCF (e : UE) : Option Bool :=
  match brFind e with
  | some pl => brRunF (XD.xdN (cgN (PAD.padRun AX.axS) 3) 4) pl e
  | none => none

/-- **`axBCF` is correct** in the function semantics, under `RealBranch` for the plan of
`brFind`. -/
theorem axBCF_spec (e : UE) (ans : Bool) (h : axBCF e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hRF : RealizesF x ρ e) (hG : Gen K' x ρ e)
    (hB : ∀ pl, brFind e = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold axBCF at h
  split at h
  next pl hpl =>
    exact brRunF_spec _ (XD.xdN_okF _ (UOK.toF (cgN_ok _ (PAD.padRun_ok _ AX.axS_ok) 3)) 4)
      pl e ans h hC hconst x ρ hx hRF hG (hB pl hpl)
  next => cases h

/-- When to try `axBCF` (the tool's choice): an arcsine, and two exponentials of constants with
proportional arguments. -/
def axBCFGate (e : UE) : Bool := AX.axGate e && (XD.xdPlan e).isSome

end Uni
