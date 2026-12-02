import RischTragerBronstein.Mixed.UnifiedKappa
import RischTragerBronstein.Mixed.UnifiedTowerSearch

/-!
# A radicand rewritten: the exponential on top of the tower

A root over a tower of exponentials and logarithms is decided by the front ends on the tower of
its nodes in the order in which they occur (`EE.nodesOf`, post-order). For
`1/√(eˣ + 2 log x + x)` that order puts `log x` on top of `eˣ`: the radicand is `2t + (eˣ + x)`
of degree 1 in `t = log x`, and the decision is the Risch equation over the logarithmic level
(`kpDecideK`), which does not end (`prdePrimC`, the relations `mrel` over `ℚ(x)(eˣ)`). Written
`(2 log x + x) + eˣ`, the exponential is on top, the radicand `T + a₀` (`a₀ = 2 log x + x` not a
square) is pole-free of odd degree, and the decision is `keDecide`'s (`nontors_of_nonsquare`, the
Risch equation over the exponential level).

* `swapRun D n a a' e`: the root node `root n a` replaced by `root n a'` (`UE.subR`) after the
  check `a = a'` in the normal forms of the nodes of `e` (`REL.zeroNF`), then `D`;
  **`swap_core`**, **`swapRun_ok`** (`UOK D → UOK (swapRun D n a a')`, for every `a'`): the
  realization is the same field with `ρ (root n a)` at the new node; no extension.
* `expLast` (untrusted): the operands of the sums and products swapped so that those with an
  exponential come last. `uDecideXLS = swapE uDecideTw`, **`uDecideXLS_spec`**.
-/

set_option linter.unusedSectionVars false

open Polynomial Differential IntermediateField

namespace Uni

open UE

/-- Does `e` contain an exponential node? -/
def hasExpN (e : UE) : Bool :=
  e.nodes.any fun s ↦ match s with
    | .exp _ => true
    | _ => false

/-- Does `e` contain a logarithmic node? -/
def hasLogN (e : UE) : Bool :=
  e.nodes.any fun s ↦ match s with
    | .log _ => true
    | _ => false

/-- **The operands with an exponential last** (untrusted: checked by `swapRun`). -/
def expLast : UE → UE
  | .add a b =>
    if hasExpN (expLast a) && !hasExpN (expLast b) then .add (expLast b) (expLast a)
    else .add (expLast a) (expLast b)
  | .mul a b =>
    if hasExpN (expLast a) && !hasExpN (expLast b) then .mul (expLast b) (expLast a)
    else .mul (expLast a) (expLast b)
  | .neg a => .neg (expLast a)
  | .inv a => .inv (expLast a)
  | t => t

/-- **The decision after the radicand is rewritten**: `root n a` replaced by `root n a'` where
it stands in the field operations of `e`, `a = a'` checked in normal forms, then `D`. -/
def swapRun (D : UE → Option Bool) (n : ℕ) (a a' e : UE) : Option Bool :=
  if decide (UE.root n a ∈ e.nodes) && decide (UE.root n a' ∉ e.nodes) &&
      a'.nodes.all (fun m ↦ decide (m ∈ e.nodes)) &&
      decide (UE.root n a' ∈ (UE.subR (.root n a) (.root n a') e).nodes) &&
      e.nodes.all (fun m ↦ decide (m = .root n a) ||
        decide (m ∈ (UE.subR (.root n a) (.root n a') e).nodes)) &&
      REL.zeroNF e (.add a (.neg a')) then
    D (UE.subR (.root n a) (.root n a') e)
  else none

set_option maxHeartbeats 1600000 in
-- the realization and the generation
/-- **The core of `swapRun`**: under the checks, the decision of a correct `D` on the rewritten
expression is the decision on `e`. -/
theorem swap_core (D : UE → Option Bool) (hD : UOK D) (n : ℕ) (a a' e : UE)
    (hr : UE.root n a ∈ e.nodes) (hr' : UE.root n a' ∉ e.nodes)
    (ha' : ∀ m ∈ a'.nodes, m ∈ e.nodes)
    (hrE : UE.root n a' ∈ (UE.subR (.root n a) (.root n a') e).nodes)
    (hall : ∀ m ∈ e.nodes, m = .root n a ∨ m ∈ (UE.subR (.root n a) (.root n a') e).nodes)
    (hz : REL.zeroNF e (.add a (.neg a')) = true)
    (ans : Bool) (h : D (UE.subR (.root n a) (.root n a') e) = some ans)
    (K F : Type) [Field K] [Field F] [Algebra K F] [Differential K] [Differential F]
    [DifferentialAlgebra K F] [CharZero K] [CharZero F]
    (hC : ∀ c : K, c′ = 0) (hconst : ∀ z : F, z′ = 0 → z ∈ Set.range (algebraMap K F))
    (x : F) (ρ : UE → F) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  set r : UE := UE.root n a with hrdef
  set r' : UE := UE.root n a' with hr'def
  set eh := UE.subR r r' e with hehdef
  set ρ' : UE → F := fun m ↦ if m = r' then ρ r else ρ m with hρ'
  have hnod : ∀ m ∈ e.nodes, ρ' m = (RingHom.id F) (ρ m) := fun m hm ↦ by
    have hm' : m ≠ r' := fun h' ↦ hr' (h' ▸ hm)
    simp [hρ', hm']
  have hρr' : ρ' r' = ρ r := by simp [hρ']
  have hva : UE.val x ρ' a' = UE.val x ρ a' :=
    UE.val_hom (RingHom.id F) x ρ ρ' a' fun m hm ↦ hnod m (ha' m hm)
  have haa : UE.val x ρ a = UE.val x ρ a' := by
    have h0 := REL.zeroNF_val x ρ e _ hR hx hz
    simp only [UE.val] at h0
    linear_combination h0
  have hRh : Realizes x ρ' eh := by
    have := UE.realizes_hom (RingHom.id F) (fun _ ↦ rfl) x ρ ρ' e eh hR hnod fun m hm ↦ by
      rcases UE.nodes_subR r r' e m hm with h' | h'
      · exact Or.inl h'
      · simp only [hr'def, UE.nodes, List.mem_append, List.mem_singleton] at h'
        rcases h' with h' | h'
        · exact Or.inl (ha' m h')
        · refine Or.inr ⟨n, a', h', ?_⟩
          change ρ' r' ^ n = UE.val x ρ' a'
          rw [hρr', hR.1 n a hr, haa, hva]
    exact this
  have hval : UE.val x ρ' eh = UE.val x ρ e :=
    UE.val_subR (RingHom.id F) x ρ ρ' r r' (by change ρ' r' = ρ r; exact hρr') e
      fun m hm _ ↦ hnod m hm
  have hGh : Gen K x ρ' eh := by
    intro z
    have hle : adjoin K (insert x (ρ '' {t | t ∈ e.nodes})) ≤
        adjoin K (insert x (ρ' '' {t | t ∈ eh.nodes})) := by
      rw [adjoin_le_iff]
      rintro w (hw | ⟨m, hm, rfl⟩)
      · rw [hw]; exact subset_adjoin _ _ (Or.inl rfl)
      · rcases hall m hm with hmr | hm'
        · rw [hmr, ← hρr']
          exact subset_adjoin _ _ (Or.inr ⟨r', hrE, rfl⟩)
        · rw [show ρ m = ρ' m from (hnod m hm).symm]
          exact subset_adjoin _ _ (Or.inr ⟨m, hm', rfl⟩)
    exact hle (hG z)
  have key := hD eh ans h K F hC hconst x ρ' hx hRh hGh
  rw [key, hval]

/-- **`swapRun` is correct** for every correct decider `D` and every proposal `a'`. -/
theorem swapRun_ok (D : UE → Option Bool) (hD : UOK D) (n : ℕ) (a a' : UE) :
    UOK (swapRun D n a a') := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold swapRun at h
  split_ifs at h with hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨hr, hr'⟩, ha'⟩, hrE⟩, hall⟩, hz⟩ := hg
  exact swap_core D hD n a a' e hr hr' ha' hrE hall hz ans h K F hC hconst x ρ hx hR hG

/-- **The decision with the exponentials of the radicand last**: one root node `root n a`
whose radicand has an exponential and a logarithm, rewritten by `expLast` when that changes
it. -/
def swapE (D : UE → Option Bool) (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root n a] =>
    if hasExpN a && hasLogN a && expLast a != a then swapRun D n a (expLast a) e else none
  | _ => none

theorem swapE_ok (D : UE → Option Bool) (hD : UOK D) : UOK (swapE D) := by
  intro e ans h
  unfold swapE at h
  split at h
  · rename_i n a _
    split_ifs at h
    exact swapRun_ok D hD n a (expLast a) e ans h
  · cases h

theorem uDecideTw_ok : UOK uDecideTw := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  exact uDecideTw_spec e ans h hC hconst x ρ hx hR hG

/-- **`uDecideTw` on the radicand with its exponentials last.** -/
def uDecideXLS (e : UE) : Option Bool := swapE uDecideTw e

theorem uDecideXLS_ok : UOK uDecideXLS := swapE_ok uDecideTw uDecideTw_ok

/-- **`uDecideXLS` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideXLS_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (e : UE)
    (ans : Bool) (h : uDecideXLS e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideXLS_ok e ans h Kc E hC hconst x ρ hx hR hG

/-! ### The gate (untrusted): the light inputs of the family, and the others refused at once

On `B/rootₙ(a)` with `a` a polynomial in `x`, `log x` and the `exp(k x)`, the routes run the
Risch equation over a tower of two transcendentals, whose cost grows fast with the coefficients
(`1/√(eˣ + x log x)`: 0.3 s; `1/√(eˣ + 2 log x + x)`: 7 s; `1/√(eˣ + log x + x²)`: 12 s;
`1/√(eˣ + log² x + x)`: 23 s; `1/√(eˣ + log x/x)`, `1/√(e²ˣ + eˣ + log x)`, `1/∛(eˣ + log x)`: no
end). `xlLight`: a square root of a radicand `c xⁱ Tᵈ + α log x + β`, `T = eˣ`, `d` odd, `α ≠ 0`,
`α, β ∈ ℚ[x]`, `deg β ≤ deg α + 1` (`deg β ≤ deg α` with an exponential outside the root:
`eˣ/√(eˣ + 2 log x + x)` does not end; so do two powers of `T`, `eˣ + e³ˣ + log x`); those are
decided (`uDecideXLS`, or the routes in the parsed order when it puts `eˣ` on top).
`xlRefuse`: the others, the root in a denominator and no other denominator than the root and
polynomials in `x`: no answer, at once. -/

/-- Monomials `c xⁱ (log x)ʲ Tᵏ` (`T = eˣ`). -/
abbrev XLT := List ((ℕ × ℕ × ℕ) × ℚ)

/-- Add a monomial. -/
def xltAdd1 (p : XLT) (t : (ℕ × ℕ × ℕ) × ℚ) : XLT :=
  if p.any (fun u ↦ u.1 == t.1) then
    p.map fun u ↦ if u.1 == t.1 then (u.1, u.2 + t.2) else u
  else p ++ [t]

/-- The sum, without the zero coefficients. -/
def xltNorm (p : XLT) : XLT := (p.foldl xltAdd1 []).filter fun u ↦ u.2 != 0

def xltMul (p q : XLT) : XLT :=
  xltNorm (p.flatMap fun u ↦ q.map fun v ↦
    ((u.1.1 + v.1.1, u.1.2.1 + v.1.2.1, u.1.2.2 + v.1.2.2), u.2 * v.2))

/-- The positive integer `k` of `exp(k x)`. -/
def expMult (b : UE) : Option ℕ :=
  match polyOf b with
  | some p =>
    match CPoly.trim p with
    | [0, k] => if k.den = 1 ∧ 0 < k then some k.num.toNat else none
    | _ => none
  | none => none

/-- **A polynomial in `x`, `log x`, `eˣ`** (`exp(k x)` read as `Tᵏ`); the flag: an inverse of a
nonzero polynomial in `x` or the logarithm of another polynomial in `x` was met (then the
monomials are not the value: never light). -/
def xltOf : UE → Option (XLT × Bool)
  | .x => some ([((1, 0, 0), 1)], true)
  | .cst q => some ([((0, 0, 0), q)], true)
  | .add a b => do
    let p ← xltOf a
    let q ← xltOf b
    pure (xltNorm (p.1 ++ q.1), p.2 && q.2)
  | .mul a b => do
    let p ← xltOf a
    let q ← xltOf b
    pure (xltMul p.1 q.1, p.2 && q.2)
  | .neg a => (xltOf a).map fun p ↦ (p.1.map fun u ↦ (u.1, -u.2), p.2)
  | .inv a =>
    match polyOf a with
    | some p => if (CPoly.trim p).isEmpty then none else some ([((0, 0, 0), 1)], false)
    | none => none
  | .log b =>
    if b = .x then some ([((0, 1, 0), 1)], true)
    else (polyOf b).map fun _ ↦ ([((0, 0, 0), 1)], false)
  | .exp b => (expMult b).map fun k ↦ ([((0, 0, k), 1)], true)
  | _ => none

/-- An expression in `x` and the node `r` only. -/
def onlyRoot (r : UE) : UE → Bool
  | .x => true
  | .cst _ => true
  | .add a b => onlyRoot r a && onlyRoot r b
  | .mul a b => onlyRoot r a && onlyRoot r b
  | .neg a => onlyRoot r a
  | .inv a => onlyRoot r a
  | .root n a => UE.root n a == r
  | _ => false

/-- No exponential outside the roots. -/
def noExpOut : UE → Bool
  | .add a b => noExpOut a && noExpOut b
  | .mul a b => noExpOut a && noExpOut b
  | .neg a => noExpOut a
  | .inv a => noExpOut a
  | .exp _ => false
  | .atan _ => false
  | _ => true

/-- `exp(k x)` or `log x`. -/
def xlAtom : UE → Bool
  | .exp b => (expMult b).isSome
  | .log b => decide (b = .x)
  | _ => false

/-- The arguments of the inverses. -/
def invArgs : UE → List UE
  | .add a b => invArgs a ++ invArgs b
  | .mul a b => invArgs a ++ invArgs b
  | .neg a => invArgs a
  | .inv a => a :: invArgs a
  | _ => []

/-- **The family** (untrusted): one root node `root n a`, `a` a polynomial in `x`, `log x` and
the `exp(k x)` with a logarithm and an exponential, the root in a denominator, and no other
denominator than expressions in `x` and the root; the other nodes `exp(k x)`, `log x`. Returns `n` and the monomials of `a` (none when
an inverse of a polynomial in `x` was met or an exponential stands outside the root: never
light). -/
def xlFamily (e : UE) : Option (ℕ × XLT × Bool) :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root n a] =>
    if !(hasExpN a && hasLogN a) then none else
    match xltOf a with
    | some (m, clean) =>
      let r := UE.root n a
      if (invArgs e).all (onlyRoot r) && (invArgs e).any (fun b ↦ decide (r ∈ b.nodes)) &&
          e.nodes.all (fun s ↦ decide (s = r) || decide (s ∈ a.nodes) || xlAtom s) then
        some (n, if clean then m else [], noExpOut e)
      else none
    | none => none
  | _ => none

/-- The degree of a polynomial in `x` given by monomials (`0` for none). -/
def xDeg (m : XLT) : ℕ := m.foldl (fun d u ↦ max d u.1.1) 0

/-- **The light inputs**: a square root, one monomial `c xⁱ Tᵈ` with `T` (`d` odd), the constant
term `α log x + β` with `α ≠ 0` and `deg β ≤ deg α + 1`, or `deg β ≤ deg α` when an exponential
stands outside the root (`eˣ/√(eˣ + 2 log x + x)`: no end). -/
def xlLight (n : ℕ) (m : XLT) (noE : Bool) : Bool :=
  let mp := m.filter fun u ↦ u.1.2.2 ≠ 0
  let m0 := m.filter fun u ↦ u.1.2.2 = 0
  let α := m0.filter fun u ↦ u.1.2.1 = 1
  let β := m0.filter fun u ↦ u.1.2.1 = 0
  n == 2 && mp.length == 1 && mp.all (fun u ↦ u.1.2.2 % 2 == 1 && u.1.2.1 == 0) &&
    m0.all (fun u ↦ u.1.2.1 ≤ 1) && !α.isEmpty &&
    decide (xDeg β ≤ xDeg α + (if noE then 1 else 0))

/-- **Refused at once**: in the family and not light. -/
def xlRefuse (e : UE) : Bool :=
  match xlFamily e with
  | some (n, m, noE) => !xlLight n m noE
  | none => false

/-- **The decider of the family**: `uDecideXLS` on a light input of the family (none outside). -/
def uDecideXLG (e : UE) : Option Bool :=
  match xlFamily e with
  | some (n, m, noE) => if xlLight n m noE then uDecideXLS e else none
  | none => none

theorem uDecideXLG_ok : UOK uDecideXLG := by
  intro e ans h
  unfold uDecideXLG at h
  split at h
  · split_ifs at h
    exact uDecideXLS_ok e ans h
  · cases h

/-- **`uDecideXLG` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideXLG_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (e : UE)
    (ans : Bool) (h : uDecideXLG e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideXLG_ok e ans h Kc E hC hconst x ρ hx hR hG

end Uni
