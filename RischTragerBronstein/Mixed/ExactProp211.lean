import RischTragerBronstein.Mixed.UnifiedRadTransE
import RischTragerBronstein.Mixed.UnifiedTrigRadEx

/-!
# Exact derivatives of products of the factors of the integrand (a211)

The inputs that survey194 left in its cause 2 after a198 (`cos x · atan(e^{eˣ}) + …`, a square
root of `cos(log((x² + 1)² + 1))` beside `eˣ`, a sine of `log(x^{2/3} + 1)/(3 − x³ − 2x)` beside
`√(x² + 3)`) are derivatives `F′` of a *product* `F = c ∏ aᵢ^{±1}` of factors `aᵢ` that occur in
the integrand: its nodes and the sums that are factors of its terms (`atoms`). The checkers of
exact derivatives (`RTX.rtCheckE`, `RTX.rtDecidePR`) accept such an `F` when it is proposed, but
no search proposed it: the candidates of `AXS.cands`, `RTS.cands`, `TRX.rxCands` are monomials in
the nodes and `u t/u′` for the atoms `u` among `x` and the transcendental nodes.

* **The search** (`cands`, untrusted). The atoms get values and derivatives modulo the prime
  `AXS.ell` at three points of the variety of the nodes (`AXS.points`, `AXS.evD`: dual numbers).
  Every product `G = ∏ aᵢ^{kᵢ}`, `kᵢ = ±1`, of at most `K` atoms (`K = 4` up to 20 atoms, else
  `3`; at most 48 atoms) has the value `V` and the derivative `V ∑ kᵢ aᵢ′/aᵢ` at the points,
  for a few multiplications each (`dfs`). The targets are the sums of at most three terms of
  the integrand and their complements (`targets`): a product whose derivative is proportional
  to a target at the three points (the ratios of the values at the points are looked up in a
  hash table) is a candidate `c G` for that part, `c ∈ ℚ` or `c ∈ ℚ κ` for a constant node `κ`
  (`i = √−1`) by rational reconstruction. The logarithms of the atoms are candidates for the
  logarithmic terms in the same way (`a′/a` proportional to a target). A cover of the terms by
  disjoint targets gives the proposal `F`, `Ls`; the terms left over go to `R` (accepted by the
  checker only when they are terms of `ldDecide`).
* **The decision** (`epDecide`): a proposal accepted by `RTX.rtDecidePR` (`R = 0`: the check
  `e − L = q F′` in normal forms reduced by the relations of the radicals, also after the
  normalization of a radical of a rational radicand) or by `RTX.rtCheckE` (`R ≠ 0`):
  *elementary*. **`epDecide_ok : UOK epDecide`**: the answer is the decision in every
  differential field generated over its constants by `x` and values realizing the nodes; the
  search is no part of the proof (`epDecideL_ok` holds for every list of proposals).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace EP211

open AX AXS

/-- **The atoms**: `x`, the nodes, and the sums that are factors of a term (a sum inside a sum
is not an atom of its own); `top`: directly inside a sum. -/
def atomsA : Bool → UE → List UE
  | _, .x => [.x]
  | _, .cst _ => []
  | top, .add a b => (if top then [] else [UE.add a b]) ++ atomsA true a ++ atomsA true b
  | _, .mul a b => atomsA false a ++ atomsA false b
  | top, .neg a => atomsA top a
  | _, .inv a => atomsA false a
  | _, .root n a => .root n a :: atomsA false a
  | _, .exp a => .exp a :: atomsA false a
  | _, .log a => .log a :: atomsA false a
  | _, .atan a => .atan a :: atomsA false a

/-- The data of an atom at the three points: the values, their inverses, the logarithmic
derivatives. -/
structure At where
  u : UE
  v : ℕ × ℕ × ℕ
  iv : ℕ × ℕ × ℕ
  w : ℕ × ℕ × ℕ

/-- The value and the derivative at the three points. -/
def ev3 (A : List UE) (pts : List (List ℕ)) (u : UE) : Option ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  match pts with
  | [p₁, p₂, p₃] => do
    let (v₁, d₁) ← evD A p₁ u
    let (v₂, d₂) ← evD A p₂ u
    let (v₃, d₃) ← evD A p₃ u
    pure ((v₁, v₂, v₃), (d₁, d₂, d₃))
  | _ => none

def mul3 (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (a.1 * b.1 % ell, a.2.1 * b.2.1 % ell, a.2.2 * b.2.2 % ell)

def add3 (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  ((a.1 + b.1) % ell, (a.2.1 + b.2.1) % ell, (a.2.2 + b.2.2) % ell)

def neg3 (a : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  ((ell - a.1) % ell, (ell - a.2.1) % ell, (ell - a.2.2) % ell)

def inv3 (a : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (invM a.1, invM a.2.1, invM a.2.2)

/-- The data of an atom, when its values at the points are nonzero. -/
def mkAt (A : List UE) (pts : List (List ℕ)) (u : UE) : Option At := do
  let (v, d) ← ev3 A pts u
  if v.1 = 0 ∨ v.2.1 = 0 ∨ v.2.2 = 0 then none
  let iv := inv3 v
  pure ⟨u, v, iv, mul3 d iv⟩

/-- The key of a triple of values: the ratios to the first one (`none` when it is zero). -/
def key3 (a : ℕ × ℕ × ℕ) : Option (ℕ × ℕ) :=
  if a.1 = 0 then none
  else
    let i := invM a.1
    some (a.2.1 * i % ell, a.2.2 * i % ell)

/-- The subsets of `0, …, n − 1` with at most three elements. -/
def small (n : ℕ) : List (List ℕ) :=
  let r := List.range n
  let s1 := r.map fun i ↦ [i]
  let s2 := r.flatMap fun i ↦ (r.filter (i < ·)).map fun j ↦ [i, j]
  let s3 := if 14 < n then [] else
    r.flatMap fun i ↦ (r.filter (i < ·)).flatMap fun j ↦ (r.filter (j < ·)).map fun k ↦ [i, j, k]
  s1 ++ s2 ++ s3

/-- **The targets**: the whole sum, the sums of at most three terms and their complements, each
with its values at the points (the key) and its value at the first point. -/
def targets (vals : List (ℕ × ℕ × ℕ)) : List ((ℕ × ℕ) × List ℕ × ℕ) :=
  let n := vals.length
  let all := List.range n
  let subs := (all :: (small n ++ (small n).map fun s ↦ all.filter fun i ↦ !s.contains i)).filter
    fun s ↦ !s.isEmpty
  subs.filterMap fun s ↦
    let t := s.foldl (fun acc i ↦ add3 acc (vals.getD i (0, 0, 0))) (0, 0, 0)
    (key3 t).map fun k ↦ (k, s, t.1)

/-- A product found: the factors with their signs, the terms covered, the constant modulo
`ℓ`. -/
abbrev Found := List (UE × Bool) × List ℕ × ℕ

/-- The test of one product: its derivative `V λ` proportional to a target. -/
def leaf (tb : Std.HashMap (ℕ × ℕ) (List ℕ × ℕ)) (V lam : ℕ × ℕ × ℕ) (sel : List (UE × Bool))
    (acc : List Found) : List Found :=
  let dV := mul3 V lam
  match key3 dV with
  | none => acc
  | some k =>
    match tb[k]? with
    | some (s, t₁) => (sel, s, t₁ * invM dV.1 % ell) :: acc
    | none => acc

/-- **The search**: the products of at most `k` more atoms, each with the exponent `1` or
`−1`. -/
def dfs (tb : Std.HashMap (ℕ × ℕ) (List ℕ × ℕ)) :
    List At → ℕ → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → List (UE × Bool) → List Found → List Found
  | [], _, _, _, _, acc => acc
  | a :: as, k, V, lam, sel, acc =>
    if k = 0 then acc else
    let acc := dfs tb as k V lam sel acc
    let V₁ := mul3 V a.v
    let l₁ := add3 lam a.w
    let s₁ := (a.u, true) :: sel
    let acc := dfs tb as (k - 1) V₁ l₁ s₁ (leaf tb V₁ l₁ s₁ acc)
    let V₂ := mul3 V a.iv
    let l₂ := add3 lam (neg3 a.w)
    let s₂ := (a.u, false) :: sel
    dfs tb as (k - 1) V₂ l₂ s₂ (leaf tb V₂ l₂ s₂ acc)

/-- The product of the selected factors. -/
def prodUE (sel : List (UE × Bool)) : UE :=
  match sel.reverse.map (fun p ↦ if p.2 then p.1 else UE.inv p.1) with
  | [] => .cst 1
  | f :: fs => fs.foldl UE.mul f

/-- The constant `c` (modulo `ℓ`) as a rational, or a rational times a constant node (its value
modulo `ℓ` given). -/
def cstUE (units : List (UE × ℕ)) (c : ℕ) : Option UE :=
  let small : ℚ → Bool := fun q ↦ decide (q.num.natAbs ≤ 4096) && decide (q.den ≤ 4096)
  ((ratRec c).bind fun q ↦ if small q then some (UE.cst q) else none).orElse fun _ ↦
    units.findSome? fun κ ↦
      (ratRec (c * invM κ.2 % ell)).bind fun q ↦
        if small q then some (UE.mul (.cst q) κ.1) else none

/-- The bound on the number of factors of a product, by the number of atoms. -/
def depthOf (n : ℕ) : ℕ := if n ≤ 20 then 4 else 3

/-- A cover of the terms by disjoint parts, the largest parts first: the parts chosen and the
terms left. -/
def cover {α : Type} (n : ℕ) (parts : List (List ℕ × α)) : List (List ℕ × α) × List ℕ :=
  let sorted := parts.mergeSort fun a b ↦ b.1.length ≤ a.1.length
  let r := sorted.foldl (fun (st : List (List ℕ × α) × List ℕ) p ↦
    if p.1.all (fun i ↦ st.2.contains i) then (st.1 ++ [p], st.2.filter fun i ↦ !p.1.contains i)
    else st) ([], List.range n)
  r

/-- The terms of the integrand: the expanded terms when they are few, else the summands. -/
def termsOf (e : UE) : List UE :=
  let ts := EXS.terms e
  if ts.length ≤ 48 then ts else
    let ss := RTX.RTS.sumTs e
    if ss.length ≤ 40 then ss else [e]

/-- **The proposals** `(F, R, Ls)` (untrusted). -/
def cands (e : UE) : List (UE × UE × List (ℚ × UE)) :=
  let A := UE.x :: e.nodes.eraseDups
  let pts := points A 3 60
  if pts.length ≠ 3 then [] else
  let ts := termsOf e
  match ts.mapM fun t ↦ (ev3 A pts t).map (·.1) with
  | none => []
  | some tv =>
  let tg := targets tv
  let tb : Std.HashMap (ℕ × ℕ) (List ℕ × ℕ) :=
    tg.foldl (fun m t ↦ if m.contains t.1 then m else m.insert t.1 t.2) {}
  let all := ((atomsA true e).eraseDups.filterMap (mkAt A pts)).take 48
  -- the constant atoms (`i = root(−1, 2)`) are units of the constants, not factors
  let ats := all.filter fun a ↦ a.w ≠ (0, 0, 0)
  let units : List (UE × ℕ) := (all.filter fun a ↦ a.w = (0, 0, 0)).filterMap fun a ↦
    match a.u with
    | .root _ _ => some (a.u, a.v.1)
    | _ => none
  let found := dfs tb ats (depthOf ats.length) (1, 1, 1) (0, 0, 0) [] []
  -- the products with the fewest factors first
  let found := found.reverse.mergeSort fun a b ↦ a.1.length ≤ b.1.length
  let fParts : List (List ℕ × (UE ⊕ (ℚ × UE))) := found.filterMap fun f ↦
    (cstUE units f.2.2).map fun c ↦ (f.2.1, Sum.inl (UE.mul c (prodUE f.1)))
  -- the logarithms of the atoms: `a′/a` proportional to a target
  let lParts : List (List ℕ × (UE ⊕ (ℚ × UE))) := ats.filterMap fun a ↦
    (key3 a.w).bind fun k ↦
      match tb[k]? with
      | some (s, t₁) =>
        (ratRec (t₁ * invM a.w.1 % ell)).bind fun q ↦
          if q.num.natAbs ≤ 4096 ∧ q.den ≤ 4096 then some (s, Sum.inr (q, a.u)) else none
      | none => none
  let (ch, left) := cover ts.length (fParts ++ lParts)
  let Fs := ch.filterMap fun p ↦ match p.2 with
    | .inl F => some F
    | .inr _ => none
  let Ls := ch.filterMap fun p ↦ match p.2 with
    | .inl _ => none
    | .inr L => some L
  if Fs.isEmpty && Ls.isEmpty then [] else
  let F := RTX.RTS.sumL Fs
  let R := RTX.RTS.sumL (left.map fun i ↦ ts.getD i (.cst 0))
  [(F, R, Ls)]

/-- **The decision by a list of proposals**: one is accepted by `RTX.rtDecidePR` (`R = 0`) or
by `RTX.rtCheckE` (the first eight). -/
def epDecideL (cs : List (UE × UE × List (ℚ × UE))) (e : UE) : Option Bool :=
  (cs.take 8).findSome? fun p ↦
    if p.2.1 = .cst 0 then RTX.rtDecidePR p.1 p.2.2 e
    else if RTX.rtCheckE e p.1 p.2.1 (.cst 0) p.2.2 then some true else none

/-- **`epDecideL` is correct, for every list of proposals.** -/
lemma epDecideL_ok (cs : List (UE × UE × List (ℚ × UE))) : UOK (epDecideL cs) := by
  intro e ans h
  unfold epDecideL at h
  obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hp with h0 hc
  · exact RTX.rtDecidePR_ok p.1 p.2.2 e ans hp
  · obtain rfl := Option.some.inj hp
    intro K' F' _ _ _ _ _ _ _ _ _ _ x ρ hx hR _
    exact ⟨fun _ ↦ RTX.rtCheckE_hei x ρ e p.1 p.2.1 _ p.2.2 hR hx hc, fun _ ↦ rfl⟩

/-- **Exact derivatives of products of the factors of the integrand: elementary.** -/
def epDecide (e : UE) : Option Bool := epDecideL (cands e) e

/-- **`epDecide` is correct**, in the shape of `uDecideS_spec`. -/
lemma epDecide_ok : UOK epDecide := fun e ans h ↦ epDecideL_ok (cands e) e ans h

/-- **Every answer of `epDecide` is the decision**: in every differential field generated over
its constants by `x` and values realizing the nodes of `e`. -/
theorem epDecide_spec (e : UE) (ans : Bool) (h : epDecide e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  epDecide_ok e ans h Kc E hC hconst x ρ hx hR hG

end EP211

end Uni
