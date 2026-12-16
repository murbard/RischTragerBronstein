import RischTragerBronstein.Mixed.UnifiedDepExpF
import RischTragerBronstein.Mixed.KEEvenWK
import RischTragerBronstein.Mixed.UnifiedKappa
import RischTragerBronstein.Mixed.UnifiedSqrtQuick
import RischTragerBronstein.Mixed.UnifiedSqrtBranchP
import RischTragerBronstein.Mixed.UnifiedRelPropE
import RischTragerBronstein.Mixed.UnifiedConstRoot

/-!
# Exponentials of polynomials with constant offsets (a129)

`exp(2x − 1)` beside `exp(1 − 2x)`, `exp(x + 1)` beside `exp x`, `exp(2x + 3)` beside `exp(3x)` and
`exp(2x/3 + 1/3)`: the arguments are `ℤ`-combinations of a few base polynomials plus rational
constants. Under `Realizes` every such node is *any* solution of its differential equation, so
`exp(aᵢ) = κᵢ ∏ₗ exp(b_l)^{K_{i,l}}` with nonzero constants `κᵢ` (no relation between them is
known): `affSplitRun_ok` (`Mixed/UnifiedDepExpF.lean`) reads the expression so, with fresh
constant nodes `exp(qᵢ)` for the `κᵢ`. The constants are then taken out by `cfRun_ok`
(`ConstFactor`): a global factor, and each base exponential rescaled by a product of powers of
constant nodes; when that needs roots of the constants, they are adjoined first
(`cstRootLiftList_ok`: an `L`-th root in a finite extension of the constants).

This file adds the planners (library code, not trusted: every plan is checked by
`AffSplitPlan.ok`, `CFPlan.ok`):

* `daLatPlans`: the bases are a `ℤ`-basis of the lattice spanned by the non-constant parts of the
  polynomial arguments (an integer echelon form with its unimodular transformation, so
  `U K = I`), in both orientations; the arguments may have rational coefficients
  (`exp(2x/3 + 1/3)`).
* `daCfPlan`: the scalings of `cfPlan`, solved also when the unknown scaling has a coefficient
  `k ≠ ±1` and the rest is divisible by `k` (`exp(2 − 2x)` read as `κ v⁻²` inside a square
  root); `daLift` predicts the order `L` of the roots of the constants that makes this possible.

and the decider `daDecide` (**`daDecide_ok`**: `UOK`, no hypothesis beyond `Realizes`) with the
downstream chain `daBig` (`cfChain`, `chainC`, `uDecideSQ`, `uDecideRelXEWK`, `uDecideKapRel`,
`uDecideRelB`, `uDecideRelX`, `twrRead`).

When the answer depends on the constants (`log(eˣ + 1)/(e^{−x−1} + 2)` is elementary for
`κ = 2`), the reading of `UnifiedDepExpF` Part 3 is used: `κ = exp(c₀)` transcendental, the
constants its integer powers (`ExpConstRel`, true of the real exponential by Hermite–Lindemann),
with the planner `daConstPlan?` (rational coefficients, `c₀` the rational gcd of the offsets):
**`daDecideH_spec`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly

/-! ### The downstream chain -/

/-- **The deciders run on the rewritten expression**, the fast ones first: `uDecideKFME`
(`g(exp x)` read as `g(v)/v`, one radical of a polynomial in `v`), the square-root deciders
without poles (`uDecideSQ`, `uDecideRelXEWK`, `uDecideKapRel`, `uDecideRelB`, `uDecideRelX`),
`uDecideKFM` after a change of variable `x = s w + r` (`twrRead`: `exp(−2x)` read as `exp(w)`),
then `cfChain` and `chainC`. -/
def daBig (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  ((((((((uDecideKFME search cert e).orElse fun _ ↦ uDecideSQ e).orElse fun _ ↦
    uDecideRelXEWK e).orElse fun _ ↦ uDecideKapRel e).orElse fun _ ↦ uDecideRelB e).orElse
    fun _ ↦ uDecideRelX e).orElse fun _ ↦ twrRead (uDecideKFM search cert) e).orElse fun _ ↦
    cfChain search cert e).orElse fun _ ↦ chainC search cert e

lemma daBig_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (daBig search cert) := by
  have hSQ : UOK uDecideSQ := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideSQ_spec e ans h hC hc x ρ hx hR hG
  have hKE : UOK (uDecideKFME search cert) := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKFME_spec search cert e ans h hC hc x ρ hx hR hG
  have hKM : UOK (uDecideKFM search cert) := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKFM_spec search cert e ans h hC hc x ρ hx hR hG
  exact (((((((hKE.orElse hSQ).orElse uDecideRelXEWK_ok).orElse uDecideKapRel_ok).orElse
    uDecideRelB_ok).orElse uDecideRelX_ok).orElse (twrRead_ok _ hKM)).orElse
    (cfChain_ok search cert)).orElse (chainC_ok search cert)

/-! ### The scalings of the constants -/

/-- `v / k` when every entry is divisible by `k ≠ 0`. -/
def daIntDiv (v : List ℤ) (k : ℤ) : Option (List ℤ) :=
  if k = 0 then none
  else if v.all (fun z ↦ z % k = 0) then some (v.map (· / k)) else none

/-- A constraint with one unknown scaling of any coefficient `k`, the rest divisible by `k`. -/
def daCfStep (σ : List (UE × List ℤ)) (c : CFLin × CFLin) : Option (UE × List ℤ) :=
  let r := lfEval σ (lfAdd c.1 (lfNeg c.2))
  match r.2.filter (fun p ↦ p.2 ≠ 0) with
  | [(t, k)] => (daIntDiv (vneg r.1) k).map fun s ↦ (t, s)
  | _ => none

def daCfSolve (cs : List (CFLin × CFLin)) : ℕ → List (UE × List ℤ) → List (UE × List ℤ)
  | 0, σ => σ
  | n + 1, σ =>
    match cs.findSome? (daCfStep σ) with
    | some p => daCfSolve cs n (σ ++ [p])
    | none => σ

/-- **The plan** with the divisible steps (checked by `CFPlan.ok` in `cfRun`). -/
def daCfPlan (e : UE) : CFPlan :=
  let ks := (e.nodes.filter cfCN).eraseDups
  let cs := (cfCons ks e).2
  ⟨ks, daCfSolve cs (cs.length + 1) []⟩

/-- Rational vectors. -/
def daVAddQ : List ℚ → List ℚ → List ℚ
  | [], w => w
  | a :: v, [] => a :: v
  | a :: v, b :: w => (a + b) :: daVAddQ v w

def daEvalQ (σ : List (UE × List ℚ)) (a : CFLin) : List ℚ × List (UE × ℤ) :=
  a.2.foldl (fun acc p ↦
    match σ.lookup p.1 with
    | some s => (daVAddQ acc.1 (s.map fun z ↦ (p.2 : ℚ) * z), acc.2)
    | none => (acc.1, cfAddTerm acc.2 p)) (a.1.map fun z ↦ (z : ℚ), [])

def daStepQ (σ : List (UE × List ℚ)) (c : CFLin × CFLin) : Option (UE × List ℚ) :=
  let r := daEvalQ σ (lfAdd c.1 (lfNeg c.2))
  match r.2.filter (fun p ↦ p.2 ≠ 0) with
  | [(t, k)] => some (t, r.1.map fun z ↦ -z / (k : ℚ))
  | _ => none

def daSolveQ (cs : List (CFLin × CFLin)) : ℕ → List (UE × List ℚ) → List (UE × List ℚ)
  | 0, σ => σ
  | n + 1, σ =>
    match cs.findSome? (daStepQ σ) with
    | some p => daSolveQ cs n (σ ++ [p])
    | none => σ

/-- **The order of the roots of the constants** that makes the scalings integral (`1` if none
is needed). -/
def daLift (e : UE) : ℕ :=
  let ks := (e.nodes.filter cfCN).eraseDups
  let cs := (cfCons ks e).2
  let σ := daSolveQ cs (cs.length + 1) []
  σ.foldl (fun acc p ↦ p.2.foldl (fun a z ↦ Nat.lcm a z.den) acc) 1

/-- **After the reading**: the constant factors taken out, with the divisible steps, else with
`cfPlan`, else the chain itself. -/
def daPost (D : UE → Option Bool) (w : UE) : Option Bool :=
  ((cfRun D (daCfPlan w) w).orElse fun _ ↦ cfRun D (cfPlan w) w).orElse fun _ ↦
    if cfHas w then none else D w

lemma daPost_ok (D : UE → Option Bool) (hD : UOK D) : UOK (daPost D) := by
  have h3 : UOK (fun w ↦ if cfHas w then none else D w) := by
    intro e ans h
    dsimp only at h
    split_ifs at h
    exact hD e ans h
  have h12 : UOK (fun w ↦ (cfRun D (daCfPlan w) w).orElse fun _ ↦ cfRun D (cfPlan w) w) :=
    fun w ans hw ↦ ((cfRun_ok D hD (daCfPlan w)).orElse (cfRun_ok D hD (cfPlan w))) w ans hw
  exact h12.orElse h3

/-! ### The lattice of the arguments -/

/-- The polynomial of an argument with rational coefficients (a constant denominator). -/
def daPoly? (a : UE) : Option (CPoly ℚ) := do
  let (n, d) ← UE.ratOf a
  match CPoly.trim d with
  | [c] => if c = 0 then none else some (CPoly.trim (CPoly.smul c⁻¹ n))
  | _ => none

/-- The exponential nodes with a polynomial argument of positive degree. -/
def daExps (e : UE) : List (UE × CPoly ℚ) :=
  (expNodes e).filterMap fun n ↦ match n with
    | .exp a => (daPoly? a).bind fun p ↦ if 2 ≤ p.length then some (a, p) else none
    | _ => none

/-- Integer rows: `r - q s`. -/
def daRowSub (r s : List ℤ) (q : ℤ) : List ℤ :=
  (List.range (max r.length s.length)).map fun i ↦ r.getD i 0 - q * s.getD i 0

/-- One column of the echelon form: the rows (value, transformation) with a nonzero entry at
`c` reduced to one (Euclid on the entries), then the others. -/
def daColStep : ℕ → ℕ → List (List ℤ × List ℤ) → Option (List ℤ × List ℤ) × List (List ℤ × List ℤ)
  | 0, _, rows => (none, rows)
  | fuel + 1, c, rows =>
    let nz := rows.filter fun r ↦ r.1.getD c 0 ≠ 0
    let zs := rows.filter fun r ↦ r.1.getD c 0 = 0
    match nz with
    | [] => (none, rows)
    | [p] => (some p, zs)
    | p₀ :: ps =>
      let p := ps.foldl (fun b r ↦ if (r.1.getD c 0).natAbs < (b.1.getD c 0).natAbs then r else b) p₀
      let others := (p₀ :: ps).erase p
      let red := others.map fun r ↦
        let q := r.1.getD c 0 / p.1.getD c 0
        (daRowSub r.1 p.1 q, daRowSub r.2 p.2 q)
      daColStep fuel c (p :: (red ++ zs))

/-- The echelon form: pivot rows (value, transformation, pivot column). -/
def daEch (fuel : ℕ) : ℕ → ℕ → List (List ℤ × List ℤ) → List (List ℤ × List ℤ × ℕ)
  | 0, _, _ => []
  | n + 1, c, rows =>
    match daColStep fuel c rows with
    | (some p, rest) => (p.1, p.2, c) :: daEch fuel n (c + 1) rest
    | (none, rest) => daEch fuel n (c + 1) rest

/-- The coordinates of an integer row in the echelon basis (`none` if not integral). -/
def daCoords (basis : List (List ℤ × List ℤ × ℕ)) (v : List ℤ) : Option (List ℤ) :=
  let r := basis.foldl (fun (acc : Option (List ℤ × List ℤ)) b ↦ acc.bind fun (w, ks) ↦
    let piv := b.1.getD b.2.2 0
    let a := w.getD b.2.2 0
    if piv = 0 then none
    else if a % piv ≠ 0 then none
    else some (daRowSub w b.1 (a / piv), ks ++ [a / piv])) (some (v, []))
  r.bind fun (w, ks) ↦ if w.all (· = 0) then some ks else none

/-- The candidate plans: the lattice of the non-constant parts, both orientations. -/
def daLatPlans (e : UE) : List AffSplitPlan :=
  let xs := daExps e
  if xs.length < 2 then [] else
  let nc : List (List ℚ) := xs.map fun (_, p) ↦ p.tail
  let D : ℕ := nc.foldl (fun acc v ↦ v.foldl (fun a z ↦ Nat.lcm a z.den) acc) 1
  let iv : List (List ℤ) := nc.map fun v ↦ v.map fun z ↦ (z * (D : ℚ)).num
  let r := xs.length
  let rows : List (List ℤ × List ℤ) := (iv.zip (List.range r)).map fun (v, i) ↦
    (v, (List.range r).map fun j ↦ if i = j then 1 else 0)
  let dmax := iv.foldl (fun a v ↦ max a v.length) 0
  let basis := daEch (4 * r * (dmax + 1) * 64 + 64) dmax 0 rows
  match iv.mapM (daCoords basis) with
  | none => []
  | some K =>
    ([1, -1] : List ℤ).filterMap fun (sg : ℤ) ↦
      let bs := basis.map fun b ↦
        twPolyUE (CPoly.trim (0 :: b.1.map fun z ↦ (sg : ℚ) * (z : ℚ) / (D : ℚ)))
      let uRows : List (List ℤ) := basis.map fun b ↦ b.2.1.map fun (z : ℤ) ↦ sg * z
      let qs := depFreshQs (bs.map UE.exp ++ e.nodes) r 101
      if qs.length ≠ r then none else
      let items := ((xs.zip K).zip qs).map fun (((a, p), ks), q) ↦
        (a, ks.map fun (z : ℤ) ↦ sg * z, p.headD 0, q)
      let P : AffSplitPlan := { bs := bs, uRows := uRows, items := items }
      if P.ok e then some P else none

/-- The inverses of expressions with exponentials inside the arguments of roots and logarithms
(a Laurent radicand in the base: the deciders want a polynomial one). -/
def daBad : UE → ℕ
  | .x => 0
  | .cst _ => 0
  | .add a b => daBad a + daBad b
  | .mul a b => daBad a + daBad b
  | .neg a => daBad a
  | .inv a => daBad a
  | .root _ a => daBadIn a
  | .exp a => daBad a
  | .log a => daBadIn a
  | .atan a => daBad a
where
  /-- Inside a root or a logarithm. -/
  daBadIn : UE → ℕ
  | .x => 0
  | .cst _ => 0
  | .add a b => daBadIn a + daBadIn b
  | .mul a b => daBadIn a + daBadIn b
  | .neg a => daBadIn a
  | .inv a => (if (expNodes a).isEmpty then 0 else 1) + daBadIn a
  | .root _ a => daBadIn a
  | .exp a => daBad a
  | .log a => daBadIn a
  | .atan a => daBad a

/-- The plans with the fewest inverted exponentials inside roots and logarithms. -/
def daBest (e : UE) (ps : List AffSplitPlan) : List AffSplitPlan :=
  let sc := ps.map fun P ↦ (P, daBad (P.toNodeMap.sub e))
  let m := sc.foldl (fun a p ↦ min a p.2) 1000000
  (sc.filter fun p ↦ p.2 = m).map Prod.fst

/-- **The gate**: at least two exponentials of polynomials, one of them with a non-zero constant
term, and (after the reading) a dependency. -/
def daGate (e : UE) : Bool :=
  let xs := daExps e
  decide (2 ≤ xs.length) && xs.any (fun (_, p) ↦ p.headD 0 ≠ 0)

/-- One plan: the reading, the roots of the constants, the constants taken out, `D`. -/
def daRun (D : UE → Option Bool) (P : AffSplitPlan) (e : UE) : Option Bool :=
  let e1 := P.toNodeMap.sub e
  let L := daLift e1
  let qs := P.items.map fun it ↦ it.2.2.2
  let lifts : List (ℚ × ℚ × ℕ) :=
    if L ≤ 1 ∨ 24 < L then []
    else
      let qs' := depFreshQs (e1.nodes ++ qs.map (UE.exp ∘ UE.cst)) qs.length 301
      if qs'.length = qs.length then (qs.zip qs').map fun (q, q') ↦ (q, q', L) else []
  affSplitRun (cstRootLiftList (daPost D) lifts) P e

lemma daRun_ok (D : UE → Option Bool) (hD : UOK D) (P : AffSplitPlan) : UOK (daRun D P) := by
  intro e ans h
  unfold daRun at h
  exact affSplitRun_ok _ (cstRootLiftList_ok _ (daPost_ok D hD) _) P e ans h

def daTry (D : UE → Option Bool) : List AffSplitPlan → UE → Option Bool
  | [], _ => none
  | P :: rest, e => (daRun D P e).orElse fun _ ↦ daTry D rest e

lemma daTry_ok (D : UE → Option Bool) (hD : UOK D) : ∀ ps, UOK (daTry D ps)
  | [] => fun _ _ h ↦ by cases h
  | P :: rest => (daRun_ok D hD P).orElse (daTry_ok D hD rest)

/-- The plans: the best lattice plans first, then the other lattice plans and those of
`depAffPlans` (two bases, one of them `x`). -/
def daPlans (e : UE) : List AffSplitPlan :=
  let ps := daLatPlans e
  let bs := daBest e ps
  bs ++ ps.filter (fun P ↦ !bs.contains P) ++ (depAffPlans e).map Prod.fst

/-- **The decider**: the plans of `daPlans`, each run with `daBig`. -/
def daDecide (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  if !daGate e then none else daTry (daBig search cert) (daPlans e) e

/-- **`daDecide` is correct** (`UOK`: in every differential field generated over its constants
by `x` and values realizing the nodes). -/
theorem daDecide_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (daDecide search cert) := by
  intro e ans h
  unfold daDecide at h
  split_ifs at h
  exact daTry_ok _ (daBig_ok search cert) _ e ans h

theorem daDecide_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : daDecide search cert e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  daDecide_ok search cert e ans h Kc E hC hconst x ρ hx hR hG

/-! ### One transcendental constant `exp(c₀)` (Hermite–Lindemann) -/

/-- The rational gcd of non-zero rationals. -/
def daQGcd (cs : List ℚ) : ℚ :=
  let den : ℕ := cs.foldl (fun acc c ↦ Nat.lcm acc c.den) 1
  let num : ℕ := cs.foldl (fun acc c ↦ Nat.gcd acc (c * (den : ℚ)).num.natAbs) 0
  (num : ℚ) / (den : ℚ)

/-- The plan of `ExpConstRel c₀` for one direction: `aᵢ = kᵢ b + mᵢ c₀`. -/
def daConstPlan? (e : UE) : Option (ℚ × ExpConstPlan) := do
  let xs := daExps e
  if xs.length < 2 then none
  let (_, p₀) ← xs.head?
  let u := p₀.tail
  let lu := CPoly.lead (CPoly.trim u)
  if lu = 0 then none
  -- every argument a multiple of the same direction
  let rs ← xs.mapM fun (_, p) ↦
    let v := p.tail
    let r := CPoly.lead (CPoly.trim v) / lu
    if (CPoly.trim v).length = (CPoly.trim u).length ∧
        CPoly.isZero (CPoly.sub v (CPoly.smul r u)) then some r else none
  let cs := (xs.map fun (_, p) ↦ p.headD 0).filter (· ≠ 0)
  if cs.isEmpty then none
  let c₀ := daQGcd cs
  if c₀ = 0 then none
  let D : ℕ := rs.foldl (fun acc r ↦ Nat.lcm acc r.den) 1
  let ns : List ℤ := rs.map fun r ↦ (r * (D : ℚ)).num
  let G : ℕ := ns.foldl (fun acc n ↦ Nat.gcd acc n.natAbs) 0
  if G = 0 then none
  let ks : List ℤ := ns.map fun n ↦ n / (G : ℤ)
  let (g, us) := depBezoutList ks
  if g ≠ 1 then none
  let b := twPolyUE (0 :: u.map fun z ↦ z * (G : ℚ) / (D : ℚ))
  let qLam : ℚ :=
    ((List.range 64).find? (fun k ↦
      !decide (UE.log (.cst ((k + 2 : ℕ) : ℚ)) ∈ e.nodes))).map
      (fun k ↦ ((k + 2 : ℕ) : ℚ)) |>.getD 97
  let items := ((xs.zip ks).zip us).map fun (((a, p), k), uu) ↦
    (a, k, uu, (p.headD 0 / c₀).num)
  let P : ExpConstPlan := { b := b, qLam := qLam, items := items }
  if P.ok c₀ e then some (c₀, P) else none

/-- **The decider under `ExpConstRel`**: the plan of `daConstPlan?`, else that of
`UnifiedDepExpF` (`expConstPlan?`), then the towers over `ℚ(λ)` (`lamTowerDecide`) and the
chain `daBig`. -/
def daDecideH (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) :
    Option (ℚ × Bool) :=
  if !daGate e then none else
  let D' := fun w ↦ (lamTowerDecide w).orElse fun _ ↦ (daBig search cert w).orElse fun _ ↦
    twrRead (daBig search cert) w
  match daConstPlan? e with
  | some (c₀, P) => (expConstRun D' c₀ P e).map fun b ↦ (c₀, b)
  | none =>
    (expConstUnit? e).bind fun c₀ ↦
      (uDecideDepExpCG (daBig search cert) c₀ e).map fun b ↦ (c₀, b)

/-- **`daDecideH` is correct** in every realization in which `exp(c₀)` (the constant of the
answer) is a transcendental constant `κ` with `(exp a)^p = κ^m (exp b)^q` whenever
`p a − q b = m c₀` (`ExpConstRel`; true of the real exponential: Hermite–Lindemann). -/
theorem daDecideH_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (c₀ : ℚ) (ans : Bool)
    (h : daDecideH search cert e = some (c₀, ans))
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (hECR : ExpConstRel c₀ x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  have hB := daBig_ok search cert
  have hD' : UOK (fun w ↦ (lamTowerDecide w).orElse fun _ ↦ (daBig search cert w).orElse
      fun _ ↦ twrRead (daBig search cert) w) :=
    lamTowerDecide_ok.orElse (hB.orElse (twrRead_ok _ hB))
  unfold daDecideH at h
  split_ifs at h
  split at h
  · next c P _ =>
    obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact expConstRun_spec _ hD' c P e b hb hC hconst x ρ hx hR hG hECR
  · obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact uDecideDepExpCG_spec _ hB c e b hb hC hconst x ρ hx hR hG hECR

end Uni
