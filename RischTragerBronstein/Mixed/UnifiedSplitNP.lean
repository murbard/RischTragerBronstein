import RischTragerBronstein.Mixed.UnifiedSplitN

/-!
# The plans of `SPX` (untrusted) and the routes

**The plans** (`plans`, no part of a theorem): the integrand expanded into terms `c · ∏ fᵏ`
(`expand`: the products flattened, one sum factor of positive power at a time distributed, equal
factors merged, so that `(U² + 1)/(U² + 1)` cancels before anything is expanded); the terms that
contain a chosen set of nodes form `e₁` (the exponentials inside a denominator; all the
exponentials; one logarithm); then, in `e₁`:

* powers of roots reduced (`rᵏ = r^(k mod n) a^(k div n)`);
* a logarithm of a root `log(ᵏ√a)`, `a` without nodes, replaced by the fresh node `log a` of value
  `k log(ᵏ√a)`;
* two square roots `√a₁`, `√a₂` of polynomials occurring together in every term replaced by the
  fresh node `M = √(d² a₁ a₂)` of value `d √a₁ √a₂` (`d` clearing the denominators);
* exponentials `exp(mᵢ t + c)` of one polynomial `t` and one constant `c` replaced by
  `κ · Tᵐⁱ`, `T = exp t` a fresh node (or a node) of value `∏ exp(…)ᵏⁱ`, `κ = exp(c)` the
  constant factor of every term, an expression in the nodes of `e`.

**The routes**: `spxN` (`D₁` = `uDecideS`, then `asnDF`; `D₂` = a100's `AX.axDQ`), `spxB`: the real
branch of one root (`brFind`, `RealBranch`) and the dependent exponentials normalized (`depRun`,
the function semantics), then `spxN` (`spxB_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace SPX

/-! ### Terms -/

/-- A product `∏ fᵏ` (the factors are not products, inverses, negatives or constants). -/
abbrev Fac := List (UE × Int)

/-- `fs · uᵏ`. -/
def addFac (fs : Fac) (u : UE) (k : Int) : Fac :=
  if k = 0 then fs else
  if fs.any (fun t ↦ t.1 == u) then
    (fs.map fun t ↦ if t.1 == u then (t.1, t.2 + k) else t).filter fun t ↦ t.2 != 0
  else fs ++ [(u, k)]

def mergeFac (fs gs : Fac) : Fac := gs.foldl (fun acc t ↦ addFac acc t.1 t.2) fs

/-- `(c ∏ fᵏ)^q`. -/
def powFac (c : ℚ) (fs : Fac) (q : Int) : ℚ × Fac :=
  (c ^ q, (fs.map fun t ↦ (t.1, t.2 * q)).filter fun t ↦ t.2 != 0)

/-- The coefficient and the factors of a product. -/
def factors : UE → ℚ × Fac
  | .mul a b =>
    let r := factors a
    let s := factors b
    (r.1 * s.1, mergeFac r.2 s.2)
  | .inv a =>
    let r := factors a
    (r.1⁻¹, r.2.map fun t ↦ (t.1, -t.2))
  | .neg a =>
    let r := factors a
    (-r.1, r.2)
  | .cst q => (q, [])
  | u => (1, [(u, 1)])

def isAdd : UE → Bool
  | .add _ _ => true
  | _ => false

/-- The summands of a sum, with signs. -/
def summands : UE → List (ℚ × UE)
  | .add a b => summands a ++ summands b
  | .neg a => (summands a).map fun t ↦ (-t.1, t.2)
  | u => [(1, u)]

/-- **The terms**: one sum factor of positive power distributed at a time. -/
def expand : ℕ → ℚ × Fac → List (ℚ × Fac)
  | 0, t => [t]
  | n + 1, (c, fs) =>
    match fs.find? (fun t ↦ decide (0 < t.2) && isAdd t.1) with
    | none => [(c, fs)]
    | some (f, _) =>
      let rest := addFac fs f (-1)
      (summands f).flatMap fun su ↦
        let r := factors su.2
        expand n (c * su.1 * r.1, mergeFac rest r.2)

/-- The terms of `e` (nonzero coefficients; at most ten sums distributed). -/
def terms (e : UE) : List (ℚ × Fac) :=
  ((expand 10 (factors e)).filter fun t ↦ t.1 != 0)

def tNodes (t : ℚ × Fac) : List UE := t.2.flatMap fun f ↦ f.1.nodes

/-- The same factors (as multisets). -/
def facEq (f g : Fac) : Bool := f.length == g.length && f.all fun t ↦ g.contains t

/-- A term added to a list of terms, merged with a term of the same factors. -/
def insTerm (t : ℚ × Fac) : List (ℚ × Fac) → List (ℚ × Fac)
  | [] => [t]
  | s :: ss => if facEq s.2 t.2 then (s.1 + t.1, s.2) :: ss else s :: insTerm t ss

def mergeTerms (ts : List (ℚ × Fac)) : List (ℚ × Fac) :=
  (ts.foldl (fun acc t ↦ insTerm t acc) []).filter fun t ↦ t.1 != 0

/-! ### Back to expressions -/

def pwI (f : UE) (k : Int) : UE :=
  if 0 ≤ k then pw f k.toNat else .inv (pw f (-k).toNat)

def termUE (t : ℚ × Fac) : UE :=
  t.2.foldl (fun acc f ↦ .mul acc (pwI f.1 f.2)) (.cst t.1)

def sumUE : List (ℚ × Fac) → UE
  | [] => .cst 0
  | [t] => termUE t
  | t :: ts => .add (termUE t) (sumUE ts)

/-- A polynomial (Horner). -/
def pUE (p : CPoly ℚ) : UE := p.foldr (fun c acc ↦ .add (.cst c) (.mul .x acc)) (.cst 0)

/-! ### Rewritings of `e₁` -/

/-- Powers of roots reduced: `rᵏ = r^(k mod n) · a^(k div n)`. -/
def redRoots (t : ℚ × Fac) : ℚ × Fac :=
  t.2.foldl (fun acc f ↦
    match f.1 with
    | .root n a =>
      if n = 0 then (acc.1, addFac acc.2 f.1 f.2) else
      let q := f.2 / (n : Int)
      let r := f.2 % (n : Int)
      let s := powFac (factors a).1 (factors a).2 q
      (acc.1 * s.1, mergeFac (addFac acc.2 f.1 r) s.2)
    | _ => (acc.1, addFac acc.2 f.1 f.2)) (t.1, [])

/-- Logarithms of roots of node-free radicands rescaled into fresh logarithms. -/
def logResc (t : ℚ × Fac) : (ℚ × Fac) × List (UE × UE) :=
  t.2.foldl (fun acc f ↦
    match f.1 with
    | .log (.root k a) =>
      if 0 < k ∧ a.nodes = [] then
        ((acc.1.1 * ((k : ℚ)⁻¹) ^ f.2, addFac acc.1.2 (.log a) f.2),
          acc.2 ++ [(.log a, .mul (.cst k) (.log (.root k a)))])
      else ((acc.1.1, addFac acc.1.2 f.1 f.2), acc.2)
    | _ => ((acc.1.1, addFac acc.1.2 f.1 f.2), acc.2)) ((t.1, []), [])

/-- A polynomial with rational coefficients (`ratOf` with a constant denominator). -/
def polyQ (a : UE) : Option (CPoly ℚ) := do
  let pq ← ratOf a
  let d := CPoly.trim pq.2
  if d.length != 1 then none
  let d₀ := d.getD 0 1
  if d₀ == 0 then none
  pure (pq.1.map fun c ↦ c / d₀)

/-- The square roots of polynomials of a term (power `1` after `redRoots`). -/
def sqRoots (t : ℚ × Fac) : List UE :=
  t.2.filterMap fun f ↦ match f.1 with
    | .root 2 a => if f.2 = 1 ∧ (polyQ a).isSome then some f.1 else none
    | _ => none

/-- The least common multiple of the denominators of the coefficients. -/
def denL (p : CPoly ℚ) : ℕ := p.foldl (fun acc c ↦ Nat.lcm acc c.den) 1

/-- **Two square roots merged**: `√a₁ √a₂ = M/d`, `M = √(d² a₁ a₂)` of value `d √a₁ √a₂`. -/
def mergeSq (ts : List (ℚ × Fac)) : Option (List (ℚ × Fac) × List (UE × UE)) := do
  let rs := (ts.flatMap sqRoots).eraseDups
  if rs.length != 2 then none
  let r₁ := rs.headD (.cst 0)
  let r₂ := rs.getD 1 (.cst 0)
  let (a₁, a₂) ← match r₁, r₂ with
    | .root 2 a₁, .root 2 a₂ => some (a₁, a₂)
    | _, _ => none
  let p₁ ← polyQ a₁
  let p₂ ← polyQ a₂
  let m := CPoly.mul p₁ p₂
  let d := denL m
  let mI := m.map fun c ↦ c * ((d : ℚ) ^ 2)
  let M : UE := .root 2 (pUE mI)
  -- every term has both or none
  if !(ts.all fun t ↦ (sqRoots t).contains r₁ == (sqRoots t).contains r₂) then none
  let ts' := ts.map fun t ↦
    if (sqRoots t).contains r₁ then
      (t.1 * ((d : ℚ))⁻¹, addFac (addFac (addFac t.2 r₁ (-1)) r₂ (-1)) M 1)
    else t
  pure (ts', [(M, .mul (.mul (.cst d) r₁) r₂)])

/-- The exponential nodes of polynomials of positive degree in the terms. -/
def expsOf (ts : List (ℚ × Fac)) : List (UE × CPoly ℚ) :=
  ((ts.flatMap fun t ↦ t.2.map (·.1)).filterMap fun u ↦ match u with
    | .exp a => (polyOf a).bind fun p ↦
        if (CPoly.trim p).length ≥ 2 then some (u, CPoly.trim p) else none
    | _ => none).eraseDups

/-- `q = r p` for a rational `r`. -/
def ratio (p q : CPoly ℚ) : Option ℚ := do
  let j ← (List.range p.length).find? fun j ↦ p.getD j 0 != 0
  let r := q.getD j 0 / p.getD j 0
  let n := max p.length q.length
  if (List.range n).all fun i ↦ q.getD i 0 == r * p.getD i 0 then some r else none

def gcdL (l : List Int) : ℕ := l.foldl (fun acc k ↦ Nat.gcd acc k.natAbs) 0

/-- The integer vectors with entries in `[-3, 3]` of a given length. -/
def vecs : ℕ → List (List Int)
  | 0 => [[]]
  | n + 1 => (vecs n).flatMap fun v ↦ [-3, -2, -1, 1, 2, 3, 0].map fun k ↦ k :: v

/-- **Exponentials of one polynomial with one constant**: `exp(mᵢ t + c) = κ Tᵐⁱ`. -/
def expNorm (e : UE) (ts : List (ℚ × Fac)) :
    Option (List (ℚ × Fac) × List (UE × UE) × UE) := do
  let es := expsOf ts
  if es.length < 2 ∨ 3 < es.length then none
  let c := (es.headD (.x, [])).2.getD 0 0
  if !(es.all fun t ↦ t.2.getD 0 0 == c) then none
  let qs := es.map fun t ↦ t.2.set 0 0
  let q₁ := qs.headD []
  let rs ← qs.mapM fun q ↦ ratio q₁ q
  let L := rs.foldl (fun acc r ↦ Nat.lcm acc r.den) 1
  let ms' : List Int := rs.map fun (r : ℚ) ↦ (r * (L : ℚ)).num
  let g := gcdL ms'
  if g = 0 then none
  let ms : List Int := ms'.map fun m ↦ m / (g : Int)
  let tp := q₁.map fun a ↦ a * (g : ℚ) / (L : ℚ)
  let ks ← (vecs es.length).find? fun ks ↦
    (List.zipWith (· * ·) ks ms).sum = 1 && (c == 0 || ks.sum == 0)
  let vT : UE := (List.zip es ks).foldl (fun acc t ↦ .mul acc (pwI t.1.1 t.2)) (.cst 1)
  let T : UE := .exp (pUE tp)
  let κ₁ : UE := .mul (es.headD (.x, [])).1 (pwI vT (-(ms.headD 1)))
  -- each term: `Eᵢʲ ↦ T^(mᵢ j) κ^j`; the same power of `κ` in every term
  let ts' := ts.map fun t ↦
    t.2.foldl (fun acc f ↦
      match (List.zip es ms).find? (fun em ↦ em.1.1 == f.1) with
      | some em => (acc.1 + f.2, addFac acc.2 T (em.2 * f.2))
      | none => (acc.1, addFac acc.2 f.1 f.2)) ((0 : Int), ([] : Fac))
  let K := (ts'.headD (0, [])).1
  if !(ts'.all fun t ↦ t.1 == K) then none
  let fr : List (UE × UE) := if T ∈ e.nodes then [] else [(T, vT)]
  pure ((List.zip ts ts').map fun p ↦ (p.1.1, p.2.2), fr,
    if c == 0 then .cst 1 else pwI κ₁ K)

/-- **A plan from the terms of `e₁`.** -/
def mkPlan (e : UE) (ts : List (ℚ × Fac)) : Plan :=
  let ts := mergeTerms (ts.map redRoots)
  let lr := ts.map logResc
  let ts := lr.map (·.1)
  let fr₁ := (lr.flatMap (·.2)).eraseDups
  let (ts, fr₂) := (mergeSq ts).getD (ts, [])
  let (ts, fr₃, κ) := (expNorm e ts).getD (ts, [], .cst 1)
  { g := sumUE (mergeTerms ts), fr := fr₁ ++ fr₂ ++ fr₃, κ := κ }

/-- **The simplification**: the terms with the powers of the roots reduced, merged. -/
def simpE (e : UE) : UE := sumUE (mergeTerms ((terms e).map redRoots))

/-- An exponential of a polynomial of positive degree. -/
def isExpP : UE → Bool
  | .exp a => match polyOf a with
    | some p => decide (2 ≤ (CPoly.trim p).length)
    | none => false
  | _ => false

/-- A term with a sum in its denominator containing an exponential. -/
def denExpT (t : ℚ × Fac) : Bool :=
  t.2.any fun f ↦ decide (f.2 < 0) && isAdd f.1 && f.1.nodes.any isExpP

/-- The node sets: the exponentials inside a denominator, all the exponentials of positive
degree, each logarithm, each exponential. -/
def nodeSets (e : UE) (ts : List (ℚ × Fac)) : List (List UE) :=
  let ns := e.nodes.eraseDups
  let denExp := (ts.flatMap fun t ↦ (t.2.filter fun f ↦ decide (f.2 < 0) && isAdd f.1).flatMap
    fun f ↦ f.1.nodes.filter isExpP).eraseDups
  let allExp := ns.filter isExpP
  let logs := ns.filterMap fun u ↦ match u with
    | .log _ => some [u]
    | _ => none
  let exps := allExp.map fun u ↦ [u]
  ([denExp, allExp] ++ logs ++ exps).filter fun s ↦ !s.isEmpty

/-- **The plans** (at most 64 terms). -/
def plans (e : UE) : List Plan :=
  let ts := terms e
  if 64 < ts.length then [] else
  let sels := ((ts.filter denExpT) :: (nodeSets e ts).map fun S ↦
    ts.filter fun t ↦ (tNodes t).any fun n ↦ S.contains n).eraseDups
  -- all the terms only when the plan rewrites them (fresh nodes)
  (sels.filter fun s ↦ !s.isEmpty).filterMap fun s ↦
    let p := mkPlan e s
    if s.length < ts.length || !p.fr.isEmpty then some p else none

/-! ### The routes -/

/-- `D₁`: `uDecideS` (search `srch g`), then `asnDF`. -/
def spxD₁ (srch : UE → (α : Type) → (UCert → Option α) → Option α) (g : UE) : Option Bool :=
  (uDecideS (srch g) g).orElse fun _ ↦ asnDF g

lemma spxD₁_ok (srch : UE → (α : Type) → (UCert → Option α) → Option α) : UOK (spxD₁ srch) :=
  UOK.orElse (fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uDecideS_spec _ e ans h hC hconst x ρ hx hR hG)
    (fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    asnDF_spec e ans h hC hconst x ρ hx hR hG)

/-- A transcendental node. -/
def isTr : UE → Bool
  | .exp _ => true
  | .log _ => true
  | .atan _ => true
  | _ => false

/-- **An exact derivative of a monomial**: `F` the product of the transcendental factors of one
term (untrusted), `e ≡ q F′` checked (`axCheckK` without logarithmic or arctangent terms). -/
def monoD (e : UE) : Option Bool :=
  if (terms e).any fun t ↦
      AX.axCheckK 2 (AX.fList e 2) e (termUE (1, t.2.filter fun f ↦ isTr f.1)) (.cst 0) []
        (.cst 0)
  then some true else none

lemma monoD_ok : UOK monoD := by
  intro e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _
  unfold monoD at h
  split_ifs at h with ht
  obtain rfl := Option.some.inj h
  obtain ⟨t, -, hp⟩ := List.any_eq_true.mp ht
  exact ⟨fun _ ↦ AX.axCheckK_hei x ρ 2 _ e _ _ _ _ hR hx (AX.fList_ok x ρ e hR hx 2) hp,
    fun _ ↦ rfl⟩

/-- `D₂`: on the simplification (`simpRun`), `monoD`, `uDecideS`, then a100's `AX.axDQ`. -/
def spxD₂ (srch : UE → (α : Type) → (UCert → Option α) → Option α) : UE → Option Bool :=
  simpRun simpE fun g ↦ ((monoD g).orElse fun _ ↦ uDecideS (srch g) g).orElse fun _ ↦
    AX.axDQ g

lemma spxD₂_ok (srch : UE → (α : Type) → (UCert → Option α) → Option α) : UOK (spxD₂ srch) :=
  simpRun_ok _ _ (UOK.orElse (UOK.orElse monoD_ok
    (fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uDecideS_spec _ e ans h hC hconst x ρ hx hR hG)) AX.axDQ_ok)

/-- **The split route**: the plans, `D₁` on `g`, `D₂` on `e − κ g[σ]`. -/
def spxN (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  spx plans (spxD₁ srch) (spxD₂ srch) e

lemma spxN_ok (srch : UE → (α : Type) → (UCert → Option α) → Option α) : UOK (spxN srch) :=
  spx_ok plans _ _ (spxD₁_ok srch) (spxD₂_ok srch)

/-- `spxN` after the normalization of the dependent exponentials, or directly. -/
def spxF (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  (depRun (spxN srch) e).orElse fun _ ↦ spxN srch e

lemma spxF_okF (srch : UE → (α : Type) → (UCert → Option α) → Option α) : UOKF (spxF srch) := by
  intro e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG
  rcases orElse_some_T h with h | h
  · exact depRun_spec _ (spxN_ok srch) e ans h hC hc x ρ hx hRF hG
  · exact spxN_ok srch e ans h _ _ hC hc x ρ hx hRF.1 hG

/-- **`spxN` after the real branch of one root and the normalization of the dependent
exponentials** (without a branch when `brFind` has no plan). -/
def spxB (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  match brFind e with
  | some pl => brRunF (spxF srch) pl e
  | none => spxF srch e

/-- **`spxB` is correct** in the function semantics (`RealizesF`), under `RealBranch` for the plan
of `brFind`. -/
theorem spxB_spec (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) (ans : Bool)
    (h : spxB srch e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hRF : RealizesF x ρ e) (hG : Gen K' x ρ e)
    (hB : ∀ pl, brFind e = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  have hD := spxF_okF srch
  unfold spxB at h
  split at h
  next pl hpl => exact brRunF_spec _ hD pl e ans h hC hconst x ρ hx hRF hG (hB pl hpl)
  next => exact hD e ans h K' F' hC hconst x ρ hx hRF hG

/-- **When to try `spxB`** (the tool's choice): an arctangent of an expression with a square root
(an arcsine), and an exponential inside a denominator, two exponentials, or two logarithms. -/
def spxGate (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  (ns.any fun n ↦ match n with
    | .atan a => a.nodes.any fun m ↦ match m with
      | .root 2 _ => true
      | _ => false
    | _ => false) &&
  (decide (2 ≤ (ns.filter fun n ↦ match n with
      | .exp _ => true
      | _ => false).length) ||
   decide (2 ≤ (ns.filter fun n ↦ match n with
      | .log _ => true
      | _ => false).length))

end SPX

end Uni
