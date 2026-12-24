import RischTragerBronstein.Mixed.ExactNZ222

/-!
# Exact derivatives proposed and checked: the search with logarithms of sums (a222, untrusted)

`cands` is the search of a211 (`EP211.cands`: products of at most four factors of the integrand
whose derivative is proportional to a part of the integrand at three points modulo a prime, and
logarithms of the factors) with

* **logarithms of `Y + c G`** for a square root `Y` among the nodes, a product `G` of at most
  three factors and `c ∈ {±1, ±2, ±1/2}` (the shape of `asinh`, `acosh`:
  `asinh(u) = log(u + √(u² + 1))`), and **of `(1 + G)/(1 − G)`** (the shape of `atanh`), as two
  logarithmic terms;
* the hints of the nonzero tests of `NZ222`: the pairs `(B, [c, 0, 1])` for the sums `c + B²`
  inverted in the integrand (`sqHints`), the conjugates `Y − c G` of the arguments `Y + c G`
  (`nzInv`), and the arguments of the logarithms proposed as the sums whose inverse may be
  taken as an indeterminate.

Nothing here is part of a proof: `NZ222.epDecideG_ok` holds for every list of proposals.
-/

namespace Uni

open UE

namespace EP222

open AX AXS EP211 NZ222

/-- The factors of a product, with the sign of their exponents. -/
def pfacs : Bool → UE → List (UE × Bool)
  | s, .mul a b => pfacs s a ++ pfacs s b
  | s, .inv a => pfacs (!s) a
  | s, t => [(t, s)]

/-- `B` with `T = B·B` as products of the same factors. -/
def halfProd (T : UE) : Option UE :=
  let fs := pfacs true T
  let ds := fs.eraseDups
  if ds.all (fun f ↦ fs.count f % 2 = 0) then
    some (prodUE (ds.flatMap fun f ↦ List.replicate (fs.count f / 2) f).reverse)
  else none

/-- **The hints of `nzAlg`**: `(B, [c, 0, 1])` for the sums `c + B²`, `B² + c` (`c ≠ 0`) among
`ss`. -/
def sqHints (ss : List UE) : List (UE × List ℚ) :=
  (ss.filterMap fun S ↦
    match S with
    | .add (.cst c) T => if c = 0 then none else (halfProd T).map fun B ↦ (B, [c, 0, 1])
    | .add T (.cst c) => if c = 0 then none else (halfProd T).map fun B ↦ (B, [c, 0, 1])
    | _ => none).eraseDups.take 4

/-- A product of atoms found by `dfsG`: the factors, the values, the logarithmic derivatives. -/
abbrev GP := List (UE × Bool) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

/-- The products of at most `k` atoms with exponents `±1`, the empty one included. -/
def dfsG : List At → ℕ → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → List (UE × Bool) → List GP → List GP
  | [], _, V, lam, sel, acc => (sel, V, lam) :: acc
  | a :: as, k, V, lam, sel, acc =>
    if k = 0 then (sel, V, lam) :: acc else
    let acc := dfsG as k V lam sel acc
    let acc := dfsG as (k - 1) (mul3 V a.v) (add3 lam a.w) ((a.u, true) :: sel) acc
    dfsG as (k - 1) (mul3 V a.iv) (add3 lam (neg3 a.w)) ((a.u, false) :: sel) acc

/-- The key of `N/D` at the three points, without an inverse of `D`. -/
def keyQ (N D : ℕ × ℕ × ℕ) : Option (ℕ × ℕ) :=
  if D.1 = 0 ∨ D.2.1 = 0 ∨ D.2.2 = 0 then none else
  key3 (N.1 * D.2.1 % ell * D.2.2 % ell, N.2.1 * D.1 % ell * D.2.2 % ell,
    N.2.2 * D.1 % ell * D.2.1 % ell)

def scale3 (c : ℕ) (a : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (c * a.1 % ell, c * a.2.1 % ell, c * a.2.2 % ell)

/-- A rational `q` with small numerator and denominator from its value modulo `ℓ`. -/
def smallRat (c : ℕ) : Option ℚ :=
  (ratRec c).bind fun q ↦ if q.num.natAbs ≤ 4096 ∧ q.den ≤ 4096 then some q else none

/-- **The logarithms of `Y + c G`** (`Y` a square root among the atoms): the terms covered and
the logarithmic term. -/
def asinhParts (tb : Std.HashMap (ℕ × ℕ) (List ℕ × ℕ)) (ys : List At) (gs : List GP) :
    List (List ℕ × List (ℚ × UE)) :=
  let cs : List (ℚ × ℕ) := ([1, -1, 2, -2, 1/2, -1/2] : List ℚ).filterMap fun c ↦
    (ratM c).map fun m ↦ (c, m)
  ys.flatMap fun y ↦ gs.flatMap fun g ↦
    if g.1.any (fun f ↦ f.1 = y.u) then [] else
    cs.filterMap fun c ↦
      let vG := scale3 c.2 g.2.1
      let D := add3 y.v vG
      let N := add3 (mul3 y.v y.w) (mul3 vG g.2.2)
      (keyQ N D).bind fun k ↦
        match tb[k]? with
        | some (s, t₁) =>
          let cq : ℚ := c.1
          let G : UE := if cq = 1 then prodUE g.1 else UE.mul (.cst cq) (prodUE g.1)
          (smallRat (t₁ * D.1 % ell * invM N.1 % ell)).map fun q ↦ (s, [(q, UE.add y.u G)])
        | none => none

/-- **The logarithms of `(1 + G)/(1 − G)`**, as two logarithmic terms. -/
def atanhParts (tb : Std.HashMap (ℕ × ℕ) (List ℕ × ℕ)) (gs : List GP) :
    List (List ℕ × List (ℚ × UE)) :=
  gs.filterMap fun g ↦
    if g.1.isEmpty then none else
    -- `2 G′/(1 − G²)`
    let N := scale3 2 (mul3 g.2.1 g.2.2)
    let D := add3 (1, 1, 1) (neg3 (mul3 g.2.1 g.2.1))
    (keyQ N D).bind fun k ↦
      match tb[k]? with
      | some (s, t₁) =>
        (smallRat (t₁ * D.1 % ell * invM N.1 % ell)).map fun q ↦
          (s, [(q, UE.add (.cst 1) (prodUE g.1)), (-q, UE.add (.cst 1) (.neg (prodUE g.1)))])
      | none => none

/-- **The proposals** with their hints (untrusted): those of `EP211.cands` with the logarithms
of `asinhParts`, `atanhParts`. -/
def cands (e : UE) : List Prop222 :=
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
  let ats := all.filter fun a ↦ a.w ≠ (0, 0, 0)
  let units : List (UE × ℕ) := (all.filter fun a ↦ a.w = (0, 0, 0)).filterMap fun a ↦
    match a.u with
    | .root _ _ => some (a.u, a.v.1)
    | _ => none
  let found := dfs tb ats (depthOf ats.length) (1, 1, 1) (0, 0, 0) [] []
  let found := found.reverse.mergeSort fun a b ↦ a.1.length ≤ b.1.length
  let fParts : List (List ℕ × (UE ⊕ List (ℚ × UE))) := found.filterMap fun f ↦
    (cstUE units f.2.2).map fun c ↦ (f.2.1, Sum.inl (UE.mul c (prodUE f.1)))
  let lParts : List (List ℕ × (UE ⊕ List (ℚ × UE))) := ats.filterMap fun a ↦
    (key3 a.w).bind fun k ↦
      match tb[k]? with
      | some (s, t₁) => (smallRat (t₁ * invM a.w.1 % ell)).map fun q ↦ (s, Sum.inr [(q, a.u)])
      | none => none
  let ys := ats.filter fun a ↦ match a.u with
    | .root 2 _ => true
    | _ => false
  let gs := dfsG ats (if ats.length ≤ 16 then 3 else 2) (1, 1, 1) (0, 0, 0) [] []
  let gs := gs.reverse.mergeSort fun a b ↦ a.1.length ≤ b.1.length
  let xParts : List (List ℕ × (UE ⊕ List (ℚ × UE))) :=
    (asinhParts tb ys gs ++ atanhParts tb gs).map fun p ↦ (p.1, Sum.inr p.2)
  let (ch, left) := cover ts.length (fParts ++ lParts ++ xParts)
  let Fs := ch.filterMap fun p ↦ match p.2 with
    | .inl F => some F
    | .inr _ => none
  let Ls := ch.flatMap fun p ↦ match p.2 with
    | .inl _ => []
    | .inr L => L
  if Fs.isEmpty && Ls.isEmpty then [] else
  let F := RTX.RTS.sumL Fs
  let R := RTX.RTS.sumL (left.map fun i ↦ ts.getD i (.cst 0))
  let ss := (invSums e ++ Ls.map (·.2)).eraseDups
  -- the conjugates `Y − g` of the arguments `Y + g` of the logarithms
  let us := Ls.filterMap fun l ↦ match l.2 with
    | .add (.root 2 a) g => some (UE.add (.root 2 a) (.neg g))
    | _ => none
  [(F, R, Ls, (sqHints ss, us), (Ls.map (·.2)).filter fun D ↦ match D with
    | .add _ _ => true
    | _ => false)]

/-- **Exact derivatives of products of factors of the integrand, with logarithms of sums:
elementary** — a proposal of `cands` that passes `NZ222.chkN`. -/
def epDecide (e : UE) : Option Bool := epDecideG (cands e) e

/-- **`epDecide` is correct**, in the shape of `uDecideS_spec`. -/
lemma epDecide_ok : UOK epDecide := fun e ans h ↦ epDecideG_ok (cands e) e ans h

end EP222

end Uni
