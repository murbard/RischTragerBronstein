import RischTragerBronstein.Mixed.QuartPointDef

/-!
# Quartics one pole at a time (a105): the proposals (untrusted) and the route

Nothing here is proved; every output is checked by `supPtsQC`.

* `QPP.toW`: an expression in `x` and one square root, as `(n₀ + n₁ W)/den` (`EllAlgo.WEl`);
* `QPP.quartPropP`: a83's cubic model (`Q4.quartProp`), the Möbius centre `x₀` chosen off the
  poles (`√(2e⁴ˣ + eˣ + 1)/(e³ˣ + 2)`: `x₀ = 0` is a pole there);
* `QPP.qdOf`: the data of the bridge from the model's expressions;
* `QPP.utvt`: `U`, `V` with `c₁ W₁ = U(α) + V(α) β` (in `ℚ[v, y]/(y² − q)` modulo `S_T`);
* `supPtsQ`: the route (the factors of `S_q` by increasing degree, a104's prime certificate and
  field of one point, then `supPtsQC`).
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC

namespace Sup

open QP

namespace QPP

open Uni

/-- An expression in `x` and the node `r` (`r² = P`) as `(n₀ + n₁ W)/den`. -/
def toW (P : CPoly ℚ) (r : UE) : UE → Option WEl
  | .x => some ([0, 1], [], [1])
  | .cst c => some (wConst c)
  | .add a b => do pure (wAdd (← toW P r a) (← toW P r b))
  | .mul a b => do pure (wMul P (← toW P r a) (← toW P r b))
  | .neg a => do pure (wMul P (wConst (-1)) (← toW P r a))
  | .inv a => do pure (wInv P (← toW P r a))
  | .root n a => if UE.root n a = r then some ([], [1], [1]) else none
  | _ => none

/-- A rational `x₀` with `q(x₀)` a nonzero square and `S_q(x₀) ≠ 0`. -/
def ratPtA (q Sq : CPoly ℚ) : Option ℚ :=
  let cands : List ℚ := [0, 1, -1, 2, -2, 3, -3, 1/2, -1/2, 4, -4, 5, -5, 1/3, -1/3, 3/2, -3/2,
    6, -6, 7, -7, 2/3, -2/3, 8, -8, 1/4, -1/4]
  cands.find? fun c ↦ (match qsqrt (Kron.evalC q c) with
    | some s => s ≠ 0
    | none => false) && Kron.evalC Sq c ≠ 0

/-- **a83's cubic model** (`Q4.quartProp`) with the Möbius centre off the poles `S_q`. -/
def quartPropP (q Sq : CPoly ℚ) (r : UE) : Option (UE × UE × UE × UE × UE) :=
  if (CPoly.trim q).length ≠ 5 then none else
  match Q4.sqModel q r with
  | some d => some d
  | none =>
    let rr := (List.range 41).map (fun i ↦ ((i : ℚ) - 20) / 2) |>.find? fun c ↦ Kron.evalC q c = 0
    match rr with
    | some x0 =>
      let Tv : UE := .inv (.add .x (.cst (-x0)))
      let PU := UE.hornerU (Q4.mobQ q x0) .x
      let Wt : UE := .root 2 PU
      some (Tv, .mul r (.mul Tv Tv), PU, .add (.cst x0) (.inv .x),
        .mul Wt (.mul (.inv .x) (.inv .x)))
    | none =>
      match ratPtA q Sq with
      | some x0 =>
        let q' := Q4.mobQ q x0
        let r' := Q4.rootOf q'
        match Q4.sqModel q' r' with
        | some (Xh, Wh, PU, Vh, Yh) =>
          let Tv : UE := .inv (.add .x (.cst (-x0)))
          let Yv : UE := .mul r (.mul Tv Tv)
          match UE.sbs Tv Yv r' Xh, UE.sbs Tv Yv r' Wh with
          | some Xv, some Wv =>
            some (Xv, Wv, PU, .add (.cst x0) (.inv Vh), .mul Yh (.mul (.inv Vh) (.inv Vh)))
          | _, _ => none
        | none => none
      | none => none

/-- **The data of the bridge** from the model `(X_v, W_v, P_U, V_x, Y_x)` of `y² = q`. -/
def qdOf (q Sq : CPoly ℚ) (r : UE) (md : UE × UE × UE × UE × UE) : Option QD := do
  let (Xv, Wv, PU, Vx, Yx) := md
  let P ← UE.polyOf PU
  let xw ← toW q r Xv
  let ww ← toW q r Wv
  let vw ← toW (CPoly.trim P) (.root 2 PU) Vx
  let yw ← toW (CPoly.trim P) (.root 2 PU) Yx
  pure ⟨q, Sq, xw.1, xw.2.1, xw.2.2, ww.1, ww.2.1, ww.2.2, (vw.1, vw.2.1), vw.2.2,
    (yw.1, yw.2.1), yw.2.2⟩

/-- `a⁻¹` modulo `m`. -/
def invModQ (a m : CPoly ℚ) : CPoly ℚ :=
  let e := egcd a m
  let g := trim e.1
  if g.length ≠ 1 then [] else trim (divMod (CPoly.smul (g.getD 0 1)⁻¹ e.2.1) m).2

/-- Reduction modulo `m`. -/
def modQ (a m : CPoly ℚ) : CPoly ℚ := trim (divMod a m).2

/-- `(a + b y)(c + d y)` in `(ℚ[v]/(m))[y]/(y² − q)`. -/
def pmul (q m : CPoly ℚ) (u w : CPoly ℚ × CPoly ℚ) : CPoly ℚ × CPoly ℚ :=
  (modQ (CPoly.add (CPoly.mul u.1 w.1) (CPoly.mul (CPoly.mul u.2 w.2) q)) m,
    modQ (CPoly.add (CPoly.mul u.1 w.2) (CPoly.mul u.2 w.1)) m)

/-- The inverse of `a + b y` there (`(a − b y)/(a² − b² q)`). -/
def pinv (q m : CPoly ℚ) (u : CPoly ℚ × CPoly ℚ) : CPoly ℚ × CPoly ℚ :=
  let n := modQ (CPoly.sub (CPoly.mul u.1 u.1) (CPoly.mul (CPoly.mul u.2 u.2) q)) m
  let i := invModQ n m
  (modQ (CPoly.mul u.1 i) m, modQ (CPoly.mul (CPoly.neg u.2) i) m)

/-- `N(z)` by Horner there. -/
def peval (q m : CPoly ℚ) (z : CPoly ℚ × CPoly ℚ) (N : CPoly ℚ) : CPoly ℚ × CPoly ℚ :=
  N.foldr (fun c acc ↦
    let r := pmul q m z acc
    (modQ (CPoly.add [c] r.1) m, r.2)) ([], [])

/-- `U`, `V` with `L(X) W / S′(X) = U(v) + V(v) y` modulo `S_T(v)` (`X`, `W` the forward map),
computed in `(ℚ[v]/(S_T))[y]/(y² − q)`. -/
def utvt (d : QD) (S L ST : CPoly ℚ) : CPoly ℚ × CPoly ℚ :=
  let q := modQ d.q ST
  let iX := invModQ d.Xd ST
  let iW := invModQ d.Wd ST
  let X : CPoly ℚ × CPoly ℚ := (modQ (CPoly.mul d.X0 iX) ST, modQ (CPoly.mul d.X1 iX) ST)
  let W : CPoly ℚ × CPoly ℚ := (modQ (CPoly.mul d.W0 iW) ST, modQ (CPoly.mul d.W1 iW) ST)
  pmul q ST (pmul q ST (peval q ST X L) W) (pinv q ST (peval q ST X (CPoly.deriv S)))

end QPP

/-- **The route** (proposals, then `supPtsQC`): the factors of `S_q` by increasing degree, a
prime certificate below `PB`, the field of one point (degree at most `cap`); the bound on the
reduced orders `maxOrd` over a field of degree at most 4, `maxOrd8` above. -/
def supPtsQP (f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (d : QD)
    (cap PB B np maxOrd maxOrd8 : ℕ) : Bool :=
  let S := trim (nbPartK f D)
  if S.length ≤ 1 then false else
  match hermQ f (A.getD 1 []) D with
  | none => false
  | some (_, T) =>
    let L := PP.invL f S T
    match ZFB.factorZB (toZP d.Sq) with
    | none => false
    | some facs =>
      let facs := facs.mergeSort fun a b ↦ a.length ≤ b.length
      let SZ := toZP d.Sq
      let κS : ℚ := (SZ.getLastD 0 : ℚ) / d.Sq.getLastD 1
      let dd := denF d.q
      let fZ : List ℤ := d.q.map fun c ↦ (c * dd * dd).num
      facs.any fun STZ ↦
        let ST : CPoly ℚ := STZ.map fun a : ℤ ↦ (a : ℚ)
        if ST.length ≤ 1 then false else
        match PP.certP PB SZ STZ fZ with
        | none => false
        | some (p, rs, r0) =>
          match PP.orbitField cap d.q ST with
          | none => false
          | some (M1, αr, βr) =>
            let UV := QPP.utvt d S L ST
            supPtsQC f A D d ⟨L, ST, M1, αr, βr, UV.1, UV.2, SZ, STZ, fZ, κS, 1, dd, p, rs, r0⟩
              B np (if Kron.degC M1 ≤ 4 then maxOrd else maxOrd8)

end Sup
