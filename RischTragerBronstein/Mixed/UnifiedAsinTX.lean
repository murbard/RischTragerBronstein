import RischTragerBronstein.Mixed.UnifiedAsinXP
import RischTragerBronstein.Mixed.AsinTXCore

/-!
# Two arcsines and an exponential over a curve of genus 1

`eˣ acos(x) acos(x + 1)`: after the reading of the first conic on a line `w` (`asnDC`) and the
normalization of the second radical (`RNG.rnRun`, `dzRun`), the integrand is a polynomial in two
arctangents `θ_b`, `θ_t` (one with a derivative in `ℚ(w)`, the other in `ℚ(w) y`) whose
coefficients are Laurent polynomials in `τ = exp(g)`, `g ∈ ℚ(w)`, over `F = ℚ(w, y)`,
`y² = P(w)`.

* **The reduction** (`TX.xreduce`, untrusted): the leading term `a θ_b^i θ_t^j`, `a = ∑ₖ aₖ τᵏ`, is
  removed by `h = ∑ hₖ τᵏ`, `hₖ′ + k η hₖ = aₖ` for `k ≠ 0` (`rdeRationalW` on the even and the odd
  part) and `a₀ = h₀′ + δ_b η_b (+ δ_t η_t)` (`TP.liF`), so that `e = H′ + R`.
* **Remainder in `F`** (`txAt`, `txAt_ok`): `e = (q H)′ + g` checked (`tpChk_val`), `g ∈ F` decided by
  `D₀` in its own field, the nodes put back (`tpRem_ok`). Both answers.
* **Not elementary** (`tx2Core_spec`): the reduction stuck at a leading coefficient
  `(∑ₖ (a₀ₖ + a₁ₖ y) τᵏ)/τⁿ` one of whose Risch equations has no solution in its even or its odd
  part (`rdeRationalW`); `e = (q H)′ + R` checked, and `R` refuted by `TXC.tx_not_elem`.
-/

open Polynomial Differential IntermediateField

namespace Uni

open UE

namespace TX

open TP XP CPoly

/-! ### Polynomials in two arctangents over `F[τ, τ⁻¹]` (untrusted) -/

/-- `(((i, j), k), c)` for `c θ_b^i θ_t^j τᵏ`. -/
abbrev XPol := List (((ℕ × ℕ) × ℤ) × FE)

def xadd1 (R : XPol) (k : (ℕ × ℕ) × ℤ) (c : FE) : XPol :=
  if R.any (fun t ↦ t.1 == k) then
    (R.map fun t ↦ if t.1 == k then (t.1, feAdd t.2 c) else t).filter fun t ↦ !feZ t.2
  else if feZ c then R else R ++ [(k, c)]

def xadd (R S : XPol) : XPol := S.foldl (fun acc t ↦ xadd1 acc t.1 t.2) R
def xneg (R : XPol) : XPol := R.map fun t ↦ (t.1, feNeg t.2)
def xmul (P : CPoly ℚ) (R S : XPol) : XPol :=
  R.foldl (fun acc a ↦ S.foldl (fun acc b ↦
    xadd1 acc ((a.1.1.1 + b.1.1.1, a.1.1.2 + b.1.1.2), a.1.2 + b.1.2) (feMul P a.2 b.2)) acc) []

/-- The derivative: `θ_b′ = η_b`, `θ_t′ = η_t`, `τ′ = η τ`. -/
def xder (P : CPoly ℚ) (ηb ηt ητ : FE) (R : XPol) : XPol :=
  R.foldl (fun (acc : XPol) (t : ((ℕ × ℕ) × ℤ) × FE) ↦
    let i := t.1.1.1
    let j := t.1.1.2
    let k := t.1.2
    let acc := xadd1 acc t.1 (feAdd (feDer P t.2) (feMul P (feSc (k : ℚ) t.2) ητ))
    let acc := if i = 0 then acc else
      xadd1 acc ((i - 1, j), k) (feMul P (feSc i t.2) ηb)
    if j = 0 then acc else xadd1 acc ((i, j - 1), k) (feMul P (feSc j t.2) ηt)) []

/-- The value of an expression; inverses only of monomials `c τᵏ`. -/
def xev (P : CPoly ℚ) (yN bN tN τN : UE) : UE → Option XPol
  | .x => some [(((0, 0), 0), (([0, 1], [1]), rfC 0))]
  | .cst q => some (if q = 0 then [] else [(((0, 0), 0), feC q)])
  | .add a b => do
    let r ← xev P yN bN tN τN a
    let s ← xev P yN bN tN τN b
    pure (xadd r s)
  | .mul a b => do
    let r ← xev P yN bN tN τN a
    let s ← xev P yN bN tN τN b
    pure (xmul P r s)
  | .neg a => (xev P yN bN tN τN a).map xneg
  | .inv a => do
    let r ← xev P yN bN tN τN a
    match r with
    | [(((0, 0), k), c)] => do
      let i ← feInv P c
      pure [(((0, 0), -k), i)]
    | _ => none
  | .root n a => if UE.root n a = yN then some [(((0, 0), 0), (rfC 0, rfC 1))] else none
  | .atan a =>
    if UE.atan a = bN then some [(((1, 0), 0), feC 1)]
    else if UE.atan a = tN then some [(((0, 1), 0), feC 1)] else none
  | .exp a => if UE.exp a = τN then some [(((0, 0), 1), feC 1)] else none
  | .log _ => none

/-- The leading key: largest degree in `θ_t`, then in `θ_b`. -/
def xlead (R : XPol) : Option (ℕ × ℕ) :=
  R.foldl (fun acc t ↦ if feZ t.2 then acc else match acc with
    | none => some t.1.1
    | some s => if t.1.1.2 > s.2 ∨ (t.1.1.2 = s.2 ∧ t.1.1.1 > s.1) then some t.1.1 else some s)
    none

/-- The coefficient of `θ_b^i θ_t^j`, a Laurent polynomial in `τ`. -/
def coefL (R : XPol) (ij : ℕ × ℕ) : List (ℤ × FE) :=
  (R.filter fun t ↦ t.1.1 == ij).map fun t ↦ (t.1.2, t.2)

/-- The Risch equation `b′ + k η b = c` in `F`, even and odd part apart. -/
def solveK (P Gn Gd μ : CPoly ℚ) (k : ℤ) (c : FE) : Option FE := do
  let kq : ℚ := (k : ℚ)
  let H := hOdd P Gn Gd kq
  let y0 ← if rfZ c.1 then some (rfC 0) else
    (rdeRationalW (scaleMu kq μ) (smul kq Gn) Gd c.1.1 c.1.2).map fun r ↦ rfN r
  let y1 ← if rfZ c.2 then some (rfC 0) else
    (rdeRationalW (muOf H) H.1 H.2 c.2.1 c.2.2).map fun r ↦ rfN r
  pure (y0, y1)

structure XRed where
  H : XPol
  R : XPol
  stuck : Bool

/-- **The reduction**: `e = H′ + R`. -/
def xreduce (P Gn Gd μ : CPoly ℚ) (ηb ηt ητ : FE) : ℕ → XPol → XPol → XRed
  | 0, H, R => ⟨H, R, true⟩
  | fuel + 1, H, R =>
    match xlead R with
    | none => ⟨H, R, false⟩
    | some (i, j) =>
      let L := coefL R (i, j)
      let hk := (L.filter fun t ↦ t.1 ≠ 0).mapM fun t ↦
        (solveK P Gn Gd μ t.1 t.2).map fun s ↦ (((i, j), t.1), s)
      match hk with
      | none => ⟨H, R, true⟩
      | some hs =>
        if i = 0 ∧ j = 0 then
          if hs.isEmpty then ⟨H, R, false⟩ else
          let Hn := xadd [] hs
          xreduce P Gn Gd μ ηb ηt ητ fuel (xadd H Hn) (xadd R (xneg (xder P ηb ηt ητ Hn)))
        else
        let a0 := ((L.find? fun t ↦ t.1 == 0).map (·.2)).getD (feC 0)
        let etas := if i = 0 then [ηb, ηt] else [ηb]
        match (if feZ a0 then some (feC 0, [0, 0]) else liF P a0 etas) with
        | none => ⟨H, R, true⟩
        | some (h, ds) =>
          let δb := ds.getD 0 0
          let δt := ds.getD 1 0
          let Hn := xadd (xadd (xadd [] hs) [(((i, j), 0), h)])
            ([(((i + 1, j), 0), feC (δb / (i + 1 : ℚ)))] ++
              (if i = 0 then [(((0, j + 1), 0), feC (δt / (j + 1 : ℚ)))] else []))
          xreduce P Gn Gd μ ηb ηt ητ fuel (xadd H Hn) (xadd R (xneg (xder P ηb ηt ητ Hn)))

/-! ### Back to expressions -/

/-- The shift making all the powers of `τ` natural. -/
def shiftN (R : XPol) : ℕ :=
  (R.foldl (fun (m : ℤ) (t : ((ℕ × ℕ) × ℤ) × FE) ↦ min m t.1.2) 0).natAbs

/-- The terms grouped by the key `(i, j)`, the powers of `τ` shifted by `n`. -/
def groupR (R : XPol) (n : ℕ) : List ((ℕ × ℕ) × List (ℕ × FE)) :=
  (R.map (·.1.1)).eraseDups.map fun ij ↦
    (ij, (coefL R ij).map fun (t : ℤ × FE) ↦ ((t.1 + (n : ℤ)).toNat, t.2))

/-- `∑ (∑ₖ cₖ τᵏ)/τⁿ θ_b^i θ_t^j`. -/
def gUE (yN bN tN τN : UE) (n : ℕ) (G : List ((ℕ × ℕ) × List (ℕ × FE))) : UE :=
  G.foldl (fun acc t ↦ .add acc (.mul (.mul (lUE yN τN t.2) (.inv (powUE τN n)))
    (.mul (powUE bN t.1.1) (powUE tN t.1.2)))) (.cst 0)

/-- `H` as an expression. -/
def hUE (yN bN tN τN : UE) (H : XPol) : UE :=
  let n := shiftN H
  gUE yN bN tN τN n (groupR H n)

def gget {β : Type} (G : List ((ℕ × ℕ) × List β)) (k : ℕ × ℕ) : List β :=
  ((G.find? fun t ↦ t.1 == k).map (·.2)).getD []

/-! ### The data -/

/-- The nodes `√P`, `atan u_e`, `atan u_o`, `exp g`, the derivatives `η_e`, `η_o`, `η = g′ = G_n/G_d`,
`μ` an annihilator of the residues of `η`. -/
structure TXD where
  P : CPoly ℚ
  a : UE
  ue : UE
  uo : UE
  g : UE
  ηe : FE
  ηo : FE
  Gn : CPoly ℚ
  Gd : CPoly ℚ
  μ : CPoly ℚ

def findTX (e : UE) : Option TXD := do
  let ns := e.nodes.eraseDups
  if ns.length ≠ 4 then none else
  let a ← ns.findSome? fun n ↦ match n with
    | .root 2 a => some a
    | _ => none
  let g ← ns.findSome? fun n ↦ match n with
    | .exp g => some g
    | _ => none
  let atans := ns.filter fun n ↦ match n with
    | .atan _ => true
    | _ => false
  if atans.length ≠ 2 then none else
  let u1 ← match atans.head? with
    | some (.atan u) => some u
    | _ => none
  let u2 ← match atans.getLast? with
    | some (.atan u) => some u
    | _ => none
  let P ← polyOf a
  if pdeg P < 3 then none else
  let yN := UE.root 2 a
  let η1 ← atanEta P yN u1
  let η2 ← atanEta P yN u2
  let r ← if rfZ η1.2 && rfZ η2.1 && !rfZ η1.1 && !rfZ η2.2 then some (u1, u2, η1, η2)
    else if rfZ η2.2 && rfZ η1.1 && !rfZ η2.1 && !rfZ η1.2 then some (u2, u1, η2, η1) else none
  let gr ← ratOf g
  let G := rfN (sub (mul (deriv gr.1) gr.2) (mul gr.1 (deriv gr.2)), mul gr.2 gr.2)
  if rfZ G then none else
  pure ⟨P, a, r.1, r.2.1, g, r.2.2.1, r.2.2.2, G.1, G.2,
    findMu (simplePart G.2) (residuePolyW G.1 G.2)⟩

/-- The reduction with the bottom arctangent the even one (`ev = true`) or the odd one. -/
def runX (d : TXD) (ev : Bool) (e : UE) : Option (UE × UE × XRed) := do
  let (bN, tN, ηb, ηt) :=
    if ev then (UE.atan d.ue, UE.atan d.uo, d.ηe, d.ηo) else (UE.atan d.uo, UE.atan d.ue, d.ηo, d.ηe)
  let R0 ← xev d.P (.root 2 d.a) bN tN (.exp d.g) e
  pure (bN, tN, xreduce d.P d.Gn d.Gd d.μ ηb ηt ((d.Gn, d.Gd), rfC 0) 40 [] R0)

/-! ### The checks -/

/-- `g′ = G_n/G_d`. -/
def gChk (g : UE) (Gn Gd : CPoly ℚ) : Bool :=
  match ratOf g with
  | some gr => beq (mul Gn (mul gr.2 gr.2)) (mul Gd (sub (mul (deriv gr.1) gr.2)
      (mul gr.1 (deriv gr.2))))
  | none => false

/-- The certificate at the power `j₀` (as `XP.xpKey`): the even part, or the odd part. -/
def txKey (P Gn Gd μ : CPoly ℚ) (n j0 : ℕ) (c : FE) : Bool :=
  let kq : ℚ := (((j0 : ℤ) - n : ℤ) : ℚ)
  let H := hOdd P Gn Gd kq
  let ν := muOf H
  decide (j0 ≠ n) &&
  ((!isZero c.1.2 && (rdeRationalW (scaleMu kq μ) (smul kq Gn) Gd c.1.1 c.1.2).isNone) ||
   (!isZero c.2.2 &&
    (beq (mul H.1 (mul (smul 2 P) Gd))
      (mul H.2 (add (mul (deriv P) Gd) (mul (smul (2 * kq) P) Gn))) &&
    (!isZero H.1 && (!isZero H.2 && (Tower.Tower2Spec.coprimeCheck H.1 H.2 &&
    (hyperexpMonomialCheck H.1 H.2 ν && (rdeRationalW ν H.1 H.2 c.2.1 c.2.2).isNone)))))))

/-- Distinct keys, the coefficients expressions in `y` and `τ` only. -/
def gOK (yN τN : UE) (G : List ((ℕ × ℕ) × List (ℕ × FE))) : Bool :=
  (G.map (·.1)).Nodup && G.all fun t ↦ (t.2.map (·.1)).Nodup &&
    (lUE yN τN t.2).nodes.all fun m ↦ decide (m = yN ∨ m = τN)

/-- The leading key and the keys below it. -/
def leadOKG (G : List ((ℕ × ℕ) × List (ℕ × FE))) (i0 j0 : ℕ) : Bool :=
  decide ((i0, j0) ∈ G.map (·.1)) &&
    (G.map (·.1)).all fun k ↦ decide (k.2 < j0 ∨ (k.2 = j0 ∧ k.1 ≤ i0))

/-- **The checks of the answer *not elementary*** (right-nested). -/
def tx2Core (d : TXD) (ev : Bool) (e Hx : UE) (n : ℕ) (G : List ((ℕ × ℕ) × List (ℕ × FE)))
    (i0 j0 : ℕ) (L0 : List (ℕ × FE)) : Bool :=
  let yN := UE.root 2 d.a
  let τN := UE.exp d.g
  let bN := if ev then UE.atan d.ue else UE.atan d.uo
  let tN := if ev then UE.atan d.uo else UE.atan d.ue
  let re := d.ηe.1.1
  let se := d.ηe.1.2
  let od := oData d.ηo.2 d.P
  let fl := AX.fList e 2
  e.nodes.all (fun m ↦ decide (m = yN ∨ m = UE.atan d.ue ∨ m = UE.atan d.uo ∨ m = τN)) &&
  (decide (polyOf d.a = some d.P) && (squarefreeCheck d.P && (decide (1 < (trim d.P).length) &&
  (primChk true d.ue re se && (squarefreeCheck se && (!isZero re &&
  (decide ((trim re).length < (trim se).length) &&
  (decide (UE.atan d.ue ∈ e.nodes) && (decide (UE.atan d.uo ∈ e.nodes) &&
  (decide (yN ∈ e.nodes) && (decide (τN ∈ e.nodes) &&
  (tpChkG fl e (.mul (rfUE (od.1, mul od.2.1 od.2.2)) (.inv yN)) (.atan d.uo) (.cst 0) &&
  (!isZero od.1 && (squarefreeCheck od.2.1 && (decide (1 < (trim od.2.1).length) &&
  (Tower.Tower2Spec.coprimeCheck od.2.1 od.2.2 && (Tower.Tower2Spec.coprimeCheck od.2.1 od.1 &&
  (Tower.Tower2Spec.coprimeCheck od.2.1 d.P && (!isZero od.2.2 &&
  (gChk d.g d.Gn d.Gd && (!isZero d.Gn && (!isZero d.Gd &&
  (Tower.Tower2Spec.coprimeCheck d.Gn d.Gd && (hyperexpMonomialCheck d.Gn d.Gd d.μ &&
  (tpChk fl e Hx (gUE yN bN tN τN n G) &&
  (gOK yN τN G && (leadOKG G i0 j0 && (decide (gget G (i0, j0) = L0) &&
  ((L0.map (·.1)).Nodup && L0.any fun t ↦ txKey d.P d.Gn d.Gd d.μ n t.1 t.2)))))))))))))))))))))))))))))

/-! ### Values -/

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma val_gUE_aux (yN bN tN τN : UE) (n : ℕ) : ∀ (G : List ((ℕ × ℕ) × List (ℕ × FE))) (acc : UE),
    UE.val x ρ (G.foldl (fun acc t ↦ .add acc (.mul (.mul (lUE yN τN t.2) (.inv (powUE τN n)))
      (.mul (powUE bN t.1.1) (powUE tN t.1.2)))) acc) =
    UE.val x ρ acc + (G.map fun t ↦ UE.val x ρ (lUE yN τN t.2) * (UE.val x ρ τN ^ n)⁻¹ *
      (UE.val x ρ bN ^ t.1.1 * UE.val x ρ tN ^ t.1.2)).sum
  | [], acc => by simp
  | t :: G, acc => by
    rw [List.foldl_cons, val_gUE_aux yN bN tN τN n G, List.map_cons, List.sum_cons]
    simp only [UE.val, val_powUE]
    ring

lemma val_gUE (yN bN tN τN : UE) (n : ℕ) (G : List ((ℕ × ℕ) × List (ℕ × FE))) :
    UE.val x ρ (gUE yN bN tN τN n G) = (G.map fun t ↦ UE.val x ρ (lUE yN τN t.2) *
      (UE.val x ρ τN ^ n)⁻¹ * (UE.val x ρ bN ^ t.1.1 * UE.val x ρ tN ^ t.1.2)).sum := by
  rw [gUE, val_gUE_aux]
  simp [UE.val]

end Val

lemma sum_keysG {β M : Type} [AddCommMonoid M] (g : ℕ × ℕ → List β → M) :
    ∀ G : List ((ℕ × ℕ) × List β), (G.map (·.1)).Nodup →
      (G.map fun t ↦ g t.1 t.2).sum = ∑ k ∈ (G.map (·.1)).toFinset, g k (gget G k)
  | [], _ => by simp
  | t :: G, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, List.map_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hnd.1), sum_keysG g G hnd.2]
    have h1 : gget (t :: G) t.1 = t.2 := by simp [gget]
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≠ t.1 := fun h ↦ hnd.1 (by rw [← h]; simpa using hk)
    have h2 : gget (t :: G) k = gget G k := by
      simp only [gget, List.find?_cons]
      rw [show (t.1 == k) = false from by simpa using Ne.symm hk']
    rw [h2]

lemma gget_of_mem {β : Type} : ∀ (G : List ((ℕ × ℕ) × List β)), (G.map (·.1)).Nodup →
    ∀ t ∈ G, gget G t.1 = t.2
  | [], _, t, h => by cases h
  | u :: G, hnd, t, ht => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [gget]
    · have hne : u.1 ≠ t.1 := fun h ↦ hnd.1 (by rw [h]; exact List.mem_map_of_mem ht)
      have h2 : gget (u :: G) t.1 = gget G t.1 := by
        simp only [gget, List.find?_cons]
        rw [show (u.1 == t.1) = false from by simpa using hne]
      rw [h2, gget_of_mem G hnd.2 t ht]

set_option maxHeartbeats 3200000 in
/-- **The answer *not elementary* is correct**, by `TXC.tx_not_elem`. -/
theorem tx2Core_spec (d : TXD) (ev : Bool) (e Hx : UE) (n : ℕ)
    (G : List ((ℕ × ℕ) × List (ℕ × FE))) (i0 j0 : ℕ) (L0 : List (ℕ × FE))
    (h : tx2Core d ev e Hx n G i0 j0 L0 = true)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) :
    ¬HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold tx2Core at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_true] at h
  obtain ⟨hnodes, hPa, hPsq, hPlen, hpc, hsesq, hre0, hrese, hmemE, hmemO, hmemY, hmemT, hchkO,
    hqn0, hmqsq, hmqlen, hc1, hc2, hc3, hMq0, hgchk, hGn0, hGd0, hGcop, hGcert, hchkR, hgok, hlok,
    hL0, hnd0, ⟨tk, htk, hkey⟩⟩ := h
  set y := ρ (UE.root 2 d.a) with hydef
  set θe := ρ (UE.atan d.ue) with hθedef
  set θo := ρ (UE.atan d.uo) with hθodef
  set τ := ρ (UE.exp d.g) with hτdef
  set re := d.ηe.1.1 with hredef
  set se := d.ηe.1.2 with hsedef
  set qn := (oData d.ηo.2 d.P).1 with hqndef
  set mq := (oData d.ηo.2 d.P).2.1 with hmqdef
  set Mq := (oData d.ηo.2 d.P).2.2 with hMqdef
  have hnzE : ∀ q : CPoly ℚ, isZero q = false → aeval x (toPoly q) ≠ 0 :=
    fun q hq ↦ Curves.MT.Front.P_ne_zero hC x hx q hq
  have hnzQ : ∀ q : CPoly ℚ, toPoly q ≠ 0 → isZero q = false := fun q hq ↦ by
    rcases h0 : isZero q
    · rfl
    · exact absurd ((isZero_iff q).mp h0) hq
  have hnz0 : ∀ q : CPoly ℚ, isZero q = false → toPoly q ≠ 0 := fun q hq h0 ↦ by
    rw [(isZero_iff q).mpr h0] at hq
    cases hq
  have hdeg0 : ∀ m : CPoly ℚ, 1 < (trim m).length → 0 < (toPoly m).natDegree := fun m hm ↦ by
    have htr : trim m ≠ [] := fun h0 ↦ by rw [h0] at hm; simp at hm
    have hL := length_trim htr
    omega
  have hsqP := squarefreeCheck_sound hPsq
  -- the radical
  have hy : y ^ 2 = aeval x (toPoly d.P) := (hR.1 2 d.a hmemY).trans (polyOf_val x ρ d.a d.P hPa)
  have hP0 : aeval x (toPoly d.P) ≠ 0 := hnzE d.P (hnzQ d.P hsqP.ne_zero)
  have hy0 : y ≠ 0 := fun h0 ↦ hP0 (by rw [← hy, h0]; ring)
  -- `θ_e`
  have hθe : θe′ = aeval x (toPoly re) / aeval x (toPoly se) :=
    prim_deriv true d.ue re se hpc hC x ρ hx e hR hmemE
  -- `θ_o`
  have hmqsq' := squarefreeCheck_sound hmqsq
  have hmqMq : aeval x (toPoly mq * toPoly Mq) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (hnzE mq (hnzQ mq hmqsq'.ne_zero)) (hnzE Mq hMq0)
  obtain ⟨q, hq⟩ := tpChkG_val x ρ _ e _ _ _ hR hx (AX.fList_ok x ρ e hR hx 2) hchkO
  simp only [UE.val, val_rfUE, toPoly_mul, Rat.cast_zero, add_zero] at hq
  rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul] at hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, zero_mul] at hq
    exact mul_ne_zero (div_ne_zero (hnzE qn hqn0) hmqMq) (inv_ne_zero hy0) hq
  have hθo : θo′ = ((q⁻¹ : ℚ) : E) * (aeval x (toPoly qn) / aeval x (toPoly mq * toPoly Mq)) / y := by
    have hq' : (q : E) ≠ 0 := Rat.cast_ne_zero.mpr hq0
    rw [← hθodef, ← hydef] at hq
    rw [map_mul]
    calc θo′ = ((q : E))⁻¹ * ((q : E) * θo′) := by rw [← mul_assoc, inv_mul_cancel₀ hq', one_mul]
      _ = ((q : E))⁻¹ * (aeval x (toPoly qn) / (aeval x (toPoly mq) * aeval x (toPoly Mq)) *
          y⁻¹) := by rw [← hq, map_mul]
      _ = _ := by rw [Rat.cast_inv]; ring
  -- `τ`
  obtain ⟨hτ1, hτ0⟩ := hR.2.1 d.g hmemT
  have hτ : τ′ = aeval x (toPoly d.Gn) / aeval x (toPoly d.Gd) * τ := by
    unfold gChk at hgchk
    split at hgchk
    · next gr hgr =>
      have hu := ratOf_val x ρ (fun q hq ↦ hnzE q hq) d.g gr hgr
      have hD0 : aeval x (toPoly gr.2) ≠ 0 := hnzE _ (ratOf_den d.g gr hgr)
      have hGd0' := hnzE _ hGd0
      have hdN : (aeval x (toPoly gr.1))′ = aeval x (toPoly (CPoly.deriv gr.1)) := by
        rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
      have hdD : (aeval x (toPoly gr.2))′ = aeval x (toPoly (CPoly.deriv gr.2)) := by
        rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
      have h1 := congrArg (aeval x) ((beq_iff _ _).mp hgchk)
      simp only [toPoly_mul, toPoly_sub, map_mul, map_sub] at h1
      have hgd : (UE.val x ρ d.g)′ = aeval x (toPoly d.Gn) / aeval x (toPoly d.Gd) := by
        rw [hu]
        change (aeval x (toPoly gr.1) / aeval x (toPoly gr.2))′ = _
        rw [Derivation.leibniz_div, hdN, hdD]
        simp only [smul_eq_mul]
        rw [eq_div_iff hGd0']
        field_simp
        first
        | linear_combination -h1
        | linear_combination h1
      rw [hτ1, hgd]
    · cases hgchk
  -- the field
  have hgen : ∀ z : E, z ∈ adjoin Kc ({x, y, θe, θo, τ} : Set E) := fun z ↦ by
    refine adjoin_le_iff.mpr ?_ (hG z)
    rintro w (rfl | ⟨m, hm, rfl⟩)
    · exact subset_adjoin Kc _ (by simp)
    · rcases hnodes m hm with rfl | rfl | rfl | rfl
      · exact subset_adjoin Kc _ (by simp [hydef])
      · exact subset_adjoin Kc _ (by simp [hθedef])
      · exact subset_adjoin Kc _ (by simp [hθodef])
      · exact subset_adjoin Kc _ (by simp [hτdef])
  -- the integrand and the remainder
  obtain ⟨q', hq'⟩ := tpChk_val x ρ _ e _ _ hR hx (AX.fList_ok x ρ e hR hx 2) hchkR
  unfold gOK at hgok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hgok
  obtain ⟨hndG, hgok⟩ := hgok
  unfold leadOKG at hlok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hlok
  obtain ⟨hS, hlead'⟩ := hlok
  set S := (G.map (·.1)).toFinset with hSdef
  set c : ℕ × ℕ → E := fun k ↦ UE.val x ρ (lUE (UE.root 2 d.a) (UE.exp d.g) (gget G k)) *
    (τ ^ n)⁻¹ with hcdef
  have hvalR : UE.val x ρ (gUE (UE.root 2 d.a) (if ev then UE.atan d.ue else UE.atan d.uo)
      (if ev then UE.atan d.uo else UE.atan d.ue) (UE.exp d.g) n G) =
      ∑ k ∈ S, c k * (if ev then θe else θo) ^ k.1 * (if ev then θo else θe) ^ k.2 := by
    rw [val_gUE, sum_keysG (fun k L ↦ UE.val x ρ (lUE (UE.root 2 d.a) (UE.exp d.g) L) *
      (UE.val x ρ (UE.exp d.g) ^ n)⁻¹ *
      (UE.val x ρ (if ev then UE.atan d.ue else UE.atan d.uo) ^ k.1 *
        UE.val x ρ (if ev then UE.atan d.uo else UE.atan d.ue) ^ k.2)) G hndG]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have e1 : UE.val x ρ (if ev then UE.atan d.ue else UE.atan d.uo) = if ev then θe else θo := by
      cases ev <;> rfl
    have e2 : UE.val x ρ (if ev then UE.atan d.uo else UE.atan d.ue) = if ev then θo else θe := by
      cases ev <;> rfl
    have e3 : UE.val x ρ (UE.exp d.g) = τ := rfl
    rw [e1, e2, e3]
    simp only [hcdef]
    ring
  -- the coefficients in `ℚ(x, y, τ)`
  set M : IntermediateField Kc E := adjoin Kc ({x, y, τ} : Set E) with hMdef
  have hxM : x ∈ M := subset_adjoin Kc _ (by simp)
  have hyM : y ∈ M := subset_adjoin Kc _ (by simp)
  have hτM : τ ∈ M := subset_adjoin Kc _ (by simp)
  have hc : ∀ k ∈ S, c k ∈ M := fun k hk ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    rw [hcdef]
    dsimp only
    rw [gget_of_mem G hndG t ht]
    refine mul_mem (UE.val_mem_of_nodes x ρ M hxM _ fun m hm ↦ ?_) (inv_mem (pow_mem hτM n))
    rcases (hgok t ht).2 m hm with rfl | rfl
    · exact hyM
    · exact hτM
  -- the leading coefficient
  set Tk := (L0.map (·.1)).toFinset with hTkdef
  set a0 : ℕ → E := fun k ↦ UE.val x ρ (rfUE (lgetN L0 k).1) with ha0def
  set a1 : ℕ → E := fun k ↦ UE.val x ρ (rfUE (lgetN L0 k).2) with ha1def
  have hlc : c (i0, j0) = (∑ k ∈ Tk, (a0 k + a1 k * y) * τ ^ k) / τ ^ n := by
    simp only [hcdef]
    rw [hL0, val_lUE, sum_keysN (fun k cf ↦ UE.val x ρ (feUE (.root 2 d.a) cf) *
      UE.val x ρ (.exp d.g) ^ k) L0 hnd0, div_eq_mul_inv]
    have hs : ∀ k ∈ Tk, UE.val x ρ (feUE (.root 2 d.a) (lgetN L0 k)) * UE.val x ρ (.exp d.g) ^ k =
        (a0 k + a1 k * y) * τ ^ k := fun k _ ↦ by rw [val_feUE]; rfl
    rw [Finset.sum_congr rfl hs]
  have ha : ∀ k ∈ Tk, a0 k ∈ adjoin Kc ({x} : Set E) ∧ a1 k ∈ adjoin Kc ({x} : Set E) :=
    fun k _ ↦ by
      simp only [ha0def, ha1def, val_rfUE]
      exact ⟨div_mem (aeval_mem_adj x _) (aeval_mem_adj x _),
        div_mem (aeval_mem_adj x _) (aeval_mem_adj x _)⟩
  have hget : lgetN L0 tk.1 = tk.2 := lgetN_of_mem L0 hnd0 tk htk
  have hm0 : tk.1 ∈ Tk := List.mem_toFinset.mpr (List.mem_map_of_mem htk)
  have ha0v : a0 tk.1 = aeval x (toPoly tk.2.1.1) / aeval x (toPoly tk.2.1.2) := by
    simp only [ha0def, hget, val_rfUE]
  have ha1v : a1 tk.1 = aeval x (toPoly tk.2.2.1) / aeval x (toPoly tk.2.2.2) := by
    simp only [ha1def, hget, val_rfUE]
  unfold txKey at hkey
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at hkey
  obtain ⟨hm0n, hcert⟩ := hkey
  have hrde : (∃ A D : CPoly ℚ, a0 tk.1 = aeval x (toPoly A) / aeval x (toPoly D) ∧
        toPoly D ≠ 0 ∧
        rdeRationalW (scaleMu ((((tk.1 : ℤ) - n : ℤ)) : ℚ) d.μ)
          (smul ((((tk.1 : ℤ) - n : ℤ)) : ℚ) d.Gn) d.Gd A D = none) ∨
      (∃ A D Hn Hd ν : CPoly ℚ, a1 tk.1 = aeval x (toPoly A) / aeval x (toPoly D) ∧
        toPoly D ≠ 0 ∧
        toPoly Hn * (C 2 * toPoly d.P * toPoly d.Gd) = toPoly Hd * (derivative (toPoly d.P) *
          toPoly d.Gd + C (2 * ((((tk.1 : ℤ) - n : ℤ)) : ℚ)) * toPoly d.P * toPoly d.Gn) ∧
        toPoly Hn ≠ 0 ∧ toPoly Hd ≠ 0 ∧ IsCoprime (toPoly Hn) (toPoly Hd) ∧
        hyperexpMonomialCheck Hn Hd ν = true ∧ rdeRationalW ν Hn Hd A D = none) := by
    rcases hcert with ⟨hd0, hnone⟩ | ⟨hd0, hHid, hHn0, hHd0, hHcop, hHcert, hnone⟩
    · exact Or.inl ⟨tk.2.1.1, tk.2.1.2, ha0v, hnz0 _ hd0, hnone⟩
    · refine Or.inr ⟨tk.2.2.1, tk.2.2.2, _, _, _, ha1v, hnz0 _ hd0, ?_, hnz0 _ hHn0, hnz0 _ hHd0,
        Tower.coprimeCheck_sound hHcop, hHcert, hnone⟩
      have h1 := (beq_iff _ _).mp hHid
      simp only [toPoly_mul, toPoly_smul, toPoly_add, toPoly_deriv] at h1
      rw [h1]
  intro hEl
  refine TXC.tx_not_elem hC x y θe θo τ hx d.P hPsq hPlen hy (toPoly re) (toPoly se) hθe
    (squarefreeCheck_sound hsesq) (degree_lt_of_trim_length_lt hrese) (hnz0 re hre0)
    (toPoly qn) (toPoly mq) (toPoly Mq) q⁻¹ (inv_ne_zero hq0) hθo (hdeg0 mq hmqlen) hmqsq'
    (Tower.coprimeCheck_sound hc1) (Tower.coprimeCheck_sound hc2) (Tower.coprimeCheck_sound hc3)
    (hnz0 Mq hMq0) d.Gn d.Gd d.μ hτ0 hτ (hnz0 _ hGn0) (hnz0 _ hGd0)
    (Tower.coprimeCheck_sound hGcop) hGcert hgen ev S c hc i0 j0 (List.mem_toFinset.mpr hS)
    (fun k hk ↦ hlead' k (List.mem_toFinset.mp hk)) Tk a0 a1 ha n tk.1 hm0 hm0n hlc hrde ?_
  rw [← hvalR]
  have := hEl.sub (hasElementaryIntegral_of_deriv ((q' : E) * UE.val x ρ Hx))
  rwa [hq', add_sub_cancel_left] at this

/-! ### The decider -/

/-- **One order of the arctangents**: the reduction; not stuck, the remainder in `F` decided by `D₀`;
stuck, the leading coefficient refuted. -/
def txAt (D0 : UE → Option Bool) (d : TXD) (ev : Bool) (e : UE) : Option Bool :=
  match runX d ev e with
  | some (bN, tN, r) =>
    let yN := UE.root 2 d.a
    let τN := UE.exp d.g
    let Hx := hUE yN bN tN τN r.H
    if r.stuck then
      match xlead r.R with
      | some (i0, j0) =>
        let n := shiftN r.R
        let G := groupR r.R n
        if tx2Core d ev e Hx n G i0 j0 (gget G (i0, j0)) then some false else none
      | none => none
    else if !(r.R.all fun t ↦ t.1 == ((0, 0), 0)) then none
    else
      let g := feUE yN (((r.R.find? fun t ↦ t.1 == ((0, 0), 0)).map (·.2)).getD (feC 0))
      if tpChk (AX.fList e 2) e Hx g && zOK g (tpR e g) then D0 g else none
  | none => none

lemma txAt_ok (D0 : UE → Option Bool) (hD0 : UOK D0) (d : TXD) (ev : Bool) :
    UOK (txAt D0 d ev) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold txAt at h
  split at h
  · dsimp only at h
    split_ifs at h with h1 h2 h3
    · split at h
      · split_ifs at h with h4
        obtain rfl := (Option.some.inj h).symm
        simp only [Bool.false_eq_true, false_iff]
        exact tx2Core_spec d ev e _ _ _ _ _ _ h4 hC x ρ hx hR hG
      · cases h
    · simp only [Bool.and_eq_true] at h3
      exact tpRem_ok D0 hD0 e _ _ ans h3.1 h3.2 h hC hconst x ρ hx hR hG
  · cases h

/-- **Two arctangents and an exponential**: both orders of the arctangents. -/
def txD (D0 : UE → Option Bool) (e : UE) : Option Bool :=
  (findTX e).bind fun d ↦ (txAt D0 d true e).orElse fun _ ↦ txAt D0 d false e

lemma txD_ok (D0 : UE → Option Bool) (hD0 : UOK D0) : UOK (txD D0) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold txD at h
  obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.mp h
  rcases res_orElse_some _ _ _ h with h1 | h1
  · exact txAt_ok D0 hD0 d true e ans h1 K' F' hC hconst x ρ hx hR hG
  · exact txAt_ok D0 hD0 d false e ans h1 K' F' hC hconst x ρ hx hR hG

end TX

/-- **Two arcsines and an exponential over two conics of genus 1**: the first conic read on a
line (`asnDC`), the second radical normalized (`RNG.rnRun`), the zero terms dropped (`dzRun`), then
`TX.txD`. -/
def asnTX (D0 : UE → Option Bool) (e : UE) : Option Bool :=
  asnDC (RNG.rnRun (dzRun (TX.txD D0))) e

/-- **`asnTX` is correct**, for a correct `D₀`. -/
theorem asnTX_spec (D0 : UE → Option Bool) (hD0 : UOK D0) (e : UE) (ans : Bool)
    (h : asnTX D0 e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  asnDC_ok _ (RNG.rnRun_ok _ (dzRun_ok _ (TX.txD_ok D0 hD0))) e ans h Kc E hC hconst x ρ hx hR hG

/-- `asnTX` with `uDecideS` for the remainder: **correct for every search**. -/
theorem asnTXS_spec (search : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : asnTX (fun g ↦ uDecideS (search g) g) e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  asnTX_spec _ (fun g ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uDecideS_spec (search g) g ans h hC hconst x ρ hx hR hG) e ans h hC hconst x ρ hx hR hG

/-- **When to try `asnTX`** (the tool's choice, no part of a theorem): one exponential and two
arctangents, the other nodes square roots of polynomials of degree at most `2` in two classes whose
compositum has genus `1`. -/
def asnTXGate (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  decide ((ns.filter fun n ↦ match n with
    | .atan _ => true
    | _ => false).length = 2) &&
  decide ((ns.filter fun n ↦ match n with
    | .exp _ => true
    | _ => false).length = 1) &&
  (ns.all fun n ↦ match n with
    | .atan _ => true
    | .exp _ => true
    | .root 2 a => (radPoly? a).isSome
    | _ => false) &&
  match conClasses e with
  | [a, b] => decide (2 < branchN a b)
  | _ => false

/-! ## One arcsine over a curve of genus 1 (`acos(x²)²/(x + 1)`, `y² = 1 − x⁴`)

The integrand is a polynomial in one arctangent `θ` with `θ′ ∈ ℚ(x) y` (odd) over `F = ℚ(x, y)`,
`y² = P(x)`, read directly in `x` (no conic). The reduction removes the leading term `a θʲ` by
`a = h′ + δ θ′` (`TP.liF`); not stuck, the remainder in `F` is decided by `D₀` (`tpRem_ok`);
stuck, the leading coefficient is refuted by its even part (not a derivative in `ℚ(x)`) or its odd
part (a simple pole), `TXC.p1_not_elem`. -/

namespace P1

open TP XP CPoly

/-- The nodes `√P` and `atan u` with `θ′ = η` odd. -/
structure D1 where
  P : CPoly ℚ
  a : UE
  u : UE
  η : FE

def find1 (e : UE) : Option D1 := do
  let ns := e.nodes.eraseDups
  if ns.length ≠ 2 then none else
  let a ← ns.findSome? fun n ↦ match n with
    | .root 2 a => some a
    | _ => none
  let u ← ns.findSome? fun n ↦ match n with
    | .atan u => some u
    | _ => none
  let P ← polyOf a
  if pdeg P < 3 then none else
  let η ← atanEta P (.root 2 a) u
  if rfZ η.1 && !rfZ η.2 then pure ⟨P, a, u, η⟩ else none

/-- **The reduction**: `e = H′ + R`, `H, R ∈ F[θ]` (keys `(0, j)`). -/
def red1 (P : CPoly ℚ) (η : FE) : ℕ → TPol → TPol → Red
  | 0, H, R => ⟨H, R, true⟩
  | fuel + 1, H, R =>
    match lead2 R with
    | none => ⟨H, R, false⟩
    | some ((_, j), a) =>
      if j = 0 then ⟨H, R, false⟩ else
      match liF P a [η] with
      | none => ⟨H, R, true⟩
      | some (h, ds) =>
        let Hn := tadd [((0, j), h)] [((0, j + 1), feC (ds.getD 0 0 / (j + 1 : ℚ)))]
        red1 P η fuel (tadd H Hn) (tsub R (tder P (feC 0) η Hn))

/-- The even certificate `(Q, A, L)`: `n/d = Q′ + A/L`. -/
def ev1Cert (a0 : RF) : CPoly ℚ × CPoly ℚ × CPoly ℚ :=
  let qr := divMod a0.1 (trim a0.2)
  (pinteg qr.1, qr.2, trim a0.2)

/-- The even certificate checked: `n/d = Q′ + A/L`, `L` squarefree, `A ≠ 0` proper. -/
def ev1Chk (n d : CPoly ℚ) (c : CPoly ℚ × CPoly ℚ × CPoly ℚ) : Bool :=
  let (Q, A, Lq) := c
  !isZero d && !isZero Lq &&
    beq (mul n Lq) (mul (add (mul (deriv Q) Lq) A) d) && squarefreeCheck Lq &&
    decide ((trim A).length < (trim Lq).length) && !isZero A

/-- The odd part of `θ′ = d′`: `b′ + (p′/(2p)) b = η₁`, `H = p′/(2p)` reduced. -/
def hHalf (P : CPoly ℚ) : RF := rfN (deriv P, smul 2 P)

/-- **The checks of the answer *not elementary*** (right-nested). -/
def p1Core (d : D1) (e Hx : UE) (R1 : List (ℕ × FE)) (j0 : ℕ) : Bool :=
  let yN := UE.root 2 d.a
  let tN := UE.atan d.u
  let H := hHalf d.P
  let fl := AX.fList e 2
  let c := lgetN R1 j0
  e.nodes.all (fun m ↦ decide (m = yN ∨ m = tN)) &&
  (decide (polyOf d.a = some d.P) && (squarefreeCheck d.P && (decide (1 < (trim d.P).length) &&
  (decide (tN ∈ e.nodes) && (decide (yN ∈ e.nodes) &&
  (tpChkG fl e (.mul (rfUE d.η.2) yN) tN (.cst 0) &&
  (!isZero d.η.2.1 && (!isZero d.η.2.2 &&
  (beq (mul H.1 (smul 2 d.P)) (mul H.2 (deriv d.P)) && (!isZero H.1 && (!isZero H.2 &&
  (Tower.Tower2Spec.coprimeCheck H.1 H.2 && (muCheck (simplePart H.2) (residuePolyW H.1 H.2) (muOf H) &&
  ((rdeRationalW (muOf H) H.1 H.2 d.η.2.1 d.η.2.2).isNone &&
  (tpChk fl e Hx (lUE yN tN R1) &&
  ((R1.map (·.1)).Nodup && (decide (j0 ∈ R1.map (·.1)) && (decide (0 < j0) &&
  ((R1.map (·.1)).all (fun k ↦ decide (k ≤ j0)) &&
  (ev1Chk c.1.1 c.1.2 (ev1Cert c.1) ||
    odChk true c.2.1 c.2.2 d.P d.η.2.2 (odCert c.2 d.P d.η.2.2 true)))))))))))))))))))))

set_option maxHeartbeats 3200000 in
/-- **The answer *not elementary* is correct**, by `TXC.p1_not_elem`. -/
theorem p1Core_spec (d : D1) (e Hx : UE) (R1 : List (ℕ × FE)) (j0 : ℕ)
    (h : p1Core d e Hx R1 j0 = true)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) :
    ¬HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold p1Core at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    Bool.or_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨hnodes, hPa, hPsq, hPlen, hmemT, hmemY, hchkO, hAn0, hAd0, hHid, hHn0, hHd0, hHcop,
    hμ, hnone, hchkR, hnd, hj0m, hj0, hle, hcert⟩ := h
  set y := ρ (UE.root 2 d.a) with hydef
  set θ := ρ (UE.atan d.u) with hθdef
  have hnzE : ∀ q : CPoly ℚ, isZero q = false → aeval x (toPoly q) ≠ 0 :=
    fun q hq ↦ Curves.MT.Front.P_ne_zero hC x hx q hq
  have hnzQ : ∀ q : CPoly ℚ, toPoly q ≠ 0 → isZero q = false := fun q hq ↦ by
    rcases h0 : isZero q
    · rfl
    · exact absurd ((isZero_iff q).mp h0) hq
  have hnz0 : ∀ q : CPoly ℚ, isZero q = false → toPoly q ≠ 0 := fun q hq h0 ↦ by
    rw [(isZero_iff q).mpr h0] at hq
    cases hq
  have hdeg0 : ∀ m : CPoly ℚ, 1 < (trim m).length → 0 < (toPoly m).natDegree := fun m hm ↦ by
    have htr : trim m ≠ [] := fun h0 ↦ by rw [h0] at hm; simp at hm
    have hL := length_trim htr
    omega
  have hsqP := squarefreeCheck_sound hPsq
  have hy : y ^ 2 = aeval x (toPoly d.P) := (hR.1 2 d.a hmemY).trans (polyOf_val x ρ d.a d.P hPa)
  have hP0 : aeval x (toPoly d.P) ≠ 0 := hnzE d.P (hnzQ d.P hsqP.ne_zero)
  have hy0 : y ≠ 0 := fun h0 ↦ hP0 (by rw [← hy, h0]; ring)
  -- `θ′ = q⁻¹ η₁ y`
  obtain ⟨q, hq⟩ := tpChkG_val x ρ _ e _ _ _ hR hx (AX.fList_ok x ρ e hR hx 2) hchkO
  simp only [UE.val, val_rfUE, Rat.cast_zero, add_zero] at hq
  rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul] at hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, zero_mul] at hq
    exact mul_ne_zero (div_ne_zero (hnzE _ hAn0) (hnzE _ hAd0)) hy0 hq
  have hθ : θ′ = ((q⁻¹ : ℚ) : E) * (aeval x (toPoly d.η.2.1) / aeval x (toPoly d.η.2.2)) * y := by
    have hq' : (q : E) ≠ 0 := Rat.cast_ne_zero.mpr hq0
    rw [← hθdef, ← hydef] at hq
    calc θ′ = ((q : E))⁻¹ * ((q : E) * θ′) := by rw [← mul_assoc, inv_mul_cancel₀ hq', one_mul]
      _ = _ := by rw [← hq, Rat.cast_inv]; ring
  have hgen : ∀ z : E, z ∈ adjoin Kc ({x, y, θ} : Set E) := fun z ↦ by
    refine adjoin_le_iff.mpr ?_ (hG z)
    rintro w (rfl | ⟨m, hm, rfl⟩)
    · exact subset_adjoin Kc _ (by simp)
    · rcases hnodes m hm with rfl | rfl
      · exact subset_adjoin Kc _ (by simp [hydef])
      · exact subset_adjoin Kc _ (by simp [hθdef])
  have hH : toPoly (hHalf d.P).1 * (C 2 * toPoly d.P) =
      toPoly (hHalf d.P).2 * derivative (toPoly d.P) := by
    have h1 := (beq_iff _ _).mp hHid
    simp only [toPoly_mul, toPoly_smul, toPoly_deriv] at h1
    exact h1
  -- the integrand and the remainder
  obtain ⟨q', hq'⟩ := tpChk_val x ρ _ e _ _ hR hx (AX.fList_ok x ρ e hR hx 2) hchkR
  set S := (R1.map (·.1)).toFinset with hSdef
  set c0 : ℕ → E := fun k ↦ UE.val x ρ (rfUE (lgetN R1 k).1) with hc0def
  set c1 : ℕ → E := fun k ↦ UE.val x ρ (rfUE (lgetN R1 k).2) with hc1def
  have hval : UE.val x ρ (lUE (UE.root 2 d.a) (UE.atan d.u) R1) =
      ∑ k ∈ S, (c0 k + c1 k * y) * θ ^ k := by
    rw [val_lUE, sum_keysN (fun k cf ↦ UE.val x ρ (feUE (.root 2 d.a) cf) *
      UE.val x ρ (.atan d.u) ^ k) R1 hnd]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [val_feUE]
    rfl
  have hc : ∀ k ∈ S, c0 k ∈ adjoin Kc ({x} : Set E) ∧ c1 k ∈ adjoin Kc ({x} : Set E) :=
    fun k _ ↦ by
      simp only [hc0def, hc1def, val_rfUE]
      exact ⟨div_mem (aeval_mem_adj x _) (aeval_mem_adj x _),
        div_mem (aeval_mem_adj x _) (aeval_mem_adj x _)⟩
  have hc0v : c0 j0 = aeval x (toPoly (lgetN R1 j0).1.1) / aeval x (toPoly (lgetN R1 j0).1.2) := by
    simp only [hc0def, val_rfUE]
  have hc1v : c1 j0 = aeval x (toPoly (lgetN R1 j0).2.1) / aeval x (toPoly (lgetN R1 j0).2.2) := by
    simp only [hc1def, val_rfUE]
  have hcert' : (∃ Q A Lq : ℚ[X],
        c0 j0 = aeval x (derivative Q) + aeval x A / aeval x Lq ∧
        Squarefree Lq ∧ A.degree < Lq.degree ∧ A ≠ 0) ∨
      (∃ N m M1 : ℚ[X], c1 j0 * aeval x (toPoly d.P) = aeval x N / aeval x (m * M1) ∧
        0 < m.natDegree ∧ Squarefree m ∧ IsCoprime m M1 ∧ IsCoprime m N ∧
        IsCoprime m (toPoly d.P) ∧ M1 ≠ 0 ∧ IsCoprime m (toPoly d.η.2.2)) := by
    rcases hcert with hev | hod
    · left
      generalize ev1Cert (lgetN R1 j0).1 = ec at hev
      obtain ⟨Q, A, Lq⟩ := ec
      simp only [ev1Chk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hev
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hev
      have h3' := (beq_iff _ _).mp h3
      simp only [toPoly_mul, toPoly_add, toPoly_deriv] at h3'
      refine ⟨toPoly Q, toPoly A, toPoly Lq, ?_, squarefreeCheck_sound h4,
        degree_lt_of_trim_length_lt h5, hnz0 A h6⟩
      rw [hc0v]
      have hd0 := hnzE _ h1
      have hL0 := hnzE _ h2
      have h3a := congrArg (aeval x) h3'
      simp only [map_mul, map_add] at h3a
      field_simp
      linear_combination h3a
    · right
      generalize odCert (lgetN R1 j0).2 d.P d.η.2.2 true = oc at hod
      obtain ⟨N, m, M1⟩ := oc
      simp only [odChk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        Bool.or_eq_true] at hod
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hod
      have h2' := (beq_iff _ _).mp h2
      simp only [toPoly_mul] at h2'
      refine ⟨toPoly N, toPoly m, toPoly M1, ?_, hdeg0 m h3, squarefreeCheck_sound h4,
        Tower.coprimeCheck_sound h5, Tower.coprimeCheck_sound h6, Tower.coprimeCheck_sound h7,
        hnz0 M1 h8, ?_⟩
      · rw [hc1v]
        have hd0 := hnzE _ h1
        have hm0 : aeval x (toPoly m) ≠ 0 :=
          hnzE _ (hnzQ m (squarefreeCheck_sound h4).ne_zero)
        have hM0 := hnzE _ h8
        have h2a := congrArg (aeval x) h2'
        simp only [map_mul] at h2a
        rw [map_mul]
        field_simp
        linear_combination h2a
      · rcases h9 with h9 | h9
        · cases h9
        · exact Tower.coprimeCheck_sound h9
  intro hEl
  refine TXC.p1_not_elem hC x y θ hx d.P hPsq hPlen hy d.η.2.1 d.η.2.2 (hnz0 _ hAd0) q⁻¹
    (inv_ne_zero hq0) hθ (hHalf d.P).1 (hHalf d.P).2 (muOf (hHalf d.P)) hH (hnz0 _ hHn0)
    (hnz0 _ hHd0) (Tower.coprimeCheck_sound hHcop) hμ hnone hgen S c0 c1 hc
    j0 (List.mem_toFinset.mpr hj0m) (fun k hk ↦ hle k (List.mem_toFinset.mp hk)) hj0 hcert' ?_
  rw [← hval]
  have := hEl.sub (hasElementaryIntegral_of_deriv ((q' : E) * UE.val x ρ Hx))
  rwa [hq', add_sub_cancel_left] at this

/-- **One odd arctangent over the curve**: the reduction; not stuck, the remainder in `F` decided by
`D₀`; stuck, the leading coefficient refuted. -/
def p1D (D0 : UE → Option Bool) (e : UE) : Option Bool := do
  let d ← find1 e
  let yN := UE.root 2 d.a
  let tN := UE.atan d.u
  let R0 ← tev d.P yN (.cst 0) tN e
  let r := red1 d.P d.η 40 [] R0
  let Hx := tUE yN (.cst 0) tN r.H
  if r.stuck then
    match lead2 r.R with
    | some ((_, j0), _) =>
      let R1 := r.R.map fun t ↦ (t.1.2, t.2)
      if (r.R.all fun t ↦ t.1.1 == 0) && p1Core d e Hx R1 j0 then some false else none
    | none => none
  else if !(r.R.all fun t ↦ t.1 == (0, 0)) then none
  else
    let g := feUE yN (tget r.R (0, 0))
    if tpChk (AX.fList e 2) e Hx g && zOK g (tpR e g) then D0 g else none

lemma p1D_ok (D0 : UE → Option Bool) (hD0 : UOK D0) : UOK (p1D D0) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold p1D at h
  obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨R0, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  · split at h
    · split_ifs at h with h4
      obtain rfl := (Option.some.inj h).symm
      simp only [Bool.false_eq_true, false_iff]
      simp only [Bool.and_eq_true] at h4
      exact p1Core_spec d e _ _ _ h4.2 hC x ρ hx hR hG
    · cases h
  · simp only [Bool.and_eq_true] at h3
    exact tpRem_ok D0 hD0 e _ _ ans h3.1 h3.2 h hC hconst x ρ hx hR hG

end P1

/-- **One arcsine of a polynomial over the curve of its radical** (`acos(x²)²/(x + 1)`), with
`uDecideS` for the remainder: **correct for every search**. -/
theorem asnP1S_spec (search : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : P1.p1D (fun g ↦ uDecideS (search g) g) e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  P1.p1D_ok _ (fun g ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uDecideS_spec (search g) g ans h hC hconst x ρ hx hR hG) e ans h _ _ hC hconst x ρ hx hR hG

/-- **When to try `P1.p1D`** (the tool's choice): one arctangent and one square root of a
squarefree polynomial of degree at least `3`, and nothing else. -/
def asnP1Gate (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  decide (ns.length = 2) && (ns.any fun n ↦ match n with
    | .atan _ => true
    | _ => false) &&
  ns.any fun n ↦ match n with
    | .root 2 a => match polyOf a with
      | some P => decide (3 ≤ TP.pdeg P)
      | none => false
    | _ => false

end Uni
