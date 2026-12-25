import RischTragerBronstein.Mixed.UnifiedHermiteP

/-!
# Hermite steps: the proposal with the size gate after the cancellation

`HP.hpProp` (a89) refuses a denominator of the coefficient `e₁` of more than 12 coefficients
before the common factors are cancelled. `SE.split` writes `1/(2θ (T − 2)⁵)` as
`θ/(4 (T − 2)¹⁰ A)` (the inverse of `u₀ + u₁ θ` is `(u₀ − u₁ θ)/(u₀² − u₁² A)`), of degree 13 for the
quintuple E vector `(θ/(eˣ − 2)⁴)′`: no proposal, and the later routes (`powL`) ran for more than
40 s. `hpProp2`: the same proposal with the gate on the denominator after `cancelLin`, `cancelA`
(at most 12 coefficients; at most 24 before). Untrusted.

The link `e = (N₀/D₀) √a` of `hermP` is a zero test in the normal forms of the nodes (`zeroNF`);
with `√a` in a denominator it fails (the quintuple E vector), and with several poles it costs most
of the check (`√(e³ˣ − eˣ + x²)/((eˣ − 2)⁵(eˣ + 1))`: 3.4 s of 3.5 s in the interpreter). Here `e` is
**read exactly** as `N/(Aʲ ∏ Dᵢ) · θᵇ` (`rdE`: sums with the same denominator, or with
denominators known nonzero (`ob`), products, inverses: `θ⁻¹ = θ/A`; **`rdE_val`**), and the link
is the polynomial identity `N D₀ = N₀ Aʲ ∏ Dᵢ` with the factors `Dᵢ` nonzero by `facsOK`
(`T − c`, polynomials in `x`) and `A = θ² ≠ 0` unless `θ = 0`, when both sides vanish
(`hermP3`, **`hermP3_ok`**). `uDecideHP2 b`: `hermP3 (relDHQ b)` on `hpProp2`, else `hermP`;
**`uDecideHP2_spec`**.
-/

set_option linter.unusedSectionVars false

open Polynomial Differential IntermediateField

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

namespace HP

open TW HM

/-- (a238) **The quotient of `P` by `T − c`** by Horner's rule: the list
`(tpDivMod P [−c, 1]).1` (one coefficient per degree below the degree of `P`, each in the normal
form of `QF.mk'`), in `deg P` additions. `tpDivMod` adds a monomial to the whole quotient and to
the whole remainder at every step, each addition of a zero through the gcd of `QF.mk'`: on a
numerator of degree `d` that is `d²` gcds for `d` coefficients (21 % of the run on
`√(e³ˣ − eˣ + x²)/((eˣ − 2)⁵(eˣ + 1))`). Untrusted, as `tpDivMod`. -/
def tpDivLin (P : TP) (c : ℚ) : TP :=
  let a := tpTrim P
  if a.length < 2 then [] else
  let one := (QF.ofPoly [1]).inv
  let cq := QF.ofPoly [c]
  -- `go j q acc`: `acc` the coefficients of degrees `≥ j` of the quotient, `q` the last one
  let rec go : ℕ → QF → TP → TP
    | 0, _, acc => acc
    | j + 1, q, acc =>
      let q' := QF.add QF.zero (QF.mul (QF.add (tget a (j + 1)) (QF.mul q cq)) one)
      go j q' (q' :: acc)
  let top := QF.add QF.zero (QF.mul (tget a (a.length - 1)) one)
  go (a.length - 2) top [top]

/-- `T − c` divided out of `N` and `D` while both vanish at `c` (at most `fuel` times).
(a238) The quotients by `tpDivLin`. -/
def cancelLinGo (c : ℚ) : ℕ → TP × TP → TP × TP
  | 0, nd => nd
  | fuel + 1, nd =>
    if !(tpTrim nd.1).isEmpty && (tpEval nd.1 c).isZ && (tpEval nd.2 c).isZ then
      cancelLinGo c fuel (tpDivLin nd.1 c, tpDivLin nd.2 c)
    else nd

/-- `HM.cancelLin` with the candidates without repetition and a stop at the first failure (the
same result: `HM.cancelLin` tests every candidate as often as `D` has coefficients). -/
def cancelLin2 (cs : List ℚ) (N D : TP) : TP × TP :=
  cs.dedup.foldl (fun (nd : TP × TP) c ↦ cancelLinGo c (nd.2.length + 1) nd) (N, D)

/-- `HM.stepsS` with `cancelLin2`. -/
def stepsS2 (A DA : TP) (η : QF) : ℕ → TP → TP → List (QF × ℚ × ℕ × TP × TP) →
    Option (List (QF × ℚ × ℕ × TP × TP))
  | 0, _, _, _ => none
  | fuel + 1, N, D, acc =>
    if (tpTrim N).isEmpty then (if acc.isEmpty then none else some acc) else
    match multPole A N D with
    | none => if acc.isEmpty then none else some acc
    | some (c, m, L) =>
      if η.isZ then none else
      let b := QF.mul (QF.neg L) (QF.mul (QF.ofPoly [((m - 1 : ℕ) : ℚ) * c]) η).inv
      let P := tpAdd (tpMul (tpAdd (tpScale (QF.mul (QF.ofPoly [2]) (qfDer b)) A)
          (tpScale b DA)) [QF.ofPoly [-c], QF.ofPoly [1]])
        (tpScale (QF.neg (QF.mul (QF.ofPoly [2 * ((m - 1 : ℕ) : ℚ)]) (QF.mul b η)))
          (tpMul [QF.zero, QF.ofPoly [1]] A))
      let W := tpMul (tpScale (QF.ofPoly [2]) A) (linPow c m)
      let r := cancelLin2 [c] (tpAdd (tpMul N W) (tpScale (QF.ofPoly [-1]) (tpMul P D)))
        (tpMul D W)
      let r := cancelA A r.1 r.2
      let r := monicND r.1 r.2
      stepsS2 A DA η fuel r.1 r.2 ((b, c, m - 1, r.1, r.2) :: acc)

/-- **The proposal** (untrusted): `hpProp` with the size gate after the cancellation. -/
def hpProp2 (e : UE) : Option (UE × UE × BP × BP × List Fac × List HSt × List ℚ) :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] =>
    let r := UE.root 2 aU
    match toEEt aU, toSEr r e, toEEr r e with
    | some ae, some se, some ey =>
      match (EE.add ae ey).nodesOf with
      | [.exp g] => do
        let tU ← e.nodes.find? fun s ↦ match s with
          | .exp _ => true
          | _ => false
        let T := EE.exp g
        let e01 := se.split ae
        if e01.1 ≠ EE.cst 0 then none
        let nd ← eeToT T e01.2
        let D0 := tpTrim nd.2
        if D0.length > 24 then none
        if !(dblGate D0) then none
        let ad ← eeToT T ae
        let gd ← eeToT T g
        let ad2 := tpTrim ad.2
        if ad2.length ≠ 1 then none
        let A := tpScale (tget ad2 0).inv (tpTrim ad.1)
        let g1 := tpTrim gd.1
        let g2 := tpTrim gd.2
        if g1.length > 1 ∨ g2.length ≠ 1 then none
        if A.length > 12 then none
        let η := qfDer (QF.mul (tget g1 0) (tget g2 0).inv)
        let DA := tpAdd (A.map qfDer) (tpMul [QF.zero, η] (tpDeriv A))
        let cs := (rootCands D0).dedup
        let r0 := cancelLin2 cs (tpTrim nd.1) D0
        let r0 := cancelA A r0.1 r0.2
        let r0 := monicND r0.1 r0.2
        if (tpTrim r0.2).length > 12 then none
        let acc ← stepsS2 A DA η 6 r0.1 r0.2 []
        let d0 := ndToB r0.1 r0.2
        let sts := acc.reverse.map fun (st : QF × ℚ × ℕ × TP × TP) ↦
          let d := ndToB st.2.2.2.1 st.2.2.2.2
          ({ U := [st.1.num], V := bsc st.1.den (linPowB st.2.1 st.2.2.1),
             vf := Fac.px st.1.den :: List.replicate st.2.2.1 (Fac.lin st.2.1),
             N := d.1, D := d.2.1, df := Fac.px d.2.2.1 :: facOf cs d.2.2.2 } : HSt)
        pure (tU, r, d0.1, d0.2.1, Fac.px d0.2.2.1 :: facOf cs d0.2.2.2, sts, cs)
      | _ => none
    | _, _, _ => none
  | _ => none

end HP

namespace HP

/-! ### The exact reading of `e` -/

/-- The product of a list of polynomials. -/
def bprod (fs : List BP) : BP := fs.foldr bmul [[1]]

/-- `Aʲ`. -/
def bpow (A : BP) : ℕ → BP
  | 0 => [[1]]
  | j + 1 => bmul A (bpow A j)

/-- A reading `N/(Aʲ ∏ Ds) · θᵇ`, with the polynomials `ob` that must not vanish. -/
structure Rd where
  N : BP
  Ds : List BP
  j : ℕ
  b : Bool
  ob : List BP

/-- **The exact reading** of an expression in `x`, the node `t` and the root `r` (`r² = A`). -/
def rdE (t r : UE) (A : BP) : UE → Option Rd
  | .x => some ⟨[[0, 1]], [], 0, false, []⟩
  | .cst q => some ⟨[[q]], [], 0, false, []⟩
  | .neg a => (rdE t r A a).map fun p ↦ ⟨bneg p.N, p.Ds, p.j, p.b, p.ob⟩
  | .mul a b => do
    let p ← rdE t r A a
    let q ← rdE t r A b
    pure ⟨if p.b && q.b then bmul A (bmul p.N q.N) else bmul p.N q.N, p.Ds ++ q.Ds, p.j + q.j,
      xor p.b q.b, p.ob ++ q.ob⟩
  | .inv a => do
    let p ← rdE t r A a
    pure ⟨bmul (bpow A p.j) (bprod p.Ds), [p.N], if p.b then 1 else 0, p.b, p.ob⟩
  | .add a b => do
    let p ← rdE t r A a
    let q ← rdE t r A b
    if p.b != q.b then none
    else if p.Ds == q.Ds && p.j == q.j then pure ⟨badd p.N q.N, p.Ds, p.j, p.b, p.ob ++ q.ob⟩
    else if p.j == 0 && q.j == 0 then
      pure ⟨badd (bmul p.N (bprod q.Ds)) (bmul q.N (bprod p.Ds)), p.Ds ++ q.Ds, 0, p.b,
        p.ob ++ q.ob ++ p.Ds ++ q.Ds⟩
    else none
  | u => if u = t then some ⟨[[], [1]], [], 0, false, []⟩
    else if u = r then some ⟨[[1]], [], 0, true, []⟩
    else none

section Read

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma bev_one (T : E) : bev x T [[1]] = 1 := by simp [bev, P_cons, P_nil]

lemma bev_bprod (T : E) : ∀ fs : List BP, bev x T (bprod fs) = (fs.map (bev x T)).prod
  | [] => by simp [bprod, bev_one]
  | f :: fs => by
    have := bev_bprod T fs
    simp only [bprod, List.foldr_cons, List.map_cons, List.prod_cons] at this ⊢
    rw [bev_mul, this]

lemma bev_bpow (T : E) (A : BP) : ∀ j : ℕ, bev x T (bpow A j) = bev x T A ^ j
  | 0 => by simp [bpow, bev_one]
  | j + 1 => by rw [bpow, bev_mul, bev_bpow T A j, pow_succ, mul_comm]

lemma prod_ne_zero_of (T : E) : ∀ fs : List BP, (∀ p ∈ fs, bev x T p ≠ 0) →
    (fs.map (bev x T)).prod ≠ 0
  | [], _ => by simp
  | f :: fs, h => by
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (h f (by simp)) (prod_ne_zero_of T fs fun p hp ↦ h p (by simp [hp]))

/-- **The value of the reading.** -/
lemma rdE_val (t r : UE) (A : BP)
    (hθ : UE.val x ρ r * UE.val x ρ r = bev x (UE.val x ρ t) A) :
    ∀ (e : UE) (R : Rd), rdE t r A e = some R →
      (∀ p ∈ R.ob, bev x (UE.val x ρ t) p ≠ 0) →
      UE.val x ρ e = bev x (UE.val x ρ t) R.N *
        (bev x (UE.val x ρ t) A ^ R.j * (R.Ds.map (bev x (UE.val x ρ t))).prod)⁻¹ *
        (if R.b then UE.val x ρ r else 1)
  | .x, R, h, _ => by
    simp only [rdE, Option.some.injEq] at h; subst h
    simp [bev, UE.val, P_cons, P_nil]
  | .cst q, R, h, _ => by
    simp only [rdE, Option.some.injEq] at h; subst h
    simp [bev, UE.val, P_cons, P_nil]
  | .neg a, R, h, hob => by
    simp only [rdE] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, rdE_val t r A hθ a p hp hob, bev_neg]
    ring
  | .mul a b, R, h, hob => by
    simp only [rdE] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [List.mem_append] at hob
    rw [UE.val, rdE_val t r A hθ a p hp fun z hz ↦ hob z (Or.inl hz),
      rdE_val t r A hθ b q hq fun z hz ↦ hob z (Or.inr hz)]
    simp only [List.map_append, List.prod_append, pow_add]
    rcases p.b <;> rcases q.b <;> simp only [Bool.and_false, Bool.and_true, Bool.xor_false,
      Bool.xor_true, Bool.not_false, Bool.not_true, if_true, if_false, bev_mul,
      Bool.false_eq_true]
    · ring
    · ring
    · ring
    · rw [← hθ]; ring
  | .inv a, R, h, hob => by
    simp only [rdE] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, rdE_val t r A hθ a p hp hob]
    simp only [bev_mul, bev_bprod, bev_bpow, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    set X := bev x (UE.val x ρ t) A ^ p.j * (p.Ds.map (bev x (UE.val x ρ t))).prod
    set N := bev x (UE.val x ρ t) p.N
    set θ := UE.val x ρ r
    rcases p.b
    · simp only [Bool.false_eq_true, if_false, pow_zero, one_mul, mul_one]
      rw [mul_inv, inv_inv]; ring
    · simp only [if_true, pow_one]
      rw [← hθ]
      by_cases h0 : θ = 0
      · simp [h0]
      by_cases hN : N = 0
      · simp [hN]
      by_cases hX : X = 0
      · simp [hX]
      field_simp
  | .add a b, R, h, hob => by
    simp only [rdE] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hb hd hj
    · obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true, beq_iff_eq] at hd
      simp only [List.mem_append] at hob
      have hbq : p.b = q.b := by simpa using hb
      rw [UE.val, rdE_val t r A hθ a p hp fun z hz ↦ hob z (Or.inl hz),
        rdE_val t r A hθ b q hq fun z hz ↦ hob z (Or.inr hz), bev_add, hd.1, hd.2, hbq]
      ring
    · obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true, beq_iff_eq] at hj
      simp only [List.mem_append] at hob
      have hbq : p.b = q.b := by simpa using hb
      have hp0 := prod_ne_zero_of x (UE.val x ρ t) p.Ds fun z hz ↦ hob z (Or.inl (Or.inr hz))
      have hq0 := prod_ne_zero_of x (UE.val x ρ t) q.Ds fun z hz ↦ hob z (Or.inr hz)
      rw [UE.val, rdE_val t r A hθ a p hp fun z hz ↦ hob z (Or.inl (Or.inl (Or.inl hz))),
        rdE_val t r A hθ b q hq fun z hz ↦ hob z (Or.inl (Or.inl (Or.inr hz))), hj.1, hj.2,
        hbq]
      simp only [bev_add, bev_mul, bev_bprod, pow_zero, one_mul, List.map_append,
        List.prod_append]
      field_simp
  | .root n a, R, h, _ => by
    simp only [rdE] at h
    split_ifs at h with ht hr
    · obtain rfl := Option.some.inj h
      rw [← ht]; simp [bev, P_cons, P_nil]
    · obtain rfl := Option.some.inj h
      rw [← hr]; simp [bev, P_cons, P_nil]
  | .exp a, R, h, _ => by
    simp only [rdE] at h
    split_ifs at h with ht hr
    · obtain rfl := Option.some.inj h
      rw [← ht]; simp [bev, P_cons, P_nil]
    · obtain rfl := Option.some.inj h
      rw [← hr]; simp [bev, P_cons, P_nil]
  | .log a, R, h, _ => by
    simp only [rdE] at h
    split_ifs at h with ht hr
    · obtain rfl := Option.some.inj h
      rw [← ht]; simp [bev, P_cons, P_nil]
    · obtain rfl := Option.some.inj h
      rw [← hr]; simp [bev, P_cons, P_nil]
  | .atan a, R, h, _ => by
    simp only [rdE] at h
    split_ifs at h with ht hr
    · obtain rfl := Option.some.inj h
      rw [← ht]; simp [bev, P_cons, P_nil]
    · obtain rfl := Option.some.inj h
      rw [← hr]; simp [bev, P_cons, P_nil]

end Read

/-! ### The radicand as a factor of the denominators -/

/-- `Fac.ok`, and a factor equal to the radicand `A` passes at once: `A = θ² ≠ 0` unless
`θ = 0`, when every term `(N/D) θ` vanishes. -/
def Fac.ok3 (e t : UE) (η : CPoly ℚ) (A : BP) : Fac → Bool
  | .gen p => bzero (badd p (bneg A)) || Fac.ok e t η (.gen p)
  | f => Fac.ok e t η f

def facsOK3 (e t : UE) (η : CPoly ℚ) (A : BP) (fs : List Fac) (D : BP) : Bool :=
  fs.all (Fac.ok3 e t η A) && bzero (badd D (bneg (prodF fs)))

section Fac3

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma fac_ne3 (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (e t : UE)
    (hR : Realizes x ρ e) (η : CPoly ℚ) (hT : (UE.val x ρ t)′ = P x η * UE.val x ρ t)
    (A : BP) (θ : E) (hθ : θ * θ = bev x (UE.val x ρ t) A) (hθ0 : θ ≠ 0)
    (f : Fac) (hf : f.ok3 e t η A = true) : bev x (UE.val x ρ t) f.bp ≠ 0 := by
  cases f with
  | gen p =>
    simp only [Fac.ok3, Bool.or_eq_true] at hf
    rcases hf with hf | hf
    · simp only [Fac.bp]
      rw [bev_eq_of_zero x _ p A hf, ← hθ]
      exact mul_ne_zero hθ0 hθ0
    · exact fac_ne hC x ρ hx e t hR η hT _ hf
  | px p => exact fac_ne hC x ρ hx e t hR η hT _ hf
  | lin c => exact fac_ne hC x ρ hx e t hR η hT _ hf

lemma prodF_ne3 (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (e t : UE)
    (hR : Realizes x ρ e) (η : CPoly ℚ) (hT : (UE.val x ρ t)′ = P x η * UE.val x ρ t)
    (A : BP) (θ : E) (hθ : θ * θ = bev x (UE.val x ρ t) A) (hθ0 : θ ≠ 0) :
    ∀ fs : List Fac, fs.all (Fac.ok3 e t η A) = true → bev x (UE.val x ρ t) (prodF fs) ≠ 0
  | [], _ => by simp [prodF, bev, P_cons, P_nil]
  | f :: fs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [prodF, List.foldr_cons, bev_mul]
    exact mul_ne_zero (fac_ne3 hC x ρ hx e t hR η hT A θ hθ hθ0 f h.1)
      (prodF_ne3 hC x ρ hx e t hR η hT A θ hθ hθ0 fs h.2)

lemma facsOK3_ne (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (e t : UE)
    (hR : Realizes x ρ e) (η : CPoly ℚ) (hT : (UE.val x ρ t)′ = P x η * UE.val x ρ t)
    (A : BP) (θ : E) (hθ : θ * θ = bev x (UE.val x ρ t) A) (hθ0 : θ ≠ 0)
    (fs : List Fac) (D : BP) (h : facsOK3 e t η A fs D = true) : bev x (UE.val x ρ t) D ≠ 0 := by
  simp only [facsOK3, Bool.and_eq_true] at h
  rw [bev_eq_of_zero _ _ D _ h.2]
  exact prodF_ne3 hC x ρ hx e t hR η hT A θ hθ hθ0 fs h.1

end Fac3

/-- **The chain of steps** with the factors of `facsOK3`. -/
def chainP3 (D : UE → Option Bool) (e t r : UE) (A : BP) (η : CPoly ℚ) :
    BP → BP → List HSt → Option Bool
  | Np, Dp, [] =>
    if bzero Np then some true
    else if e.nodes.all (fun n ↦ decide (n ∈ (mkE t r Np Dp).nodes)) then D (mkE t r Np Dp)
    else none
  | Np, Dp, s :: rest =>
    if idOK A η Np Dp s && facsOK3 e t η A s.vf s.V && facsOK3 e t η A s.df s.D then
      chainP3 D e t r A η s.N s.D rest
    else none

section Chain3

variable {K F : Type} [Field K] [Field F] [Algebra K F] [Differential K] [Differential F]
  [DifferentialAlgebra K F] [CharZero K] [CharZero F]

set_option maxHeartbeats 1600000 in
-- the induction
/-- **The chain is correct**; the denominators nonzero when `θ ≠ 0` only. -/
theorem chainP3_spec (D : UE → Option Bool) (hD : UOK D) (hC : ∀ c : K, c′ = 0)
    (hconst : ∀ z : F, z′ = 0 → z ∈ Set.range (algebraMap K F))
    (x : F) (ρ : UE → F) (hx : x′ = 1) (e t r : UE) (hR : Realizes x ρ e) (hG : Gen K x ρ e)
    (ht : t ∈ e.nodes) (hr : r ∈ e.nodes) (A : BP) (η : CPoly ℚ)
    (hθ : UE.val x ρ r * UE.val x ρ r = bev x (UE.val x ρ t) A)
    (hT : (UE.val x ρ t)′ = P x η * UE.val x ρ t) :
    ∀ (L : List HSt) (Np Dp : BP) (ans : Bool),
      (UE.val x ρ r ≠ 0 → bev x (UE.val x ρ t) Dp ≠ 0) →
      chainP3 D e t r A η Np Dp L = some ans →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ (mkE t r Np Dp)))
  | [], Np, Dp, ans, _, h => by
    unfold chainP3 at h
    split_ifs at h with hz hn
    · obtain rfl := Option.some.inj h
      rw [val_mkE, bev_zero x _ Np hz, zero_mul, zero_mul]
      have h0 := hasElementaryIntegral_of_deriv (0 : F)
      rw [map_zero] at h0
      exact ⟨fun _ ↦ h0, fun _ ↦ rfl⟩
    · simp only [List.all_eq_true, decide_eq_true_eq] at hn
      have hsub : ∀ n ∈ (mkE t r Np Dp).nodes, n ∈ e.nodes := fun n hn' ↦ by
        rcases nodes_mkE t r Np Dp n hn' with h' | h'
        · exact nodes_sub e t ht n h'
        · exact nodes_sub e r hr n h'
      have hG' : Gen K x ρ (mkE t r Np Dp) := fun z ↦
        IntermediateField.adjoin.mono K _ _
          (Set.insert_subset_insert (Set.image_mono fun s hs ↦ hn s hs)) (hG z)
      exact hD _ ans h K F hC hconst x ρ hx (RTX.realizes_of_sub x ρ hsub hR) hG'
  | s :: rest, Np, Dp, ans, hDp, h => by
    unfold chainP3 at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hid, hV⟩, hDn⟩ := hc
    have hdn : UE.val x ρ r ≠ 0 → bev x (UE.val x ρ t) s.D ≠ 0 := fun h0 ↦
      facsOK3_ne hC x ρ hx e t hR η hT A _ hθ h0 s.df s.D hDn
    have ih := chainP3_spec D hD hC hconst x ρ hx e t r hR hG ht hr A η hθ hT rest s.N s.D ans
      hdn h
    by_cases h0 : UE.val x ρ r = 0
    · have e1 : UE.val x ρ (mkE t r Np Dp) = UE.val x ρ (mkE t r s.N s.D) := by
        rw [val_mkE, val_mkE, h0, mul_zero, mul_zero]
      rw [e1]; exact ih
    have hv := facsOK3_ne hC x ρ hx e t hR η hT A _ hθ h0 s.vf s.V hV
    have heq : UE.val x ρ (mkE t r Np Dp) =
        (UE.val x ρ (mkE t r s.U s.V))′ + UE.val x ρ (mkE t r s.N s.D) := by
      simp only [val_mkE]
      exact step_val x _ _ hx η hT A hθ Np Dp s hid hv (hDp h0) (hdn h0)
    rw [ih, heq]
    constructor
    · intro he
      exact (hasElementaryIntegral_of_deriv _).add he
    · intro he
      have : UE.val x ρ (mkE t r s.N s.D) =
          ((UE.val x ρ (mkE t r s.U s.V))′ + UE.val x ρ (mkE t r s.N s.D)) -
            (UE.val x ρ (mkE t r s.U s.V))′ := by ring
      rw [this]
      exact he.sub (hasElementaryIntegral_of_deriv _)

end Chain3

/-- **The Hermite steps with the link read exactly**: `hermP` with the identity
`N D₀ = N₀ Aʲ ∏ Dᵢ` of the reading `rdE` in place of the zero test of `e − (N₀/D₀) √a`. -/
def hermP3 (D : UE → Option Bool) (t r : UE) (Np Dp : BP) (d0f : List Fac) (L : List HSt)
    (cs : List ℚ) (e : UE) : Option Bool :=
  match t, r with
  | .exp g, .root 2 aU =>
    match polyOf g, bOf (.exp g) aU with
    | some gp, some A =>
      match rdE (.exp g) (.root 2 aU) A e with
      | some R =>
        if R.b && decide (UE.exp g ∈ e.nodes) && decide (UE.root 2 aU ∈ e.nodes) &&
            facsOK3 e (.exp g) (CPoly.deriv gp) A d0f Dp &&
            R.ob.all (fun p ↦ facsOK e (.exp g) (CPoly.deriv gp) (facOf cs p) p) &&
            R.Ds.all (fun p ↦ facsOK3 e (.exp g) (CPoly.deriv gp) A (facOf cs p) p) &&
            bzero (badd (bmul R.N Dp) (bneg (bmul Np (bmul (bpow A R.j) (bprod R.Ds))))) then
          chainP3 D e (.exp g) (.root 2 aU) A (CPoly.deriv gp) Np Dp L
        else none
      | none => none
    | _, _ => none
  | _, _ => none

set_option maxHeartbeats 1600000 in
-- the facts on the nodes
/-- **`hermP3` is correct** for every correct `D` and every proposal. -/
theorem hermP3_ok (D : UE → Option Bool) (hD : UOK D) (t r : UE) (Np Dp : BP) (d0f : List Fac)
    (L : List HSt) (cs : List ℚ) : UOK (hermP3 D t r Np Dp d0f L cs) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold hermP3 at h
  split at h
  · rename_i g aU
    split at h
    · rename_i gp A hgp hA
      split at h
      · rename_i R hRd
        split_ifs at h with hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
        obtain ⟨⟨⟨⟨⟨⟨hb, ht⟩, hr⟩, hf0⟩, hob⟩, hfs⟩, hz⟩ := hc
        have hT : (UE.val x ρ (.exp g))′ = P x (CPoly.deriv gp) * UE.val x ρ (.exp g) := by
          have h1 := (hR.2.1 g ht).1
          simp only [UE.val] at h1 ⊢
          rw [h1, polyOf_val x ρ g gp hgp, P_deriv x hx]
        have hθ : UE.val x ρ (.root 2 aU) * UE.val x ρ (.root 2 aU) =
            bev x (UE.val x ρ (.exp g)) A := by
          have h1 := hR.1 2 aU hr
          simp only [UE.val] at h1 ⊢
          rw [← pow_two, h1]
          exact val_bOf x ρ (.exp g) aU A hA
        have hDp : UE.val x ρ (.root 2 aU) ≠ 0 → bev x (UE.val x ρ (.exp g)) Dp ≠ 0 :=
          fun h0 ↦ facsOK3_ne hC x ρ hx e (.exp g) hR (CPoly.deriv gp) hT A _ hθ h0 d0f Dp hf0
        have hval := rdE_val x ρ (.exp g) (.root 2 aU) A hθ e R hRd fun p hp ↦
          facsOK_ne hC x ρ hx e (.exp g) hR (CPoly.deriv gp) hT _ p (hob p hp)
        rw [if_pos hb] at hval
        have key := chainP3_spec D hD hC hconst x ρ hx e (.exp g) (.root 2 aU) hR hG ht hr A
          (CPoly.deriv gp) hθ hT L Np Dp ans hDp h
        have hv : UE.val x ρ e = UE.val x ρ (mkE (.exp g) (.root 2 aU) Np Dp) := by
          rw [hval, val_mkE]
          set T := UE.val x ρ (.exp g)
          set θ := UE.val x ρ (.root 2 aU)
          by_cases h0 : θ = 0
          · rw [h0]; ring
          have hA0 : bev x T A ≠ 0 := by rw [← hθ]; exact mul_ne_zero h0 h0
          have hP0 := prod_ne_zero_of x T R.Ds fun p hp ↦
            facsOK3_ne hC x ρ hx e (.exp g) hR (CPoly.deriv gp) hT A θ hθ h0 _ p (hfs p hp)
          have hid := bev_eq_of_zero x T _ _ hz
          simp only [bev_mul, bev_bpow, bev_bprod] at hid
          have hX : bev x T A ^ R.j * (R.Ds.map (bev x T)).prod ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ hA0) hP0
          have hDp0 := hDp h0
          field_simp
          linear_combination hid
        rw [hv]
        exact key
      · cases h
    · cases h
  · cases h

end HP

/-- **Multiple poles by Hermite steps checked as polynomial identities**, with the proposal
`hpProp2` and the link read exactly (`hermP3`), else the link in normal forms (`hermP`). -/
def uDecideHP2 (b e : UE) : Option Bool :=
  (HP.hpProp2 e).bind fun p ↦
    (HP.hermP3 (relDHQ b) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 e).orElse
      fun _ ↦ HP.hermP (relDHQ b) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 e

theorem uDecideHP2_ok (b : UE) : UOK (uDecideHP2 b) := by
  intro e ans h
  obtain ⟨p, -, hp⟩ := Option.bind_eq_some_iff.mp h
  rcases orElse_some_T hp with hp | hp
  · exact HP.hermP3_ok (relDHQ b) (relDHQ_ok b) _ _ _ _ _ _ _ e ans hp
  · exact HP.hermP_ok (relDHQ b) (relDHQ_ok b) _ _ _ _ _ _ e ans hp

/-- **`uDecideHP2` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideHP2_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (b e : UE)
    (ans : Bool) (h : uDecideHP2 b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideHP2_ok b e ans h Kc E hC hconst x ρ hx hR hG

end Uni
