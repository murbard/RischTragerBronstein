import RischTragerBronstein.Mixed.UnifiedAsinTP
import RischTragerBronstein.Mixed.AsinExCore

/-!
# The exponential of an arcsine over a curve of genus 1

`exp(asin(x/3))/√(4 − x²)`: after the reading of the conic of the arcsine on a line `w` (`asnDC`)
and the normalization of the second radical (`RNG.rnRun`, `dzRun`), the integrand is a Laurent
polynomial in `τ = exp(c θ)`, `θ = atan u` with `θ′ ∈ ℚ(w)`, with coefficients in
`F = ℚ(w, y)`, `y² = P(w)`.

* **The reading** (`xev`, untrusted) and **the check** `e ≡ (∑ cⱼ τʲ)/τⁿ` in the normal forms of
  `UnifiedAsinEx` (`tpChkG_val`).
* **Not elementary** (`xpNo`, `xpNo_spec`): for some `j ≠ n` the even or the odd part of the Risch
  equation `b′ + (j − n) η b = cⱼ` has no solution in `ℚ(w)` by the verified solver
  `rdeRationalW` (`EXC.ex_not_elem`).
* **Elementary or not by the remainder** (`xpE`, `xpE_ok`): all the Risch equations solved
  (`rdeRationalW`, untrusted here), `e = (q H)′ + g` checked (`tpChk_val`), `g ∈ F` decided by `D₀`
  in its own field, the nodes put back (`tpRem_ok`).
-/

open Polynomial Differential IntermediateField

namespace Uni

open UE

namespace XP

open TP CPoly

/-! ### Laurent polynomials in `τ` (untrusted) -/

/-- `(k, c)` for `c τᵏ`. -/
abbrev LPol := List (ℤ × FE)

def ladd1 (R : LPol) (k : ℤ) (c : FE) : LPol :=
  if R.any (fun t ↦ t.1 == k) then
    (R.map fun t ↦ if t.1 == k then (t.1, feAdd t.2 c) else t).filter fun t ↦ !feZ t.2
  else if feZ c then R else R ++ [(k, c)]

def ladd (R S : LPol) : LPol := S.foldl (fun acc t ↦ ladd1 acc t.1 t.2) R
def lneg (R : LPol) : LPol := R.map fun t ↦ (t.1, feNeg t.2)
def lmul (P : CPoly ℚ) (R S : LPol) : LPol :=
  R.foldl (fun acc a ↦ S.foldl (fun acc b ↦ ladd1 acc (a.1 + b.1) (feMul P a.2 b.2)) acc) []

/-- The value of an expression as a Laurent polynomial in `τ` over `F`. -/
def xev (P : CPoly ℚ) (yN τN : UE) : UE → Option LPol
  | .x => some [(0, (([0, 1], [1]), rfC 0))]
  | .cst q => some (if q = 0 then [] else [(0, feC q)])
  | .add a b => do
    let r ← xev P yN τN a
    let s ← xev P yN τN b
    pure (ladd r s)
  | .mul a b => do
    let r ← xev P yN τN a
    let s ← xev P yN τN b
    pure (lmul P r s)
  | .neg a => (xev P yN τN a).map lneg
  | .inv a => do
    let r ← xev P yN τN a
    match r with
    | [(k, c)] => do
      let i ← feInv P c
      pure [(-k, i)]
    | _ => none
  | .root n a => if UE.root n a = yN then some [(0, (rfC 0, rfC 1))] else none
  | .exp a => if UE.exp a = τN then some [(1, feC 1)] else none
  | .log _ => none
  | .atan _ => none

/-! ### The argument of the exponential: a rational multiple of the arctangent -/

/-- A rational constant expression. -/
def qOf : UE → Option ℚ
  | .cst q => some q
  | .add a b => do pure ((← qOf a) + (← qOf b))
  | .mul a b => do pure ((← qOf a) * (← qOf b))
  | .neg a => (qOf a).map (- ·)
  | .inv a => (qOf a).map (·⁻¹)
  | _ => none

/-- `g = c · atan u`. -/
def linC (u : UE) : UE → Option ℚ
  | .atan v => if v = u then some 1 else none
  | .add a b => do pure ((← linC u a) + (← linC u b))
  | .mul a b =>
    match qOf a with
    | some q => (linC u b).map (q * ·)
    | none => do pure ((← linC u a) * (← qOf b))
  | .neg a => (linC u a).map (- ·)
  | _ => none

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma qOf_val : ∀ (a : UE) (q : ℚ), qOf a = some q → UE.val x ρ a = (q : E)
  | .cst q', q, h => by
    simp only [qOf, Option.some.injEq] at h
    subst h; rfl
  | .add a b, q, h => by
    simp only [qOf] at h
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨qb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, qOf_val a qa ha, qOf_val b qb hb]; push_cast; ring
  | .mul a b, q, h => by
    simp only [qOf] at h
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨qb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, qOf_val a qa ha, qOf_val b qb hb]; push_cast; ring
  | .neg a, q, h => by
    simp only [qOf] at h
    obtain ⟨qa, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, qOf_val a qa ha]; push_cast; ring
  | .inv a, q, h => by
    simp only [qOf] at h
    obtain ⟨qa, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, qOf_val a qa ha]; push_cast; ring
  | .x, q, h => by simp [qOf] at h
  | .root _ _, q, h => by simp [qOf] at h
  | .exp _, q, h => by simp [qOf] at h
  | .log _, q, h => by simp [qOf] at h
  | .atan _, q, h => by simp [qOf] at h

lemma linC_val (u : UE) : ∀ (g : UE) (c : ℚ), linC u g = some c →
    UE.val x ρ g = (c : E) * ρ (.atan u)
  | .atan v, c, h => by
    simp only [linC] at h
    split_ifs at h with hv
    obtain rfl := Option.some.inj h
    subst hv
    simp [UE.val]
  | .add a b, c, h => by
    simp only [linC] at h
    obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨qb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, linC_val u a qa ha, linC_val u b qb hb]; push_cast; ring
  | .mul a b, c, h => by
    simp only [linC] at h
    split at h
    · next q hq =>
      obtain ⟨qb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [UE.val, qOf_val x ρ a q hq, linC_val u b qb hb]; push_cast; ring
    · obtain ⟨qa, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨qb, hb, h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      rw [UE.val, linC_val u a qa ha, qOf_val x ρ b qb hb]; push_cast; ring
  | .neg a, c, h => by
    simp only [linC] at h
    obtain ⟨qa, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, linC_val u a qa ha]; push_cast; ring
  | .x, c, h => by simp [linC] at h
  | .cst _, c, h => by simp [linC] at h
  | .inv _, c, h => by simp [linC] at h
  | .root _ _, c, h => by simp [linC] at h
  | .exp _, c, h => by simp [linC] at h
  | .log _, c, h => by simp [linC] at h

end Val

/-! ### Polynomials in `τ` with natural exponents, as expressions -/

/-- `∑ c τᵏ`. -/
def lUE (yN τN : UE) (R : List (ℕ × FE)) : UE :=
  R.foldl (fun acc t ↦ .add acc (.mul (feUE yN t.2) (powUE τN t.1))) (.cst 0)

def lgetN (R : List (ℕ × FE)) (k : ℕ) : FE :=
  ((R.find? fun t ↦ t.1 == k).map (·.2)).getD (feC 0)

section Val2

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma val_lUE_aux (yN τN : UE) : ∀ (R : List (ℕ × FE)) (acc : UE),
    UE.val x ρ (R.foldl (fun acc t ↦ .add acc (.mul (feUE yN t.2) (powUE τN t.1))) acc) =
    UE.val x ρ acc + (R.map fun t ↦ UE.val x ρ (feUE yN t.2) * UE.val x ρ τN ^ t.1).sum
  | [], acc => by simp
  | t :: R, acc => by
    rw [List.foldl_cons, val_lUE_aux yN τN R, List.map_cons, List.sum_cons]
    simp only [UE.val, val_powUE]
    ring

lemma val_lUE (yN τN : UE) (R : List (ℕ × FE)) :
    UE.val x ρ (lUE yN τN R) =
      (R.map fun t ↦ UE.val x ρ (feUE yN t.2) * UE.val x ρ τN ^ t.1).sum := by
  rw [lUE, val_lUE_aux]
  simp [UE.val]

end Val2

lemma sum_keysN {M : Type*} [AddCommMonoid M] (g : ℕ → FE → M) :
    ∀ R : List (ℕ × FE), (R.map (·.1)).Nodup →
      (R.map fun t ↦ g t.1 t.2).sum = ∑ k ∈ (R.map (·.1)).toFinset, g k (lgetN R k)
  | [], _ => by simp
  | t :: R, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, List.map_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hnd.1), sum_keysN g R hnd.2]
    have h1 : lgetN (t :: R) t.1 = t.2 := by simp [lgetN]
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≠ t.1 := fun h ↦ hnd.1 (by rw [← h]; simpa using hk)
    have h2 : lgetN (t :: R) k = lgetN R k := by
      simp only [lgetN, List.find?_cons]
      rw [show (t.1 == k) = false from by simpa using Ne.symm hk']
    rw [h2]

lemma lgetN_of_mem : ∀ (R : List (ℕ × FE)), (R.map (·.1)).Nodup → ∀ t ∈ R, lgetN R t.1 = t.2
  | [], _, t, h => by cases h
  | u :: R, hnd, t, ht => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [lgetN]
    · have hne : u.1 ≠ t.1 := fun h ↦ hnd.1 (by rw [h]; exact List.mem_map_of_mem ht)
      have h2 : lgetN (u :: R) t.1 = lgetN R t.1 := by
        simp only [lgetN, List.find?_cons]
        rw [show (u.1 == t.1) = false from by simpa using hne]
      rw [h2, lgetN_of_mem R hnd.2 t ht]

/-! ### The data -/

/-- The nodes `√P`, `atan u`, `exp g` (`g = c atan u`), `θ′ = r_e/s_e`, `η = c θ′ = G_n/G_d`,
`μ` an annihilator of the residues of `η`. -/
structure XD where
  P : CPoly ℚ
  a : UE
  u : UE
  g : UE
  c : ℚ
  re : CPoly ℚ
  se : CPoly ℚ
  Gn : CPoly ℚ
  Gd : CPoly ℚ
  μ : CPoly ℚ

def findX (e : UE) : Option XD := do
  let ns := e.nodes.eraseDups
  if ns.length ≠ 3 then none else
  let a ← ns.findSome? fun n ↦ match n with
    | .root 2 a => some a
    | _ => none
  let u ← ns.findSome? fun n ↦ match n with
    | .atan u => some u
    | _ => none
  let g ← ns.findSome? fun n ↦ match n with
    | .exp g => some g
    | _ => none
  let P ← polyOf a
  let c ← linC u g
  let η ← atanEta P (.root 2 a) u
  if !rfZ η.2 || rfZ η.1 || c = 0 then none else
  let r := rfN η.1
  let G := rfN (smul c r.1, r.2)
  pure ⟨P, a, u, g, c, r.1, r.2, G.1, G.2, findMu (simplePart G.2) (residuePolyW G.1 G.2)⟩

/-- The coefficient of the odd part, `p′/(2p) + k η`, reduced. -/
def hOdd (P Gn Gd : CPoly ℚ) (kq : ℚ) : RF :=
  rfN (add (mul (deriv P) Gd) (mul (smul (2 * kq) P) Gn), mul (smul 2 P) Gd)

/-- An annihilator of the residues. -/
def muOf (H : RF) : CPoly ℚ := findMu (simplePart H.2) (residuePolyW H.1 H.2)

/-! ### Not elementary -/

/-- The checks that do not depend on the power of `τ` (right-nested). -/
def xpCommon (d : XD) (e : UE) (R : List (ℕ × FE)) (n : ℕ) : Bool :=
  e.nodes.all (fun m ↦ decide (m = UE.root 2 d.a ∨ m = UE.atan d.u ∨ m = UE.exp d.g)) &&
  (decide (UE.root 2 d.a ∈ e.nodes) && (decide (UE.atan d.u ∈ e.nodes) &&
  (decide (UE.exp d.g ∈ e.nodes) && (decide (polyOf d.a = some d.P) &&
  (squarefreeCheck d.P && (decide (1 < (trim d.P).length) &&
  (primChk true d.u d.re d.se && (squarefreeCheck d.se && (!isZero d.re &&
  (decide ((trim d.re).length < (trim d.se).length) &&
  (decide (linC d.u d.g = some d.c) && (beq (mul d.Gn d.se) (mul (smul d.c d.re) d.Gd) &&
  (!isZero d.Gn && (!isZero d.Gd && (Tower.Tower2Spec.coprimeCheck d.Gn d.Gd &&
  (hyperexpMonomialCheck d.Gn d.Gd d.μ && ((R.map (·.1)).Nodup &&
  tpChkG (AX.fList e 2) e e (.cst 0)
    (.mul (lUE (.root 2 d.a) (.exp d.g) R) (.inv (powUE (.exp d.g) n))))))))))))))))))))

/-- The certificate at the power `j₀` (right-nested): the even part, or the odd part. -/
def xpKey (d : XD) (n j0 : ℕ) (c : FE) : Bool :=
  let kq : ℚ := (((j0 : ℤ) - n : ℤ) : ℚ)
  let H := hOdd d.P d.Gn d.Gd kq
  let ν := muOf H
  decide (j0 ≠ n) &&
  ((!isZero c.1.2 && (rdeRationalW (scaleMu kq d.μ) (smul kq d.Gn) d.Gd c.1.1 c.1.2).isNone) ||
   (!isZero c.2.2 &&
    (beq (mul H.1 (mul (smul 2 d.P) d.Gd))
      (mul H.2 (add (mul (deriv d.P) d.Gd) (mul (smul (2 * kq) d.P) d.Gn))) &&
    (!isZero H.1 && (!isZero H.2 && (Tower.Tower2Spec.coprimeCheck H.1 H.2 &&
    (hyperexpMonomialCheck H.1 H.2 ν && (rdeRationalW ν H.1 H.2 c.2.1 c.2.2).isNone)))))))

/-- The reading of `e`: the data, the shift `n`, the polynomial in `τ`. -/
def xpRead (e : UE) : Option (XD × ℕ × List (ℕ × FE)) := do
  let d ← findX e
  let R0 ← xev d.P (.root 2 d.a) (.exp d.g) e
  let n : ℕ := (R0.foldl (fun (m : ℤ) (t : ℤ × FE) ↦ min m t.1) 0).natAbs
  pure (d, n, R0.map fun (t : ℤ × FE) ↦ ((t.1 + (n : ℤ)).toNat, t.2))

/-- **Not elementary** by one Risch equation without solution. -/
def xpNo (e : UE) : Option Bool := do
  let (d, n, R) ← xpRead e
  if xpCommon d e R n then
    match R.find? (fun t ↦ xpKey d n t.1 t.2) with
    | some _ => some false
    | none => none
  else none

lemma aeval_mem_adj' {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [CharZero Kc]
    [CharZero E] (x : E) (r : ℚ[X]) : aeval x r ∈ adjoin Kc ({x} : Set E) := aeval_mem_adj x r

set_option maxHeartbeats 3200000 in
/-- **`xpNo` is correct**: an answer is *not elementary*, by `EXC.ex_not_elem`. -/
theorem xpNo_spec (e : UE) (ans : Bool) (h : xpNo e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold xpNo at h
  obtain ⟨⟨d, n, R⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with hcom
  split at h
  rotate_left
  · cases h
  rename_i t ht
  obtain rfl := (Option.some.inj h).symm
  simp only [Bool.false_eq_true, false_iff]
  have hkey := List.find?_some ht
  have htR := List.mem_of_find?_eq_some ht
  unfold xpCommon at hcom
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at hcom
  obtain ⟨hnodes, hmemY, hmemA, hmemT, hPa, hPsq, hPlen, hpc, hsesq, hre0, hrese, hlin, hGid,
    hGn0, hGd0, hGcop, hGcert, hnd, hchk⟩ := hcom
  unfold xpKey at hkey
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at hkey
  obtain ⟨hj0n, hcert⟩ := hkey
  set y := ρ (UE.root 2 d.a) with hydef
  set θ := ρ (UE.atan d.u) with hθdef
  set τ := ρ (UE.exp d.g) with hτdef
  have hnzE : ∀ q : CPoly ℚ, isZero q = false → aeval x (toPoly q) ≠ 0 :=
    fun q hq ↦ Curves.MT.Front.P_ne_zero hC x hx q hq
  have hnz0 : ∀ q : CPoly ℚ, isZero q = false → toPoly q ≠ 0 := fun q hq h0 ↦ by
    rw [(isZero_iff q).mpr h0] at hq
    cases hq
  have hnzQ : ∀ q : CPoly ℚ, toPoly q ≠ 0 → isZero q = false := fun q hq ↦ by
    rcases h0 : isZero q
    · rfl
    · exact absurd ((isZero_iff q).mp h0) hq
  have hsqP := squarefreeCheck_sound hPsq
  -- the radical
  have hy : y ^ 2 = aeval x (toPoly d.P) := (hR.1 2 d.a hmemY).trans (polyOf_val x ρ d.a d.P hPa)
  -- `θ`
  have hθ : θ′ = aeval x (toPoly d.re) / aeval x (toPoly d.se) :=
    prim_deriv true d.u d.re d.se hpc hC x ρ hx e hR hmemA
  -- `τ`
  obtain ⟨hτ1, hτ0⟩ := hR.2.1 d.g hmemT
  have hse0 : aeval x (toPoly d.se) ≠ 0 := hnzE _ (hnzQ _ (squarefreeCheck_sound hsesq).ne_zero)
  have hGd0' : aeval x (toPoly d.Gd) ≠ 0 := hnzE _ hGd0
  have hτ : τ′ = aeval x (toPoly d.Gn) / aeval x (toPoly d.Gd) * τ := by
    rw [hτdef, hτ1, linC_val x ρ d.u d.g d.c hlin, Derivation.leibniz, Differential.deriv_ratCast_L,
      smul_zero, add_zero, smul_eq_mul, ← hθdef, hθ]
    congr 1
    have h1 := congrArg (aeval x) ((beq_iff _ _).mp hGid)
    simp only [toPoly_mul, toPoly_smul, map_mul, aeval_C, eq_ratCast] at h1
    field_simp
    linear_combination -h1
  -- the field
  have hgen : ∀ z : E, z ∈ adjoin Kc ({x, y, θ, τ} : Set E) := fun z ↦ by
    refine adjoin_le_iff.mpr ?_ (hG z)
    rintro w (rfl | ⟨m, hm, rfl⟩)
    · exact subset_adjoin Kc _ (by simp)
    · rcases hnodes m hm with rfl | rfl | rfl
      · exact subset_adjoin Kc _ (by simp [hydef])
      · exact subset_adjoin Kc _ (by simp [hθdef])
      · exact subset_adjoin Kc _ (by simp [hτdef])
  -- the integrand
  obtain ⟨q', hq'⟩ := tpChkG_val x ρ _ e e _ _ hR hx (AX.fList_ok x ρ e hR hx 2) hchk
  set S := (R.map (·.1)).toFinset with hSdef
  set c0 : ℕ → E := fun k ↦ UE.val x ρ (rfUE (lgetN R k).1) with hc0def
  set c1 : ℕ → E := fun k ↦ UE.val x ρ (rfUE (lgetN R k).2) with hc1def
  have hval : UE.val x ρ e = (∑ k ∈ S, (c0 k + c1 k * y) * τ ^ k) / τ ^ n := by
    rw [hq']
    simp only [UE.val, Rat.cast_zero, mul_zero, Derivation.map_zero, zero_add]
    rw [val_lUE, sum_keysN (fun k c ↦ UE.val x ρ (feUE (.root 2 d.a) c) *
      UE.val x ρ (.exp d.g) ^ k) R hnd, val_powUE, div_eq_mul_inv]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [val_feUE]
    rfl
  have hc : ∀ k ∈ S, c0 k ∈ adjoin Kc ({x} : Set E) ∧ c1 k ∈ adjoin Kc ({x} : Set E) :=
    fun k _ ↦ by
      simp only [hc0def, hc1def, val_rfUE]
      exact ⟨div_mem (aeval_mem_adj x _) (aeval_mem_adj x _),
        div_mem (aeval_mem_adj x _) (aeval_mem_adj x _)⟩
  have hget : lgetN R t.1 = t.2 := lgetN_of_mem R hnd t htR
  have hj0 : t.1 ∈ S := List.mem_toFinset.mpr (List.mem_map_of_mem htR)
  have hc0v : c0 t.1 = aeval x (toPoly t.2.1.1) / aeval x (toPoly t.2.1.2) := by
    simp only [hc0def, hget, val_rfUE]
  have hc1v : c1 t.1 = aeval x (toPoly t.2.2.1) / aeval x (toPoly t.2.2.2) := by
    simp only [hc1def, hget, val_rfUE]
  obtain ⟨hmu0, -⟩ := muCheck_spec (hyperexpMonomialCheck_mu hGcert)
  intro hEl
  rw [hval] at hEl
  refine EXC.ex_not_elem hC x y θ τ hx d.P hPsq hPlen hy (toPoly d.re) (toPoly d.se) hθ
    (squarefreeCheck_sound hsesq) (degree_lt_of_trim_length_lt hrese) (hnz0 _ hre0)
    d.Gn d.Gd d.μ hτ0 hτ (hnz0 _ hGn0) (hnz0 _ hGd0) (Tower.coprimeCheck_sound hGcop) hGcert
    hgen S c0 c1 hc n t.1 hj0 hj0n ?_ hEl
  rcases hcert with ⟨hd0, hnone⟩ | ⟨hd0, hHid, hHn0, hHd0, hHcop, hHcert, hnone⟩
  · exact Or.inl ⟨t.2.1.1, t.2.1.2, hc0v, hnz0 _ hd0, hnone⟩
  · refine Or.inr ⟨t.2.2.1, t.2.2.2, _, _, _, hc1v, hnz0 _ hd0, ?_, hnz0 _ hHn0, hnz0 _ hHd0,
      Tower.coprimeCheck_sound hHcop, hHcert, hnone⟩
    have h1 := (beq_iff _ _).mp hHid
    simp only [toPoly_mul, toPoly_smul, toPoly_add, toPoly_deriv] at h1
    rw [h1]

lemma xpNo_ok : UOK xpNo :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦ xpNo_spec e ans h hC x ρ hx hR hG

/-! ### Elementary or not by the remainder -/

/-- The solutions of the two parts at the power `j` (untrusted). -/
def solveAt (d : XD) (n j : ℕ) (c : FE) : Option FE := do
  let kq : ℚ := (((j : ℤ) - n : ℤ) : ℚ)
  let H := hOdd d.P d.Gn d.Gd kq
  let y0 ← if rfZ c.1 then some (rfC 0) else
    (rdeRationalW (scaleMu kq d.μ) (smul kq d.Gn) d.Gd c.1.1 c.1.2).map fun r ↦ rfN r
  let y1 ← if rfZ c.2 then some (rfC 0) else
    (rdeRationalW (muOf H) H.1 H.2 c.2.1 c.2.2).map fun r ↦ rfN r
  pure (y0, y1)

/-- **All the Risch equations solved**: `e = (q H)′ + g`, `g` the coefficient of `τ⁰`, decided by
`D₀` in its field. -/
def xpE (D0 : UE → Option Bool) (e : UE) : Option Bool := do
  let (d, n, R) ← xpRead e
  let sols ← R.mapM fun t ↦ if t.1 = n then some (t.1, feC 0) else
    (solveAt d n t.1 t.2).map fun s ↦ (t.1, s)
  let yN := UE.root 2 d.a
  let τN := UE.exp d.g
  let H : UE := .mul (lUE yN τN sols) (.inv (powUE τN n))
  let g := feUE yN (lgetN R n)
  if tpChk (AX.fList e 2) e H g && zOK g (tpR e g) then D0 g else none

lemma xpE_ok (D0 : UE → Option Bool) (hD0 : UOK D0) : UOK (xpE D0) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold xpE at h
  obtain ⟨⟨d, n, R⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sols, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with h1
  simp only [Bool.and_eq_true] at h1
  exact tpRem_ok D0 hD0 e _ _ ans h1.1 h1.2 h hC hconst x ρ hx hR hG

/-- **The exponential of an arcsine over the curve**: not elementary by a Risch equation without
solution, else the remainder decided by `D₀`. -/
def xpD (D0 : UE → Option Bool) (e : UE) : Option Bool := (xpNo e).orElse fun _ ↦ xpE D0 e

lemma xpD_ok (D0 : UE → Option Bool) (hD0 : UOK D0) : UOK (xpD D0) :=
  xpNo_ok.orElse (xpE_ok D0 hD0)

end XP

/-- **The exponential of an arcsine over two conics of genus 1**: the conic of the arcsine read on
a line through a rational point (`asnDC`), the second radical normalized (`RNG.rnRun`), the zero
terms dropped (`dzRun`), then `XP.xpD`. -/
def asnXP (D0 : UE → Option Bool) (e : UE) : Option Bool :=
  asnDC (RNG.rnRun (dzRun (XP.xpD D0))) e

/-- **`asnXP` is correct**, for a correct `D₀`. -/
theorem asnXP_spec (D0 : UE → Option Bool) (hD0 : UOK D0) (e : UE) (ans : Bool)
    (h : asnXP D0 e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  asnDC_ok _ (RNG.rnRun_ok _ (dzRun_ok _ (XP.xpD_ok D0 hD0))) e ans h Kc E hC hconst x ρ hx hR hG

/-- `asnXP` with `uDecideS` for the remainder: **correct for every search**. -/
theorem asnXPS_spec (search : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : asnXP (fun g ↦ uDecideS (search g) g) e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  asnXP_spec _ (fun g ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uDecideS_spec (search g) g ans h hC hconst x ρ hx hR hG) e ans h hC hconst x ρ hx hR hG

/-- **When to try `asnXP`** (the tool's choice, no part of a theorem): one exponential and one
arctangent, the other nodes square roots of polynomials of degree at most `2` in two classes whose
compositum has genus `1`. -/
def asnXPGate (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  decide ((ns.filter fun n ↦ match n with
    | .atan _ => true
    | _ => false).length = 1) &&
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

end Uni
