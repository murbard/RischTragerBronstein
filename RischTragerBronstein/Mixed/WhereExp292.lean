import RischTragerBronstein.Mixed.ExactRead223
import RischTragerBronstein.Mixed.FrontNK241
import RischTragerBronstein.Mixed.DrvRead218

/-!
# (a292) The expansion of a `where` input in powers of `y`, proved

The curve front ends over a tower (`frontEx`, `frontNK219`, `frontNK241`, `frontDrvB`, …) take the
curve and the integrand as lists of coefficient expressions of the powers of `y`. The command
line computes those lists from the typed input by unverified code (`PE.a179YC`, `PE.a189YQ`,
`PE.a179Simp` in `CLI/`). Here the same expansion is defined on the expressions `EE` with `y` the
curve variable, and proved:

* `ev vx θ ν` — the value of a typed expression: `x ↦ vx`, `y ↦ θ`, an exponential or a logarithm
  its value under `ν` (in the statements below: its generator in the tower);
* `yc`, `yq`, `simp`, `cl` — the expansion as a polynomial in `y`, as a quotient of two
  polynomials in `y`, the removal of zeros and ones, the trimming of zero leading coefficients;
* **`chkC_spec`**, **`chkM_spec`**: if the checker accepts the lists `cs` (or the monic `ps`), `nu`,
  `de` for the typed curve `Lh = Rh` and the typed integrand `I`, then in every tower, for every
  `θ` with `ev Lh = ev Rh`, the curve equation of the front ends holds, and, when no denominator
  of the typed integrand that contains `y` vanishes at `θ` (`invOK`), the value of the typed
  integrand is the quotient `(∑ nuⱼ θʲ)/(∑ deⱼ θʲ)` of the front ends;
* the statements of `frontEx`, `frontNK219`, `frontNK241`, `frontDrvB` over the line of the
  command line for the typed input (`frontEx_typed`, `frontNK219_typed`, `frontNK241_typed`,
  `frontDrvB_typed`, `frontDrvB_typed_cond`).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false

namespace Curves.MT.Front.W292

open Curves Curves.LT Curves.MT Curves.MT.Front CPoly Sup

/-! ### The expansion -/

/-- The curve variable occurs. -/
def hasY : EE → Bool
  | .x => false
  | .cst _ => false
  | .y => true
  | .add a b => hasY a || hasY b
  | .mul a b => hasY a || hasY b
  | .neg a => hasY a
  | .inv a => hasY a
  | .exp a => hasY a
  | .log a => hasY a

/-- Zero by its shape. -/
def zs : EE → Bool
  | .cst q => q == 0
  | .add a b => zs a && zs b
  | .mul a b => zs a || zs b
  | .neg a => zs a
  | _ => false

/-- The negation of a simplified expression. -/
def negS : EE → EE
  | .neg b => b
  | .cst q => .cst (-q)
  | e => .neg e

/-- Sums and products with `0` and `1` removed (the mirror of `PE.a179Simp`). -/
def simp : EE → EE
  | .add a b =>
    if zs (simp a) then simp b else if zs (simp b) then simp a else .add (simp a) (simp b)
  | .mul a b =>
    if zs (simp a) || zs (simp b) then .cst 0
    else if simp a = .cst 1 then simp b else if simp b = .cst 1 then simp a
    else .mul (simp a) (simp b)
  | .neg a => if zs (simp a) then .cst 0 else negS (simp a)
  | e => e

/-- Sums of coefficient lists. -/
def addC : List EE → List EE → List EE
  | [], l => l
  | a :: u, [] => a :: u
  | a :: u, b :: v => EE.add a b :: addC u v

/-- Products of coefficient lists. -/
def mulC (u v : List EE) : List EE :=
  u.zipIdx.foldl (fun (acc : List EE) (ai : EE × ℕ) ↦
    addC acc (List.replicate ai.2 (EE.cst 0) ++ v.map (EE.mul ai.1))) []

/-- An expression as a polynomial in `y`, the coefficients without `y`. -/
def yc : EE → Option (List EE)
  | .y => some [.cst 0, .cst 1]
  | .add a b => (yc a).bind fun p ↦ (yc b).map fun q ↦ addC p q
  | .mul a b => (yc a).bind fun p ↦ (yc b).map fun q ↦ mulC p q
  | .neg a => (yc a).map fun l ↦ l.map EE.neg
  | .x => some [.x]
  | .cst c => some [.cst c]
  | .inv a => if hasY a then none else some [.inv a]
  | .exp a => if hasY a then none else some [.exp a]
  | .log a => if hasY a then none else some [.log a]

/-- An expression as a quotient of two polynomials in `y`. -/
def yq : EE → Option (List EE × List EE)
  | .y => some ([.cst 0, .cst 1], [.cst 1])
  | .add a b => (yq a).bind fun p ↦ (yq b).map fun q ↦
      if p.2 = q.2 then (addC p.1 q.1, p.2)
      else (addC (mulC p.1 q.2) (mulC q.1 p.2), mulC p.2 q.2)
  | .mul a b => (yq a).bind fun p ↦ (yq b).map fun q ↦ (mulC p.1 q.1, mulC p.2 q.2)
  | .neg a => (yq a).map fun p ↦ (p.1.map EE.neg, p.2)
  | .inv a => if hasY a then (yq a).map fun p ↦ (p.2, p.1) else some ([.inv a], [.cst 1])
  | .x => some ([.x], [.cst 1])
  | .cst c => some ([.cst c], [.cst 1])
  | .exp a => if hasY a then none else some ([.exp a], [.cst 1])
  | .log a => if hasY a then none else some ([.log a], [.cst 1])

/-- The coefficients simplified, the zero leading ones removed. -/
def cl (l : List EE) : List EE := ((l.map simp).reverse.dropWhile zs).reverse

/-- The leading coefficient when it is a rational number that is not zero. -/
def lead (l : List EE) : Option ℚ :=
  match l.getLast? with
  | some (.cst c) => if c = 0 then none else some c
  | some (.neg (.cst c)) => if c = 0 then none else some (-c)
  | _ => none

/-- A coefficient divided by the leading coefficient. -/
def nrm (c : ℚ) (a : EE) : EE := if c = 1 then a else simp (.mul (.cst (1 / c)) a)

/-- The coefficients `c₀ … cₙ` of the typed curve `Lh = Rh`. -/
def curveC (Lh Rh : EE) : Option (List EE) := (yc (.add Lh (.neg Rh))).map cl

/-- The coefficients `a₀ … aₙ₋₁` of the typed curve made monic. -/
def curveM (Lh Rh : EE) : Option (List EE) :=
  (curveC Lh Rh).bind fun cs ↦ (lead cs).map fun c ↦ cs.dropLast.map (nrm c)

/-- The numerator and the denominator of the typed integrand. -/
def quot (I : EE) : Option (List EE × List EE) := (yq I).map fun p ↦ (cl p.1, cl p.2)

/-- No coefficient contains `y`. -/
def noYs (l : List EE) : Bool := l.all fun e ↦ !hasY e

/-- **The check of the lists handed to a front end that takes the curve as typed.** -/
def chkC (Lh Rh I : EE) (cs nu de : List EE) : Bool :=
  decide (curveC Lh Rh = some cs) && decide (quot I = some (nu, de)) &&
    noYs cs && noYs nu && noYs de

/-- **The check of the lists handed to a front end that takes the monic curve.** -/
def chkM (Lh Rh I : EE) (ps nu de : List EE) : Bool :=
  decide (curveM Lh Rh = some ps) && decide (quot I = some (nu, de)) &&
    noYs ps && noYs nu && noYs de

/-- Every exponential and logarithm of the typed input is a node of the tower. -/
def nodesIn (nodes : List EE) (es : List EE) : Bool :=
  es.all fun e ↦ e.nodesOf.all fun n ↦ nodes.contains n

/-! ### Values -/

section Val

variable {L : Type*} [Field L] [CharZero L] (vx θ : L) (ν : EE → L)

/-- The value of a typed expression: `y ↦ θ`, the exponentials and logarithms by `ν`. -/
noncomputable def ev : EE → L
  | .x => vx
  | .y => θ
  | .cst c => (c : L)
  | .add a b => ev a + ev b
  | .mul a b => ev a * ev b
  | .neg a => -ev a
  | .inv a => (ev a)⁻¹
  | .exp a => ν (.exp a)
  | .log a => ν (.log a)

/-- No denominator that contains `y` vanishes. -/
def invOK : EE → Prop
  | .add a b => invOK a ∧ invOK b
  | .mul a b => invOK a ∧ invOK b
  | .neg a => invOK a
  | .inv a => (hasY a = true → ev vx θ ν a ≠ 0) ∧ invOK a
  | _ => True

/-- The value at `θ` of a coefficient list, the coefficients valued by `g`. -/
noncomputable def pl (g : EE → L) : List EE → L
  | [] => 0
  | a :: l => g a + θ * pl g l

omit [CharZero L] in
lemma pl_congr (g g' : EE → L) : ∀ l : List EE, (∀ e ∈ l, g e = g' e) → pl θ g l = pl θ g' l
  | [], _ => rfl
  | a :: l, h => by
    simp only [pl]
    rw [h a (by simp), pl_congr g g' l fun e he ↦ h e (by simp [he])]

omit [CharZero L] in
lemma pl_sum (g : EE → L) : ∀ l : List EE,
    ∑ j ∈ Finset.range l.length, g (l.getD j (EE.cst 0)) * θ ^ j = pl θ g l
  | [] => by simp [pl]
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ', pl, ← pl_sum g l, Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

omit [CharZero L] in
lemma pl_append (g : EE → L) : ∀ a b : List EE,
    pl θ g (a ++ b) = pl θ g a + θ ^ a.length * pl θ g b
  | [], b => by simp [pl]
  | c :: a, b => by
    simp only [List.cons_append, pl, List.length_cons, pl_append g a b]
    ring

omit [CharZero L] in
lemma pl_zero (g : EE → L) : ∀ l : List EE, (∀ e ∈ l, g e = 0) → pl θ g l = 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [pl]
    rw [h a (by simp), pl_zero g l fun e he ↦ h e (by simp [he])]
    ring

lemma zs_ev : ∀ e : EE, zs e = true → ev vx θ ν e = 0
  | .cst q, h => by
    simp only [zs, beq_iff_eq] at h
    simp [ev, h]
  | .add a b, h => by
    simp only [zs, Bool.and_eq_true] at h
    simp [ev, zs_ev a h.1, zs_ev b h.2]
  | .mul a b, h => by
    simp only [zs, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [ev, zs_ev a h]
    · simp [ev, zs_ev b h]
  | .neg a, h => by
    simp only [zs] at h
    simp [ev, zs_ev a h]
  | .x, h => by simp [zs] at h
  | .y, h => by simp [zs] at h
  | .inv _, h => by simp [zs] at h
  | .exp _, h => by simp [zs] at h
  | .log _, h => by simp [zs] at h

lemma negS_ev (e : EE) : ev vx θ ν (negS e) = -ev vx θ ν e := by
  cases e <;> simp [negS, ev]

lemma simp_ev : ∀ e : EE, ev vx θ ν (simp e) = ev vx θ ν e
  | .add a b => by
    have ha := simp_ev a
    have hb := simp_ev b
    simp only [simp]
    by_cases h1 : zs (simp a) = true
    · rw [if_pos h1]
      have := zs_ev vx θ ν _ h1
      simp only [ev]
      rw [← ha, this, hb, zero_add]
    · rw [if_neg h1]
      by_cases h2 : zs (simp b) = true
      · rw [if_pos h2]
        have := zs_ev vx θ ν _ h2
        simp only [ev]
        rw [← hb, this, ha, add_zero]
      · rw [if_neg h2]
        simp only [ev, ha, hb]
  | .mul a b => by
    have ha := simp_ev a
    have hb := simp_ev b
    simp only [simp]
    by_cases h1 : (zs (simp a) || zs (simp b)) = true
    · rw [if_pos h1]
      rw [Bool.or_eq_true] at h1
      simp only [ev]
      rcases h1 with h1 | h1
      · rw [← ha, zs_ev vx θ ν _ h1]; simp
      · rw [← hb, zs_ev vx θ ν _ h1]; simp
    · rw [if_neg h1]
      by_cases h2 : simp a = .cst 1
      · rw [if_pos h2]
        simp only [ev]
        rw [← ha, h2, hb]
        simp [ev]
      · rw [if_neg h2]
        by_cases h3 : simp b = .cst 1
        · rw [if_pos h3]
          simp only [ev]
          rw [← hb, h3, ha]
          simp [ev]
        · rw [if_neg h3]
          simp only [ev, ha, hb]
  | .neg a => by
    have ha := simp_ev a
    simp only [simp]
    by_cases h1 : zs (simp a) = true
    · rw [if_pos h1]
      simp only [ev]
      rw [← ha, zs_ev vx θ ν _ h1]
      simp
    · rw [if_neg h1, negS_ev]
      simp only [ev, ha]
  | .x => rfl
  | .y => rfl
  | .cst _ => rfl
  | .inv _ => rfl
  | .exp _ => rfl
  | .log _ => rfl

omit [CharZero L] in
lemma addC_pl (g : EE → L) (hg : ∀ a b, g (.add a b) = g a + g b) :
    ∀ u v : List EE, pl θ g (addC u v) = pl θ g u + pl θ g v
  | [], v => by simp [addC, pl]
  | a :: u, [] => by simp [addC, pl]
  | a :: u, b :: v => by
    simp only [addC, pl, hg, addC_pl g hg u v]
    ring

omit [CharZero L] in
lemma pl_rep (g : EE → L) (hg : g (.cst 0) = 0) (l : List EE) :
    ∀ k : ℕ, pl θ g (List.replicate k (EE.cst 0) ++ l) = θ ^ k * pl θ g l
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, pl, pl_rep g hg l k, hg]
    ring

omit [CharZero L] in
lemma pl_mapMul (g : EE → L) (hg : ∀ a b, g (.mul a b) = g a * g b) (a : EE) :
    ∀ v : List EE, pl θ g (v.map (EE.mul a)) = g a * pl θ g v
  | [] => by simp [pl]
  | b :: v => by
    simp only [List.map_cons, pl, hg, pl_mapMul g hg a v]
    ring

omit [CharZero L] in
lemma pl_mapNeg (g : EE → L) (hg : ∀ a, g (.neg a) = -g a) :
    ∀ v : List EE, pl θ g (v.map EE.neg) = -pl θ g v
  | [] => by simp [pl]
  | b :: v => by
    simp only [List.map_cons, pl, hg, pl_mapNeg g hg v]
    ring

omit [CharZero L] in
lemma mulC_aux (g : EE → L) (h0 : g (.cst 0) = 0) (ha : ∀ a b, g (.add a b) = g a + g b)
    (hm : ∀ a b, g (.mul a b) = g a * g b) (v : List EE) :
    ∀ (u : List EE) (k : ℕ) (acc : List EE),
      pl θ g ((u.zipIdx k).foldl (fun (acc : List EE) (ai : EE × ℕ) ↦
        addC acc (List.replicate ai.2 (EE.cst 0) ++ v.map (EE.mul ai.1))) acc) =
        pl θ g acc + θ ^ k * (pl θ g u * pl θ g v)
  | [], k, acc => by simp [pl]
  | a :: u, k, acc => by
    rw [List.zipIdx_cons, List.foldl_cons, mulC_aux g h0 ha hm v u (k + 1), addC_pl θ g ha,
      pl_rep θ g h0, pl_mapMul θ g hm]
    simp only [pl]
    ring

omit [CharZero L] in
lemma mulC_pl (g : EE → L) (h0 : g (.cst 0) = 0) (ha : ∀ a b, g (.add a b) = g a + g b)
    (hm : ∀ a b, g (.mul a b) = g a * g b) (u v : List EE) :
    pl θ g (mulC u v) = pl θ g u * pl θ g v := by
  unfold mulC
  rw [mulC_aux θ g h0 ha hm v u 0 []]
  simp [pl]

/-- The valuation of the typed expressions, as a coefficient valuation. -/
local notation "G" => ev vx θ ν

lemma G0 : G (.cst 0) = 0 := by simp [ev]
lemma G1 : G (.cst 1) = 1 := by simp [ev]
lemma Ga (a b : EE) : G (.add a b) = G a + G b := rfl
lemma Gm (a b : EE) : G (.mul a b) = G a * G b := rfl
lemma Gn (a : EE) : G (.neg a) = -G a := rfl

/-- **The polynomial expansion has the value of the expression.** -/
lemma yc_ev : ∀ (e : EE) (l : List EE), yc e = some l → G e = pl θ G l
  | .y, l, h => by
    obtain rfl := Option.some.inj h
    simp [pl, ev]
  | .add a b, l, h => by
    simp only [yc] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [addC_pl θ G (Ga vx θ ν), ← yc_ev a p hp, ← yc_ev b q hq]
    rfl
  | .mul a b, l, h => by
    simp only [yc] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [mulC_pl θ G (G0 vx θ ν) (Ga vx θ ν) (Gm vx θ ν), ← yc_ev a p hp, ← yc_ev b q hq]
    rfl
  | .neg a, l, h => by
    simp only [yc] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [pl_mapNeg θ G (Gn vx θ ν), ← yc_ev a p hp]
    rfl
  | .x, l, h => by
    obtain rfl := Option.some.inj h
    simp [pl]
  | .cst c, l, h => by
    obtain rfl := Option.some.inj h
    simp [pl]
  | .inv a, l, h => by
    simp only [yc] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    simp [pl]
  | .exp a, l, h => by
    simp only [yc] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    simp [pl]
  | .log a, l, h => by
    simp only [yc] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    simp [pl]

lemma pl_one : pl θ G [EE.cst 1] = 1 := by simp [pl, ev]

/-- **The quotient expansion has the value of the expression** when no denominator with `y`
vanishes; its denominator does not vanish. -/
lemma yq_ev : ∀ (e : EE) (n d : List EE), yq e = some (n, d) → invOK vx θ ν e →
    pl θ G d ≠ 0 ∧ G e = pl θ G n / pl θ G d
  | .y, n, d, h, _ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp [pl, ev]
  | .add a b, n, d, h, hI => by
    simp only [yq] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hpd, hpv⟩ := yq_ev a p.1 p.2 hp hI.1
    obtain ⟨hqd, hqv⟩ := yq_ev b q.1 q.2 hq hI.2
    split_ifs at h with he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨hpd, ?_⟩
      rw [addC_pl θ G (Ga vx θ ν), add_div, ← hpv, he, ← hqv]
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [addC_pl θ G (Ga vx θ ν), mulC_pl θ G (G0 vx θ ν) (Ga vx θ ν) (Gm vx θ ν),
        mulC_pl θ G (G0 vx θ ν) (Ga vx θ ν) (Gm vx θ ν),
        mulC_pl θ G (G0 vx θ ν) (Ga vx θ ν) (Gm vx θ ν)]
      refine ⟨mul_ne_zero hpd hqd, ?_⟩
      rw [Ga, hpv, hqv, div_add_div _ _ hpd hqd]
      ring
  | .mul a b, n, d, h, hI => by
    simp only [yq] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hpd, hpv⟩ := yq_ev a p.1 p.2 hp hI.1
    obtain ⟨hqd, hqv⟩ := yq_ev b q.1 q.2 hq hI.2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [mulC_pl θ G (G0 vx θ ν) (Ga vx θ ν) (Gm vx θ ν),
      mulC_pl θ G (G0 vx θ ν) (Ga vx θ ν) (Gm vx θ ν)]
    refine ⟨mul_ne_zero hpd hqd, ?_⟩
    rw [Gm, hpv, hqv, div_mul_div_comm]
  | .neg a, n, d, h, hI => by
    simp only [yq] at h
    obtain ⟨p, hp, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hpd, hpv⟩ := yq_ev a p.1 p.2 hp hI
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨hpd, ?_⟩
    rw [pl_mapNeg θ G (Gn vx θ ν), Gn, hpv, neg_div]
  | .inv a, n, d, h, hI => by
    simp only [yq] at h
    split_ifs at h with hy
    · obtain ⟨p, hp, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hpd, hpv⟩ := yq_ev a p.1 p.2 hp hI.2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hne := hI.1 hy
      rw [hpv] at hne
      refine ⟨fun h0 ↦ hne (by rw [h0, zero_div]), ?_⟩
      change (G a)⁻¹ = _
      rw [hpv, inv_div]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [pl, ev]
  | .x, n, d, h, _ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp [pl, ev]
  | .cst c, n, d, h, _ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp [pl, ev]
  | .exp a, n, d, h, _ => by
    simp only [yq] at h
    split_ifs at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp [pl, ev]
  | .log a, n, d, h, _ => by
    simp only [yq] at h
    split_ifs at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp [pl, ev]

/-- Simplifying and trimming does not change the value. -/
lemma cl_pl (l : List EE) : pl θ G (cl l) = pl θ G l := by
  have h1 : pl θ G (l.map simp) = pl θ G l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, pl, ih, simp_ev]
  unfold cl
  rw [← h1]
  generalize l.map simp = m
  have h := List.takeWhile_append_dropWhile (p := zs) (l := m.reverse)
  have hm : m = (m.reverse.dropWhile zs).reverse ++ (m.reverse.takeWhile zs).reverse := by
    rw [← List.reverse_append, h, List.reverse_reverse]
  conv_rhs => rw [hm]
  rw [pl_append, pl_zero θ G (m.reverse.takeWhile zs).reverse]
  · ring
  · intro e he
    rw [List.mem_reverse] at he
    exact zs_ev vx θ ν e (List.mem_takeWhile_imp he)

lemma nrm_ev (c : ℚ) (a : EE) : G (nrm c a) = ((1 / c : ℚ) : L) * G a := by
  unfold nrm
  split_ifs with h
  · subst h; simp
  · rw [simp_ev]; rfl

lemma pl_mapNrm (c : ℚ) : ∀ l : List EE,
    pl θ G (l.map (nrm c)) = ((1 / c : ℚ) : L) * pl θ G l
  | [] => by simp [pl]
  | a :: l => by
    simp only [List.map_cons, pl, nrm_ev, pl_mapNrm c l]
    ring

lemma lead_ev (l : List EE) (c : ℚ) (h : lead l = some c) :
    c ≠ 0 ∧ ∃ a, l = l.dropLast ++ [a] ∧ G a = (c : L) := by
  unfold lead at h
  split at h
  · rename_i c' hl
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    exact ⟨hc, _, (List.dropLast_append_getLast? _ hl).symm, rfl⟩
  · rename_i c' hl
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    refine ⟨neg_ne_zero.mpr hc, _, (List.dropLast_append_getLast? _ hl).symm, ?_⟩
    simp [ev]
  · cases h

/-- The curve as typed: `∑ cᵢ θⁱ = 0` when the two sides have the same value. -/
lemma curveC_ev (Lh Rh : EE) (cs : List EE) (h : curveC Lh Rh = some cs) (hθ : G Lh = G Rh) :
    pl θ G cs = 0 := by
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [cl_pl, ← yc_ev vx θ ν _ l hl]
  change G Lh + -G Rh = 0
  rw [hθ]; ring

/-- The curve made monic: `θⁿ + ∑ aᵢ θⁱ = 0` when the two sides have the same value. -/
lemma curveM_ev (Lh Rh : EE) (ps : List EE) (h : curveM Lh Rh = some ps) (hθ : G Lh = G Rh) :
    θ ^ ps.length + pl θ G ps = 0 := by
  obtain ⟨cs, hcs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hc0, a, hsplit, ha⟩ := lead_ev vx θ ν cs c hc
  have h0 := curveC_ev vx θ ν Lh Rh cs hcs hθ
  rw [hsplit, pl_append] at h0
  simp only [pl, ha] at h0
  rw [pl_mapNrm, List.length_map]
  have hcL : (c : L) ≠ 0 := Rat.cast_ne_zero.mpr hc0
  have e1 : ((1 / c : ℚ) : L) = (c : L)⁻¹ := by push_cast; simp
  rw [e1]
  have h2 : pl θ G cs.dropLast = -(θ ^ cs.dropLast.length * (c : L)) := by
    linear_combination h0
  rw [h2]
  field_simp
  ring

/-- The integrand as typed is the quotient. -/
lemma quot_ev (I : EE) (nu de : List EE) (h : quot I = some (nu, de)) (hI : invOK vx θ ν I) :
    pl θ G de ≠ 0 ∧ G I = pl θ G nu / pl θ G de := by
  obtain ⟨p, hp, h⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rw [cl_pl, cl_pl]
  exact yq_ev vx θ ν I p.1 p.2 hp hI

end Val

/-! ### In a tower -/

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **The value of the typed expression in a tower, at the root `θ`**: `x` the variable of the
tower, `y ↦ θ`, every exponential and logarithm its generator in the tower (`evE`). -/
noncomputable def tv (T : MTower Fc ks Cc L) (nodes : List EE) (θ : L) (e : EE) : L :=
  ev T.S.x θ (evE Fc T nodes) e

/-- The typed expression has no denominator with `y` that vanishes at `θ`. -/
def tOK (T : MTower Fc ks Cc L) (nodes : List EE) (θ : L) (e : EE) : Prop :=
  invOK T.S.x θ (evE Fc T nodes) e

lemma noY_ev (T : MTower Fc ks Cc L) (nodes : List EE) (θ : L) :
    ∀ e : EE, hasY e = false → evE Fc T nodes e = tv T nodes θ e
  | .x, _ => by simp [tv, ev, evE]
  | .y, h => by simp [hasY] at h
  | .cst c, _ => by simp [tv, ev, evE]
  | .add a b, h => by
    simp only [hasY, Bool.or_eq_false_iff] at h
    have ha := noY_ev T nodes θ a h.1
    have hb := noY_ev T nodes θ b h.2
    simp only [tv] at ha hb ⊢
    simp only [evE, ev, ha, hb]
  | .mul a b, h => by
    simp only [hasY, Bool.or_eq_false_iff] at h
    have ha := noY_ev T nodes θ a h.1
    have hb := noY_ev T nodes θ b h.2
    simp only [tv] at ha hb ⊢
    simp only [evE, ev, ha, hb]
  | .neg a, h => by
    simp only [hasY] at h
    have ha := noY_ev T nodes θ a h
    simp only [tv] at ha ⊢
    simp only [evE, ev, ha]
  | .inv a, h => by
    simp only [hasY] at h
    have ha := noY_ev T nodes θ a h
    simp only [tv] at ha ⊢
    simp only [evE, ev, ha]
  | .exp a, _ => rfl
  | .log a, _ => rfl

lemma sum_tv (T : MTower Fc ks Cc L) (nodes : List EE) (θ : L) (l : List EE)
    (h : noYs l = true) :
    ∑ j ∈ Finset.range l.length, evE Fc T nodes (l.getD j (EE.cst 0)) * θ ^ j =
      pl θ (ev T.S.x θ (evE Fc T nodes)) l := by
  rw [pl_sum]
  refine pl_congr θ _ _ l fun e he ↦ ?_
  simp only [noYs, List.all_eq_true, Bool.not_eq_true'] at h
  exact noY_ev T nodes θ e (h e he)

/-- **The lists accepted by `chkC` are the typed input**: in every tower and for every `θ`, the
equation `∑ cᵢ θⁱ = 0` follows from the typed equation, and the typed integrand is the quotient
`(∑ nuⱼ θʲ)/(∑ deⱼ θʲ)`, whose denominator does not vanish, when no typed denominator with `y`
vanishes. -/
theorem chkC_spec (Lh Rh I : EE) (cs nu de : List EE) (h : chkC Lh Rh I cs nu de = true)
    (T : MTower Fc ks Cc L) (nodes : List EE) (θ : L) :
    (tv T nodes θ Lh = tv T nodes θ Rh →
      ∑ i ∈ Finset.range cs.length, evE Fc T nodes (cs.getD i (EE.cst 0)) * θ ^ i = 0) ∧
    (tOK T nodes θ I →
      tv T nodes θ I =
        (∑ j ∈ Finset.range nu.length, evE Fc T nodes (nu.getD j (EE.cst 0)) * θ ^ j) /
          (∑ j ∈ Finset.range de.length, evE Fc T nodes (de.getD j (EE.cst 0)) * θ ^ j)) := by
  simp only [chkC, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc, hq⟩, h1⟩, h2⟩, h3⟩ := h
  rw [sum_tv T nodes θ cs h1, sum_tv T nodes θ nu h2, sum_tv T nodes θ de h3]
  exact ⟨fun hθ ↦ curveC_ev _ θ _ Lh Rh cs hc hθ,
    fun hI ↦ (quot_ev _ θ _ I nu de hq hI).2⟩

/-- **The lists accepted by `chkM` are the typed input**, the curve made monic. -/
theorem chkM_spec (Lh Rh I : EE) (ps nu de : List EE) (h : chkM Lh Rh I ps nu de = true)
    (T : MTower Fc ks Cc L) (nodes : List EE) (θ : L) :
    (tv T nodes θ Lh = tv T nodes θ Rh →
      θ ^ ps.length +
        ∑ i ∈ Finset.range ps.length, evE Fc T nodes (ps.getD i (EE.cst 0)) * θ ^ i = 0) ∧
    (tOK T nodes θ I →
      tv T nodes θ I =
        (∑ j ∈ Finset.range nu.length, evE Fc T nodes (nu.getD j (EE.cst 0)) * θ ^ j) /
          (∑ j ∈ Finset.range de.length, evE Fc T nodes (de.getD j (EE.cst 0)) * θ ^ j)) := by
  simp only [chkM, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc, hq⟩, h1⟩, h2⟩, h3⟩ := h
  rw [sum_tv T nodes θ ps h1, sum_tv T nodes θ nu h2, sum_tv T nodes θ de h3]
  exact ⟨fun hθ ↦ curveM_ev _ θ _ Lh Rh ps hc hθ,
    fun hI ↦ (quot_ev _ θ _ I nu de hq hI).2⟩

/-! ### The front ends on the typed input -/

/-- **`frontEx` on the typed input**: for every root `θ` of the typed curve at which the typed
integrand has no vanishing denominator, the typed integrand is the derivative of the proposed
antiderivative and has an elementary integral. -/
theorem frontEx_typed (Lh Rh I : EE) (cs nu de : List EE) (h : chkC Lh Rh I cs nu de = true)
    (logs : List (ℚ × List EE)) (ders : List (List EE × List EE))
    (hb : frontEx nkLine cs nu de logs ders = true)
    (T : MTower nkLine (ksOf nkLine (nkE cs (nu ++ de))) Cc L)
    (hn : T.n = (nkE cs (nu ++ de)).nodesOf.length) (θ : L)
    (hθ : tv T (nkE cs (nu ++ de)).nodesOf θ Lh = tv T (nkE cs (nu ++ de)).nodesOf θ Rh)
    (hI : tOK T (nkE cs (nu ++ de)).nodesOf θ I) :
    tv T (nkE cs (nu ++ de)).nodesOf θ I =
        logsE T (nkE cs (nu ++ de)).nodesOf θ logs + dersE T (nkE cs (nu ++ de)).nodesOf θ ders ∧
      HasElementaryIntegral (tv T (nkE cs (nu ++ de)).nodesOf θ I) := by
  obtain ⟨h1, h2⟩ := chkC_spec Lh Rh I cs nu de h T (nkE cs (nu ++ de)).nodesOf θ
  rw [h2 hI]
  exact ⟨frontExLine_valid cs nu de logs ders hb T hn θ (h1 hθ),
    frontExLine_sound cs nu de logs ders hb T hn θ (h1 hθ)⟩

/-- **`frontNK219` on the typed input.** -/
theorem frontNK219_typed (Lh Rh I : EE) (ps nu de : List EE) (h : chkM Lh Rh I ps nu de = true)
    (N : ℕ) (b : Bool) (hb : (frontNK219 nkLine ps nu de N).dec = some b)
    (T : MTower nkLine (ksOf nkLine (nkE ps (nu ++ de))) Cc L)
    (hn : T.n = (nkE ps (nu ++ de)).nodesOf.length) (θ : L)
    (hθ : tv T (nkE ps (nu ++ de)).nodesOf θ Lh = tv T (nkE ps (nu ++ de)).nodesOf θ Rh)
    (hI : tOK T (nkE ps (nu ++ de)).nodesOf θ I)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (nu ++ de)).nodesOf.length) {θ}) :
    HasElementaryIntegral (tv T (nkE ps (nu ++ de)).nodesOf θ I) ↔ b = true := by
  obtain ⟨h1, h2⟩ := chkM_spec Lh Rh I ps nu de h T (nkE ps (nu ++ de)).nodesOf θ
  rw [h2 hI]
  exact frontNK219Line_sound ps nu de N b hb T hn θ (h1 hθ) hgen

/-- **`frontNK241` on the typed input.** -/
theorem frontNK241_typed (Lh Rh I : EE) (ps nu de : List EE) (h : chkM Lh Rh I ps nu de = true)
    (N : ℕ) (b : Bool) (hb : (frontNK241 nkLine ps nu de N).dec = some b)
    (T : MTower nkLine (ksOf nkLine (nkE ps (nu ++ de))) Cc L)
    (hn : T.n = (nkE ps (nu ++ de)).nodesOf.length) (θ : L)
    (hθ : tv T (nkE ps (nu ++ de)).nodesOf θ Lh = tv T (nkE ps (nu ++ de)).nodesOf θ Rh)
    (hI : tOK T (nkE ps (nu ++ de)).nodesOf θ I)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (nu ++ de)).nodesOf.length) {θ}) :
    HasElementaryIntegral (tv T (nkE ps (nu ++ de)).nodesOf θ I) ↔ b = true := by
  obtain ⟨h1, h2⟩ := chkM_spec Lh Rh I ps nu de h T (nkE ps (nu ++ de)).nodesOf θ
  rw [h2 hI]
  exact frontNK241Line_sound ps nu de N b hb T hn θ (h1 hθ) hgen

/-- **`frontDrvB` on the typed input, check passed.** -/
theorem frontDrvB_typed (Lh Rh I : EE) (ps nu de : List EE) (h : chkM Lh Rh I ps nu de = true)
    (r s : CPoly ℚ) (hb : frontDrvB nkLine ps nu de = some (r, s, true))
    (T : MTower nkLine (ksOf nkLine (nkE ps (nu ++ de))) Cc L)
    (hn : T.n = (nkE ps (nu ++ de)).nodesOf.length) (θ : L)
    (hθ : tv T (nkE ps (nu ++ de)).nodesOf θ Lh = tv T (nkE ps (nu ++ de)).nodesOf θ Rh)
    (hI : tOK T (nkE ps (nu ++ de)).nodesOf θ I) :
    HasElementaryIntegral (tv T (nkE ps (nu ++ de)).nodesOf θ I) := by
  obtain ⟨h1, h2⟩ := chkM_spec Lh Rh I ps nu de h T (nkE ps (nu ++ de)).nodesOf θ
  rw [h2 hI]
  exact frontDrvBLine_sound ps nu de r s hb T hn θ (h1 hθ)

/-- **`frontDrvB` on the typed input, in any case**: for the roots with `θ′ ≠ 0`. -/
theorem frontDrvB_typed_cond (Lh Rh I : EE) (ps nu de : List EE)
    (h : chkM Lh Rh I ps nu de = true)
    (r s : CPoly ℚ) (b : Bool) (hb : frontDrvB nkLine ps nu de = some (r, s, b))
    (T : MTower nkLine (ksOf nkLine (nkE ps (nu ++ de))) Cc L)
    (hn : T.n = (nkE ps (nu ++ de)).nodesOf.length) (θ : L)
    (hθ : tv T (nkE ps (nu ++ de)).nodesOf θ Lh = tv T (nkE ps (nu ++ de)).nodesOf θ Rh)
    (hI : tOK T (nkE ps (nu ++ de)).nodesOf θ I) (hθ0 : θ′ ≠ 0) :
    HasElementaryIntegral (tv T (nkE ps (nu ++ de)).nodesOf θ I) := by
  obtain ⟨h1, h2⟩ := chkM_spec Lh Rh I ps nu de h T (nkE ps (nu ++ de)).nodesOf θ
  rw [h2 hI]
  exact frontDrvBLine_cond ps nu de r s b hb T hn θ (h1 hθ) hθ0

end Curves.MT.Front.W292
