import RischTragerBronstein.Mixed.AsinS3Core
import RischTragerBronstein.Mixed.UnifiedAsin2

/-!
# The arctangent of a sum of three primitives: the decider

`S3.s3D`: an integrand `g · (B·B + c)⁻¹` (`splitG`), `g` without nodes, `B` a rational combination
(`linB`) of the three nodes of the integrand, logarithms or arctangents of rational functions
(`primChk`). The data of `S3C.s3_not_elem` are computed (the derivatives `Nᵢ/L` over a common
squarefree denominator, a nonzero `3 × 3` minor, two coefficients of `g_n L` and `g_d M` that are
not proportional) and checked by exact arithmetic in `ℚ[X]`; the answer is *not elementary*
(`s3D_spec`).

`asnS3 = asnDC (RNG.rnRun (dzRun s3D))`: the conic of the arcsine read on a line first (the
arcsine becomes the arctangent of a rational function; `asnDC` tries the two signs of a second
syntactic form of the radical, agreeing), `asnS3_spec`. #1486: `(B′ + 1/((x − 1)² + 1) −
1/((x − 3)² + 1))/(B² + 1)`, `B = log x + asin(x/2) − atan(x − 1)`, not elementary.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

namespace S3

/-! ### The shape of the integrand -/

/-- **`e = g · (B·B + c)⁻¹`** with `g` without nodes. -/
def splitG : UE → Option (UE × UE × ℚ)
  | .inv (.add (.mul B B') (.cst c)) => if B = B' ∧ c ≠ 0 then some (.cst 1, B, c) else none
  | .mul a b =>
    if a.nodes.isEmpty then (splitG b).map fun r ↦ (.mul a r.1, r.2.1, r.2.2)
    else if b.nodes.isEmpty then (splitG a).map fun r ↦ (.mul r.1 b, r.2.1, r.2.2)
    else none
  | .neg a => (splitG a).map fun r ↦ (.neg r.1, r.2.1, r.2.2)
  | _ => none

/-- **`B` as a rational combination of logarithms and arctangents.** -/
def linB : UE → Option (List (UE × ℚ))
  | .add a b => do pure ((← linB a) ++ (← linB b))
  | .neg a => (linB a).map (List.map fun p ↦ (p.1, -1 * p.2))
  | .mul (.cst q) a => (linB a).map (List.map fun p ↦ (p.1, q * p.2))
  | .log a => some [(.log a, 1)]
  | .atan a => some [(.atan a, 1)]
  | _ => none

/-- The coefficient of a node. -/
def coefOf (l : List (UE × ℚ)) (n : UE) : ℚ := ((l.filter fun p ↦ p.1 = n).map (·.2)).sum

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma splitG_val : ∀ (e : UE) (r : UE × UE × ℚ), splitG e = some r →
    UE.val x ρ e = UE.val x ρ r.1 * (UE.val x ρ r.2.1 * UE.val x ρ r.2.1 + r.2.2)⁻¹ ∧
      r.1.nodes = []
  | .inv (.add (.mul B B') (.cst c)), r, h => by
    simp only [splitG] at h
    split_ifs at h with hB
    obtain rfl := Option.some.inj h
    obtain ⟨rfl, -⟩ := hB
    exact ⟨by simp [UE.val], rfl⟩
  | .mul a b, r, h => by
    simp only [splitG] at h
    split_ifs at h with ha hb
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨v, hn⟩ := splitG_val b r' hr'
      refine ⟨by simp only [UE.val, v]; ring, ?_⟩
      simp only [UE.nodes, hn, List.append_nil]
      exact List.isEmpty_iff.mp ha
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨v, hn⟩ := splitG_val a r' hr'
      refine ⟨by simp only [UE.val, v]; ring, ?_⟩
      simp only [UE.nodes, hn, List.nil_append]
      exact List.isEmpty_iff.mp hb
  | .neg a, r, h => by
    simp only [splitG] at h
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v, hn⟩ := splitG_val a r' hr'
    exact ⟨by simp only [UE.val, v]; ring, by simp only [UE.nodes, hn]⟩
  | .x, r, h => by simp [splitG] at h
  | .cst _, r, h => by simp [splitG] at h
  | .add _ _, r, h => by simp [splitG] at h
  | .inv .x, r, h => by simp [splitG] at h
  | .inv (.cst _), r, h => by simp [splitG] at h
  | .inv (.mul _ _), r, h => by simp [splitG] at h
  | .inv (.neg _), r, h => by simp [splitG] at h
  | .inv (.inv _), r, h => by simp [splitG] at h
  | .inv (.root _ _), r, h => by simp [splitG] at h
  | .inv (.exp _), r, h => by simp [splitG] at h
  | .inv (.log _), r, h => by simp [splitG] at h
  | .inv (.atan _), r, h => by simp [splitG] at h
  | .inv (.add .x _), r, h => by simp [splitG] at h
  | .inv (.add (.cst _) _), r, h => by simp [splitG] at h
  | .inv (.add (.add _ _) _), r, h => by simp [splitG] at h
  | .inv (.add (.neg _) _), r, h => by simp [splitG] at h
  | .inv (.add (.inv _) _), r, h => by simp [splitG] at h
  | .inv (.add (.root _ _) _), r, h => by simp [splitG] at h
  | .inv (.add (.exp _) _), r, h => by simp [splitG] at h
  | .inv (.add (.log _) _), r, h => by simp [splitG] at h
  | .inv (.add (.atan _) _), r, h => by simp [splitG] at h
  | .inv (.add (.mul _ _) .x), r, h => by simp [splitG] at h
  | .inv (.add (.mul _ _) (.add _ _)), r, h => by simp [splitG] at h
  | .inv (.add (.mul _ _) (.mul _ _)), r, h => by simp [splitG] at h
  | .inv (.add (.mul _ _) (.neg _)), r, h => by simp [splitG] at h
  | .inv (.add (.mul _ _) (.inv _)), r, h => by simp [splitG] at h
  | .inv (.add (.mul _ _) (.root _ _)), r, h => by simp [splitG] at h
  | .inv (.add (.mul _ _) (.exp _)), r, h => by simp [splitG] at h
  | .inv (.add (.mul _ _) (.log _)), r, h => by simp [splitG] at h
  | .inv (.add (.mul _ _) (.atan _)), r, h => by simp [splitG] at h
  | .root _ _, r, h => by simp [splitG] at h
  | .exp _, r, h => by simp [splitG] at h
  | .log _, r, h => by simp [splitG] at h
  | .atan _, r, h => by simp [splitG] at h

lemma linB_val : ∀ (B : UE) (l : List (UE × ℚ)), linB B = some l →
    UE.val x ρ B = (l.map fun p ↦ (p.2 : E) * ρ p.1).sum ∧ (∀ p ∈ l, p.1 ∈ B.nodes)
  | .add a b, l, h => by
    simp only [linB, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨la, ha, lb, hb, rfl⟩ := h
    obtain ⟨va, na⟩ := linB_val a la ha
    obtain ⟨vb, nb⟩ := linB_val b lb hb
    refine ⟨by simp only [UE.val, va, vb, List.map_append, List.sum_append], fun p hp ↦ ?_⟩
    simp only [UE.nodes, List.mem_append]
    rcases List.mem_append.mp hp with h | h
    · exact Or.inl (na p h)
    · exact Or.inr (nb p h)
  | .neg a, l, h => by
    simp only [linB] at h
    obtain ⟨la, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨va, na⟩ := linB_val a la ha
    refine ⟨?_, fun p hp ↦ ?_⟩
    · simp only [UE.val, va, List.map_map]
      rw [show -(la.map fun p ↦ (p.2 : E) * ρ p.1).sum =
          ((-1 : ℚ) : E) * (la.map fun p ↦ (p.2 : E) * ρ p.1).sum by push_cast; ring,
        ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun p _ ↦ ?_
      simp only [Function.comp_apply]
      push_cast
      ring
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact na q hq
  | .mul (.cst c) a, l, h => by
    simp only [linB] at h
    obtain ⟨la, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨va, na⟩ := linB_val a la ha
    refine ⟨?_, fun p hp ↦ ?_⟩
    · simp only [UE.val, va, List.map_map]
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun p _ ↦ ?_
      simp only [Function.comp_apply]
      push_cast
      ring
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      simp only [UE.nodes, List.nil_append]
      exact na q hq
  | .log a, l, h => by
    simp only [linB, Option.some.injEq] at h
    subst h
    refine ⟨by simp [UE.val], fun p hp ↦ ?_⟩
    simp only [List.mem_singleton] at hp
    subst hp
    simp [UE.nodes]
  | .atan a, l, h => by
    simp only [linB, Option.some.injEq] at h
    subst h
    refine ⟨by simp [UE.val], fun p hp ↦ ?_⟩
    simp only [List.mem_singleton] at hp
    subst hp
    simp [UE.nodes]
  | .x, l, h => by simp [linB] at h
  | .cst _, l, h => by simp [linB] at h
  | .mul .x _, l, h => by simp [linB] at h
  | .mul (.add _ _) _, l, h => by simp [linB] at h
  | .mul (.mul _ _) _, l, h => by simp [linB] at h
  | .mul (.neg _) _, l, h => by simp [linB] at h
  | .mul (.inv _) _, l, h => by simp [linB] at h
  | .mul (.root _ _) _, l, h => by simp [linB] at h
  | .mul (.exp _) _, l, h => by simp [linB] at h
  | .mul (.log _) _, l, h => by simp [linB] at h
  | .mul (.atan _) _, l, h => by simp [linB] at h
  | .inv _, l, h => by simp [linB] at h
  | .root _ _, l, h => by simp [linB] at h
  | .exp _, l, h => by simp [linB] at h

/-- The sum over the list, grouped by three distinct nodes. -/
lemma sum_three (n1 n2 n3 : UE) (h12 : n1 ≠ n2) (h13 : n1 ≠ n3) (h23 : n2 ≠ n3) :
    ∀ l : List (UE × ℚ), (∀ p ∈ l, p.1 = n1 ∨ p.1 = n2 ∨ p.1 = n3) →
      (l.map fun p ↦ (p.2 : E) * ρ p.1).sum =
        (coefOf l n1 : E) * ρ n1 + (coefOf l n2 : E) * ρ n2 + (coefOf l n3 : E) * ρ n3
  | [], _ => by simp [coefOf]
  | p :: l, hl => by
    have ih := sum_three n1 n2 n3 h12 h13 h23 l fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, ih, coefOf, List.filter_cons]
    rcases hl p List.mem_cons_self with h | h | h
    · rw [h]
      simp only [decide_true, ite_true, List.map_cons, List.sum_cons, h12, h13, decide_false,
        ite_false, Bool.false_eq_true]
      push_cast
      ring
    · rw [h]
      simp only [decide_true, ite_true, List.map_cons, List.sum_cons, Ne.symm h12, h23,
        decide_false, ite_false, Bool.false_eq_true]
      push_cast
      ring
    · rw [h]
      simp only [decide_true, ite_true, List.map_cons, List.sum_cons, Ne.symm h13, Ne.symm h23,
        decide_false, ite_false, Bool.false_eq_true]
      push_cast
      ring

end Val

/-! ### The data (computed by the library, checked) -/

/-- The derivative of a primitive node as `(En, Ed)` (the form checked by `primChk`). -/
def primData (n : UE) : Option (Bool × UE × CPoly ℚ × CPoly ℚ) :=
  match n with
  | .atan u => (ratOf u).map fun ND ↦ (true, u,
      CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2) (CPoly.mul ND.1 (CPoly.deriv ND.2)),
      CPoly.add (CPoly.mul ND.1 ND.1) (CPoly.mul ND.2 ND.2))
  | .log u => (ratOf u).map fun ND ↦ (false, u,
      CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2) (CPoly.mul ND.1 (CPoly.deriv ND.2)),
      CPoly.mul ND.1 ND.2)
  | _ => none

/-- The greatest common divisor (trimmed). -/
def gcdC (p q : CPoly ℚ) : CPoly ℚ := trim (egcd p q).1

/-- The exact quotient. -/
def quoC (p q : CPoly ℚ) : CPoly ℚ := trim (divMod p q).1

/-- `En/Ed` in lowest terms: `(numerator, denominator)`. -/
def lowest (En Ed : CPoly ℚ) : CPoly ℚ × CPoly ℚ :=
  let g := gcdC En Ed
  (quoC En g, quoC Ed g)

/-- The least common multiple. -/
def lcmC (p q : CPoly ℚ) : CPoly ℚ := trim (CPoly.mul p (quoC q (gcdC p q)))

/-- The coefficient `i` of a `CPoly`. -/
def cf (p : CPoly ℚ) (i : ℕ) : ℚ := p.getD i 0

/-- The `3 × 3` determinant on `CPoly`s (as `S3C.det3` on their polynomials). -/
def det3c (N1 N2 N3 : CPoly ℚ) (i1 i2 i3 : ℕ) : ℚ :=
  cf N1 i1 * (cf N2 i2 * cf N3 i3 - cf N3 i2 * cf N2 i3) -
  cf N2 i1 * (cf N1 i2 * cf N3 i3 - cf N3 i2 * cf N1 i3) +
  cf N3 i1 * (cf N1 i2 * cf N2 i3 - cf N2 i2 * cf N1 i3)

lemma det3c_eq (N1 N2 N3 : CPoly ℚ) (i1 i2 i3 : ℕ) :
    S3C.det3 (toPoly N1) (toPoly N2) (toPoly N3) i1 i2 i3 = det3c N1 N2 N3 i1 i2 i3 := by
  simp only [S3C.det3, det3c, cf, coeff_toPoly]

/-- A nonzero minor (the first found). -/
def minor (N1 N2 N3 : CPoly ℚ) (n : ℕ) : Option (ℕ × ℕ × ℕ) :=
  (List.range n).findSome? fun i1 ↦ (List.range n).findSome? fun i2 ↦
    (List.range n).findSome? fun i3 ↦
      if i1 < i2 ∧ i2 < i3 ∧ det3c N1 N2 N3 i1 i2 i3 ≠ 0 then some (i1, i2, i3) else none

/-- Two coefficients of `P`, `Q` that are not proportional. -/
def wit (P Q : CPoly ℚ) : Option (ℕ × ℕ) :=
  (List.range (max P.length Q.length)).findSome? fun j1 ↦
    (List.range (max P.length Q.length)).findSome? fun j2 ↦
      if cf P j1 * cf Q j2 ≠ cf P j2 * cf Q j1 then some (j1, j2) else none

/-- **The checks** for the nodes `n₁, n₂, n₃` in this order (the coefficient of `n₃` nonzero). -/
structure Cert where
  d1 : Bool × UE × CPoly ℚ × CPoly ℚ
  d2 : Bool × UE × CPoly ℚ × CPoly ℚ
  d3 : Bool × UE × CPoly ℚ × CPoly ℚ
  L : CPoly ℚ
  N1 : CPoly ℚ
  N2 : CPoly ℚ
  N3 : CPoly ℚ
  i : ℕ × ℕ × ℕ
  k1 : ℚ
  k2 : ℚ
  k3 : ℚ
  gn : CPoly ℚ
  gd : CPoly ℚ
  j : ℕ × ℕ

/-- `M = k₁ N₁ + k₂ N₂ + k₃ N₃`. -/
def Cert.M (C : Cert) : CPoly ℚ :=
  CPoly.add (CPoly.add (CPoly.smul C.k1 C.N1) (CPoly.smul C.k2 C.N2)) (CPoly.smul C.k3 C.N3)

/-- The checks of a certificate. -/
def Cert.ok (C : Cert) : Bool :=
  primChk C.d1.1 C.d1.2.1 C.d1.2.2.1 C.d1.2.2.2 && primChk C.d2.1 C.d2.2.1 C.d2.2.2.1 C.d2.2.2.2 &&
  primChk C.d3.1 C.d3.2.1 C.d3.2.2.1 C.d3.2.2.2 && squarefreeCheck C.L &&
  isZero (CPoly.sub (CPoly.mul C.N1 C.d1.2.2.2) (CPoly.mul C.d1.2.2.1 C.L)) &&
  isZero (CPoly.sub (CPoly.mul C.N2 C.d2.2.2.2) (CPoly.mul C.d2.2.2.1 C.L)) &&
  isZero (CPoly.sub (CPoly.mul C.N3 C.d3.2.2.2) (CPoly.mul C.d3.2.2.1 C.L)) &&
  decide ((trim C.N1).length < (trim C.L).length) &&
  decide ((trim C.N2).length < (trim C.L).length) &&
  decide ((trim C.N3).length < (trim C.L).length) &&
  decide (det3c C.N1 C.N2 C.N3 C.i.1 C.i.2.1 C.i.2.2 ≠ 0) && decide (C.k3 ≠ 0) &&
  !isZero C.gd &&
  decide (cf (CPoly.mul C.gn C.L) C.j.1 * cf (CPoly.mul C.gd C.M) C.j.2 ≠
    cf (CPoly.mul C.gn C.L) C.j.2 * cf (CPoly.mul C.gd C.M) C.j.1)

/-- **The certificate** for the order `n₁, n₂, n₃` of the nodes (computed). -/
def mkCert (l : List (UE × ℚ)) (gnd : CPoly ℚ × CPoly ℚ) (n1 n2 n3 : UE) : Option Cert := do
  let d1 ← primData n1
  let d2 ← primData n2
  let d3 ← primData n3
  let r1 := lowest d1.2.2.1 d1.2.2.2
  let r2 := lowest d2.2.2.1 d2.2.2.2
  let r3 := lowest d3.2.2.1 d3.2.2.2
  let L := lcmC (lcmC r1.2 r2.2) r3.2
  let N1 := trim (CPoly.mul r1.1 (quoC L r1.2))
  let N2 := trim (CPoly.mul r2.1 (quoC L r2.2))
  let N3 := trim (CPoly.mul r3.1 (quoC L r3.2))
  let i ← minor N1 N2 N3 (trim L).length
  let k1 := coefOf l n1
  let k2 := coefOf l n2
  let k3 := coefOf l n3
  if k3 = 0 then none else
  let M := CPoly.add (CPoly.add (CPoly.smul k1 N1) (CPoly.smul k2 N2)) (CPoly.smul k3 N3)
  let j ← wit (CPoly.mul gnd.1 L) (CPoly.mul gnd.2 M)
  pure ⟨d1, d2, d3, L, N1, N2, N3, i, k1, k2, k3, gnd.1, gnd.2, j⟩

/-- **The decider** (*not elementary* only). -/
def s3D (e : UE) : Option Bool :=
  let ns := e.nodes.eraseDups
  if ns.length ≠ 3 then none else
  (splitG e).bind fun r ↦ (linB r.2.1).bind fun l ↦ (ratOf r.1).bind fun gnd ↦
  let n1 := ns.getD 0 (.cst 0)
  let n2 := ns.getD 1 (.cst 0)
  let n3 := ns.getD 2 (.cst 0)
  ([(n1, n2, n3), (n1, n3, n2), (n2, n3, n1)].findSome? fun o ↦
    (mkCert l gnd o.1 o.2.1 o.2.2).bind fun C ↦
      if C.ok && primNode C.d1.1 C.d1.2.1 = o.1 && primNode C.d2.1 C.d2.2.1 = o.2.1 &&
        primNode C.d3.1 C.d3.2.1 = o.2.2 && decide (o.1 ≠ o.2.1) && decide (o.1 ≠ o.2.2) &&
        decide (o.2.1 ≠ o.2.2) && decide (o.1 ∈ e.nodes) && decide (o.2.1 ∈ e.nodes) &&
        decide (o.2.2 ∈ e.nodes) &&
        e.nodes.all (fun n ↦ n = o.1 || n = o.2.1 || n = o.2.2) &&
        l.all (fun p ↦ p.1 = o.1 || p.1 = o.2.1 || p.1 = o.2.2) &&
        decide (C.k1 = coefOf l o.1) && decide (C.k2 = coefOf l o.2.1) &&
        decide (C.k3 = coefOf l o.2.2) && decide (ratOf r.1 = some (C.gn, C.gd)) &&
        decide (r.2.2 ≠ 0)
      then some C else none).bind fun C ↦
  if C.ok then some false else none

/-! ### Correctness -/

section Spec

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The derivative of a node of a certificate, over the common denominator. -/
lemma cert_deriv (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (e : UE)
    (hR : Realizes x ρ e) (d : Bool × UE × CPoly ℚ × CPoly ℚ) (L N : CPoly ℚ)
    (hd : primChk d.1 d.2.1 d.2.2.1 d.2.2.2 = true) (hm : primNode d.1 d.2.1 ∈ e.nodes)
    (hL : isZero L = false)
    (hx0 : isZero (CPoly.sub (CPoly.mul N d.2.2.2) (CPoly.mul d.2.2.1 L)) = true) :
    (ρ (primNode d.1 d.2.1))′ = aeval x (toPoly N) / aeval x (toPoly L) := by
  rw [prim_deriv d.1 d.2.1 d.2.2.1 d.2.2.2 hd hC x ρ hx e hR hm]
  have hEd : isZero d.2.2.2 = false := by
    unfold primChk at hd
    split at hd
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
      exact hd.1
    · cases hd
  have h0 : P x d.2.2.2 ≠ 0 := P_ne_zero hC x hx _ hEd
  have h1 : aeval x (toPoly L) ≠ 0 := P_ne_zero hC x hx _ hL
  have h3 := (isZero_iff _).mp hx0
  rw [toPoly_sub, sub_eq_zero, toPoly_mul, toPoly_mul] at h3
  have h4 := congrArg (aeval x) h3
  rw [map_mul, map_mul] at h4
  unfold P at h0 ⊢
  rw [div_eq_div_iff h0 h1]
  linear_combination -h4

/-- **`s3D` is correct**: its answer (*not elementary*) is the decision for the value of `e`. -/
theorem s3D_spec (e : UE) (ans : Bool) (h : s3D e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold s3D at h
  dsimp only at h
  split_ifs at h with hlen
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨gnd, hgnd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨C, hCf, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain rfl := Option.some.inj h
  obtain ⟨o, -, ho⟩ := List.exists_of_findSome?_eq_some hCf
  obtain ⟨C0, -, hC0⟩ := Option.bind_eq_some_iff.mp ho
  split_ifs at hC0 with hcond
  obtain rfl := Option.some.inj hC0
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hp1⟩, hp2⟩, hp3⟩, h12⟩, h13⟩, h23⟩, hm1⟩, hm2⟩, hm3⟩, hall⟩, hlall⟩,
    hk1⟩, hk2⟩, hk3⟩, hg⟩, hc⟩ := hcond
  unfold Cert.ok at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hsq⟩, hx1⟩, hx2⟩, hx3⟩, hl1⟩, hl2⟩, hl3⟩, hdet⟩, hk30⟩,
    hgd⟩, hwit⟩ := hok
  have hsqL : Squarefree (toPoly C0.L) := squarefreeCheck_sound hsq
  have hL0 : isZero C0.L = false := by
    rcases hz : isZero C0.L
    · rfl
    · exact absurd ((isZero_iff _).mp hz) hsqL.ne_zero
  set t1 := ρ o.1 with ht1
  set t2 := ρ o.2.1 with ht2
  set t3 := ρ o.2.2 with ht3
  have hm1' : primNode C0.d1.1 C0.d1.2.1 ∈ e.nodes := by rw [hp1]; exact hm1
  have hm2' : primNode C0.d2.1 C0.d2.2.1 ∈ e.nodes := by rw [hp2]; exact hm2
  have hm3' : primNode C0.d3.1 C0.d3.2.1 ∈ e.nodes := by rw [hp3]; exact hm3
  have hd1 : t1′ = aeval x (toPoly C0.N1) / aeval x (toPoly C0.L) := by
    rw [ht1, ← hp1]; exact cert_deriv hC x ρ hx e hR C0.d1 C0.L C0.N1 hc1 hm1' hL0 hx1
  have hd2 : t2′ = aeval x (toPoly C0.N2) / aeval x (toPoly C0.L) := by
    rw [ht2, ← hp2]; exact cert_deriv hC x ρ hx e hR C0.d2 C0.L C0.N2 hc2 hm2' hL0 hx2
  have hd3 : t3′ = aeval x (toPoly C0.N3) / aeval x (toPoly C0.L) := by
    rw [ht3, ← hp3]; exact cert_deriv hC x ρ hx e hR C0.d3 C0.L C0.N3 hc3 hm3' hL0 hx3
  have hgen : ∀ z : E, z ∈ adjoin Kc ({x, t1, t2, t3} : Set E) := by
    intro z
    refine adjoin_le_iff.mpr ?_ (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (by simp)
    · rcases hall s hs with (rfl | rfl) | rfl
      · exact subset_adjoin Kc _ (by simp [ht1])
      · exact subset_adjoin Kc _ (by simp [ht2])
      · exact subset_adjoin Kc _ (by simp [ht3])
  -- the value
  obtain ⟨hv, -⟩ := splitG_val x ρ e r hr
  obtain ⟨hvB, -⟩ := linB_val x ρ r.2.1 l hl
  have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦ P_ne_zero hC x hx q hq
  rw [hgnd] at hg
  obtain rfl := Option.some.inj hg
  have hvg := ratOf_val x ρ hP r.1 _ hgnd
  have hB3 := sum_three ρ o.1 o.2.1 o.2.2 h12 h13 h23 l fun p hp ↦ by
    rcases hlall p hp with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rw [← hk1, ← hk2, ← hk3, ← hvB] at hB3
  have hval : UE.val x ρ e = (aeval x (toPoly C0.gn) / aeval x (toPoly C0.gd)) /
      (((C0.k1 : E) * t1 + C0.k2 * t2 + C0.k3 * t3) * ((C0.k1 : E) * t1 + C0.k2 * t2 + C0.k3 * t3) +
        r.2.2) := by
    rw [hv, hvg, hB3]
    simp only [P, div_eq_mul_inv, ht1, ht2, ht3]
  have hM : toPoly C0.M = Polynomial.C C0.k1 * toPoly C0.N1 + Polynomial.C C0.k2 * toPoly C0.N2 +
      Polynomial.C C0.k3 * toPoly C0.N3 := by
    simp only [Cert.M, toPoly_add, toPoly_smul]
  have hwit' : (toPoly C0.gn * toPoly C0.L).coeff C0.j.1 *
      (toPoly C0.gd * (Polynomial.C C0.k1 * toPoly C0.N1 + Polynomial.C C0.k2 * toPoly C0.N2 +
        Polynomial.C C0.k3 * toPoly C0.N3)).coeff C0.j.2 ≠
      (toPoly C0.gn * toPoly C0.L).coeff C0.j.2 *
      (toPoly C0.gd * (Polynomial.C C0.k1 * toPoly C0.N1 + Polynomial.C C0.k2 * toPoly C0.N2 +
        Polynomial.C C0.k3 * toPoly C0.N3)).coeff C0.j.1 := by
    rw [← hM, ← toPoly_mul, ← toPoly_mul, coeff_toPoly, coeff_toPoly, coeff_toPoly, coeff_toPoly]
    exact hwit
  have hgd0 : toPoly C0.gd ≠ 0 := fun h0 ↦ by
    rw [(isZero_iff _).mpr h0] at hgd
    cases hgd
  have key := S3C.s3_not_elem hC x t1 t2 t3 hx (toPoly C0.L) (toPoly C0.N1) (toPoly C0.N2)
    (toPoly C0.N3) hsqL (degree_lt_of_trim_length_lt hl1) (degree_lt_of_trim_length_lt hl2)
    (degree_lt_of_trim_length_lt hl3) hd1 hd2 hd3 C0.i.1 C0.i.2.1 C0.i.2.2
    (by rw [det3c_eq]; exact hdet) hgen C0.k1 C0.k2 C0.k3 hk30 r.2.2 hc (toPoly C0.gn)
    (toPoly C0.gd) hgd0 C0.j.1 C0.j.2 hwit'
  rw [hval]
  exact ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h key⟩

lemma s3D_ok : UOK s3D := fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
  s3D_spec e ans h hC x ρ hx hR hG

end Spec

/-! ### The route -/

/-- **The conic of the arcsine read on a line, then `s3D`.** -/
def asnS3 (e : UE) : Option Bool := (s3D e).orElse fun _ ↦ asnDC (RNG.rnRun (dzRun s3D)) e

lemma asnS3_ok : UOK asnS3 := s3D_ok.orElse (asnDC_ok _ (RNG.rnRun_ok _ (dzRun_ok _ s3D_ok)))

/-- **`asnS3` is correct**, in every differential field generated over its constants by `x` and
values realizing the nodes. -/
theorem asnS3_spec (e : UE) (ans : Bool) (h : asnS3 e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  asnS3_ok e ans h Kc E hC hconst x ρ hx hR hG

/-- The primitive nodes of a term. -/
def primCount (B : UE) : ℕ :=
  (B.nodes.eraseDups.filter fun n ↦ match n with
    | .log _ | .atan _ => true
    | _ => false).length

/-- A subterm `(B·B + c)⁻¹` with at least three primitives in `B`. -/
def hasSq3 : UE → Bool
  | .inv (.add (.mul B B') (.cst c)) =>
    decide (B = B') && decide (c ≠ 0) && decide (3 ≤ primCount B)
  | .add a b | .mul a b => hasSq3 a || hasSq3 b
  | .neg a | .inv a => hasSq3 a
  | _ => false

/-- **When to try `asnS3`** (the tool's choice): such a subterm, logarithms and arctangents only
beside square roots. -/
def asnS3Gate (e : UE) : Bool :=
  hasSq3 e && e.nodes.all fun n ↦ match n with
    | .log _ | .atan _ => true
    | .root 2 _ => true
    | _ => false

end S3

end Uni
