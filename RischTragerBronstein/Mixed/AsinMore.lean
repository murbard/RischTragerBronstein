import RischTragerBronstein.Mixed.AsinTrigSub
import RischTragerBronstein.Mixed.UnifiedLogDeriv

/-!
# Integration by parts in the variable, checked formally (a145)

After the change of variable `x = (sin u − q)/p` of a140 (`Mixed/AsinTrigSub.lean`) an integrand
`g(x) asin(L)` becomes `u · A + B` with `A`, `B` in the field of the exponential nodes
(`T = exp(i u)`, `exp(sin u)`, `exp(i sin u)`, …): `eˣ sin x asin x` has the three exponential
nodes `T`, `exp(S)`, `exp(i S)` (`S = sin u`) and `u` outside them — a fourth level, outside every
`Tower.decide3` shape. When `A` has an antiderivative `G` in the field of the nodes,

  `u A + B = (G u)′ + (B − G)`,

so `∫ (u A + B)` is elementary iff `∫ (B − G)` is, and `B − G` has `u` only inside the nodes
(a133's `tqChain`, two exponentials over `ℚ(i)(T)`). More generally for the top power `uᵏ`.

* `IB.zeroNF`: a formal zero test (`LD.nf`, the Laurent normal form over the atoms `x` and the
  nodes with the relations of the roots of constants), `zeroNF_val`.
* `IB.stepChk e G dG R k`: `e ≡ dG · xᵏ + R` formally, `dG = dUE G`, the nodes of `G`, `R` among
  those of `e`; the rest `stepRest G R k = R − k G xᵏ⁻¹` (`step_val`: `val e = (G xᵏ)′ + val rest`).
* `IB.ibpRed P n e`: steps proposed by `P` (untrusted; `IB.prop`, linear algebra over `ℚ` on the
  Laurent normal forms), each checked; **`ibpRed_spec`**.
* `IB.ibpX P D e`: `D` on the last rest, padded with `0 · n` for the nodes `n` of `e` (so the field
  generated is the same); **`ibpX_ok : UOK D → UOK (ibpX P D)`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

namespace IB

/-- `xᵏ`. -/
def xpow : ℕ → UE
  | 0 => .cst 1
  | k + 1 => .mul (xpow k) .x

lemma xpow_nodes : ∀ k, (xpow k).nodes = []
  | 0 => rfl
  | k + 1 => by simp [xpow, UE.nodes, xpow_nodes k]

lemma xpow_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) :
    ∀ k, UE.val x ρ (xpow k) = x ^ k
  | 0 => by simp [xpow, UE.val]
  | k + 1 => by simp only [xpow, UE.val, xpow_val x ρ k, pow_succ]

/-- The formal zero test over the atoms `A`. -/
def zeroNF (A : List UE) (t : UE) : Bool :=
  match LD.nf A (LD.nzA A) (LD.relA A (LD.nzA A)) t with
  | some r => decide (LD.clean (LD.relA A (LD.nzA A)) r.1 = [])
  | none => false

/-- One step: `e ≡ dG · xᵏ + R` formally, the nodes of `G` and `R` among those of `e`. -/
def stepChk (e G dG R : UE) (k : ℕ) : Bool :=
  G.nodes.all (fun s ↦ decide (s ∈ e.nodes)) && R.nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
    zeroNF (.x :: e.nodes) (.add e (.neg (.add (.mul dG (xpow k)) R)))

/-- The rest `R − k G xᵏ⁻¹`. -/
def stepRest (G R : UE) (k : ℕ) : UE := .add R (.neg (.mul (.mul (.cst k) G) (xpow (k - 1))))

/-- **The reduction**: while `P` proposes a step `(G, R, k)`, check it and continue with the rest. -/
def ibpRed (P : UE → Option (UE × UE × ℕ)) : ℕ → UE → Option UE
  | 0, e => some e
  | n + 1, e =>
    match P e with
    | none => some e
    | some (G, R, k) =>
      match dUE G with
      | some dG => if stepChk e G dG R k then ibpRed P n (stepRest G R k) else none
      | none => none

/-- `e'` with `0 · s` added for every node `s` of `e`. -/
def pad (e e' : UE) : UE := e.nodes.foldr (fun s acc ↦ .add acc (.mul (.cst 0) s)) e'

/-- **Integration by parts in `x`, then `D`.** -/
def ibpX (P : UE → Option (UE × UE × ℕ)) (D : UE → Option Bool) (e : UE) : Option Bool :=
  match ibpRed P 4 e with
  | some e' => if e' = e then none else D (pad e e')
  | none => none


/-! ### The proposal (untrusted: every step is checked by `stepChk`) -/

namespace PR

/-- Laurent terms: exponent vectors over the atoms, coefficients. -/
abbrev LT := List (List ℤ × ℚ)

def trimZ (v : List ℤ) : List ℤ := (v.reverse.dropWhile (· == 0)).reverse

def addV : List ℤ → List ℤ → List ℤ
  | [], w => w
  | v, [] => v
  | a :: v, b :: w => (a + b) :: addV v w

def getV (v : List ℤ) (j : ℕ) : ℤ := v.getD j 0

def setV (v : List ℤ) (j : ℕ) (a : ℤ) : List ℤ :=
  (List.range (max v.length (j + 1))).map fun i ↦ if i = j then a else v.getD i 0

def insT (t : List ℤ × ℚ) : LT → LT
  | [] => if t.2 = 0 then [] else [t]
  | s :: r =>
    if s.1 = t.1 then (if s.2 + t.2 = 0 then r else (s.1, s.2 + t.2) :: r) else s :: insT t r

def mergeL (l : LT) : LT := l.foldl (fun acc t ↦ insT t acc) []

/-- A root of a nonzero rational constant: `(n, c)`. -/
def rc (A : List UE) (j : ℕ) : Option (ℕ × ℚ) :=
  match A.getD j (.cst 0) with
  | .root n (.cst c) => if 0 < n ∧ c ≠ 0 then some (n, c) else none
  | _ => none

/-- Exponents of the roots of constants reduced to `0 ≤ e < n`. -/
def normT (A : List UE) (t : List ℤ × ℚ) : List ℤ × ℚ :=
  let r := (List.range t.1.length).foldl (fun (acc : List ℤ × ℚ) j ↦
    match rc A j with
    | some (n, c) =>
      let ej := getV acc.1 j
      let q := Int.ediv ej n
      (setV acc.1 j (Int.emod ej n), acc.2 * c ^ q)
    | none => acc) t
  (trimZ r.1, r.2)

def lterm (A : List UE) (r : LD.Pol × List ℕ) : LT :=
  mergeL (r.1.map fun t ↦
    normT A (addV (t.1.map Int.ofNat) (r.2.map fun a ↦ -(Int.ofNat a)), t.2))

def mulLT (A : List UE) (p q : LT) : LT :=
  mergeL (p.flatMap fun s ↦ q.map fun t ↦ normT A (addV s.1 t.1, s.2 * t.2))

def scaleLT (c : ℚ) (p : LT) : LT := if c = 0 then [] else p.map fun t ↦ (t.1, c * t.2)

def addLT (p q : LT) : LT := mergeL (p ++ q)

def nfL (A : List UE) (e : UE) : Option LT :=
  (LD.nf A (LD.nzA A) (LD.relA A (LD.nzA A)) e).map (lterm A)

/-- `aᵐ`, `m ∈ ℤ`. -/
def powU (a : UE) (m : ℤ) : UE :=
  let p := (List.range m.natAbs).foldl (fun acc _ ↦ UE.mul acc a) (.cst 1)
  if m < 0 then .inv p else p

def monU (A : List UE) (v : List ℤ) : UE :=
  (List.range v.length).foldl (fun acc j ↦
    if getV v j = 0 then acc else .mul acc (powU (A.getD j (.cst 0)) (getV v j))) (.cst 1)

def ueOf (A : List UE) (l : LT) : UE :=
  l.foldl (fun acc t ↦ .add acc (.mul (.cst t.2) (monU A t.1))) (.cst 0)

/-- Gaussian elimination over `ℚ`: a solution of `M c = b` (free unknowns zero). -/
def gaussSolve (rows : Array (Array ℚ)) (n : ℕ) : Option (Array ℚ) := Id.run do
  -- each row has `n + 1` entries, the last the right-hand side
  let mut m := rows
  let mut piv : Array (ℕ × ℕ) := #[]
  let mut r := 0
  for c in [0:n] do
    if r < m.size then
      match (List.range (m.size - r)).find? (fun i ↦ (m[r + i]!)[c]! != 0) with
      | none => pure ()
      | some i =>
        let tmp := m[r + i]!
        m := (m.set! (r + i) m[r]!).set! r tmp
        let pr := m[r]!
        let pv := pr[c]!
        let pr := pr.map (· / pv)
        m := m.set! r pr
        for i2 in [0:m.size] do
          if i2 != r then
            let f := (m[i2]!)[c]!
            if f != 0 then
              m := m.set! i2 ((List.range (n + 1)).toArray.map fun j ↦ (m[i2]!)[j]! - f * pr[j]!)
        piv := piv.push (r, c)
        r := r + 1
  -- consistency
  for i in [r:m.size] do
    if (m[i]!)[n]! != 0 then return none
  let mut sol : Array ℚ := Array.replicate n 0
  for p in piv do
    sol := sol.set! p.2 ((m[p.1]!)[n]!)
  return some sol

/-- The candidates: the exponent vectors of `Ak`, shifted by `−2 … 2` in the exponentials whose
logarithmic derivative is constant, every residue of the roots of constants. -/
def cands (A : List UE) (vl : List ℕ) (rcs : List (ℕ × ℕ)) (Ak : LT) : List (List ℤ) :=
  let shifts : List (List ℤ → List (List ℤ)) :=
    (vl.map fun j v ↦ ([-2, -1, 0, 1, 2] : List ℤ).map fun s ↦ setV v j (getV v j + s)) ++
    (rcs.map fun jn v ↦ (List.range jn.2).map fun r ↦ setV v jn.1 (Int.ofNat r))
  let base := (Ak.map fun t ↦ trimZ t.1).dedup
  ((shifts.foldl (fun acc f ↦ acc.flatMap f) base).map trimZ).dedup

/-- **An antiderivative `G` of `Ak` with constant coefficients on the monomials of the nodes.** -/
def solveG (A : List UE) (Ak : LT) : Option UE := do
  let idx := (List.range A.length).filter fun j ↦ j ≠ 0 &&
    (LD.aIdx (A.getD j (.cst 0)) A == some j)
  let etas : List (ℕ × LT) := idx.filterMap fun j ↦
    match A.getD j (.cst 0) with
    | .exp a => ((dUE a).bind (nfL A)).map fun l ↦ (j, l)
    | _ => none
  if etas.any (fun p ↦ p.2.any fun t ↦ getV t.1 0 ≠ 0) then none
  let rcs : List (ℕ × ℕ) := idx.filterMap fun j ↦ (rc A j).map fun p ↦ (j, p.1)
  let isC : List ℤ → Bool := fun v ↦
    (List.range v.length).all fun j ↦ getV v j = 0 || (rc A j).isSome
  let vl := (etas.filter fun p ↦ p.2.all fun t ↦ isC t.1).map (·.1)
  let ok : List ℤ → Bool := fun v ↦ (List.range v.length).all fun j ↦
    getV v j = 0 || (rc A j).isSome || (etas.any fun p ↦ p.1 = j)
  if !(Ak.all fun t ↦ ok t.1) then none
  let cs := (cands A vl rcs Ak).filter ok
  if cs.length > 300 then none
  let dm : List LT := cs.map fun v ↦
    mulLT A (etas.foldl (fun acc p ↦ addLT acc (scaleLT (getV v p.1 : ℚ) p.2)) []) [(v, 1)]
  let mons : List (List ℤ) := ((Ak ++ dm.flatten).map (·.1)).dedup
  let coef : LT → List ℤ → ℚ := fun l m ↦ (l.find? (fun t ↦ t.1 = m)).elim 0 (·.2)
  let rows : Array (Array ℚ) := mons.toArray.map fun m ↦
    ((dm.map fun l ↦ coef l m) ++ [coef Ak m]).toArray
  let sol ← gaussSolve rows cs.length
  pure (ueOf A ((cs.zip sol.toList).filterMap fun p ↦ if p.2 = 0 then none else some (p.1, p.2)))

/-- **The proposal**: the top power `xᵏ` (`k ≥ 1`) of `x` outside the nodes, its coefficient
integrated by `solveG`, the rest. -/
def prop (e : UE) : Option (UE × UE × ℕ) := do
  let A := UE.x :: e.nodes
  let L ← nfL A e
  let k := L.foldl (fun m t ↦ max m (getV t.1 0)) 0
  if k ≤ 0 then none
  if L.any (fun t ↦ getV t.1 0 < 0) then none
  let Ak : LT := (L.filter fun t ↦ getV t.1 0 = k).map fun t ↦ (trimZ (setV t.1 0 0), t.2)
  let Rt : LT := L.filter fun t ↦ getV t.1 0 < k
  let G ← solveG A Ak
  pure (G, ueOf A Rt, k.toNat)

end PR

/-! ### Correctness -/

lemma self_mem_nodes : ∀ (e s : UE), s ∈ e.nodes → s ∈ s.nodes
  | .x, s, hs => by cases hs
  | .cst _, s, hs => by cases hs
  | .add a b, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · exact self_mem_nodes a s h
    · exact self_mem_nodes b s h
  | .mul a b, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · exact self_mem_nodes a s h
    · exact self_mem_nodes b s h
  | .neg a, s, hs => self_mem_nodes a s hs
  | .inv a, s, hs => self_mem_nodes a s hs
  | .root n a, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · exact self_mem_nodes a s h
    · rw [List.mem_singleton.mp h]; simp [UE.nodes]
  | .exp a, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · exact self_mem_nodes a s h
    · rw [List.mem_singleton.mp h]; simp [UE.nodes]
  | .log a, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · exact self_mem_nodes a s h
    · rw [List.mem_singleton.mp h]; simp [UE.nodes]
  | .atan a, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · exact self_mem_nodes a s h
    · rw [List.mem_singleton.mp h]; simp [UE.nodes]

lemma pad_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (e' : UE) :
    ∀ L : List UE, UE.val x ρ (L.foldr (fun s acc ↦ .add acc (.mul (.cst 0) s)) e') =
      UE.val x ρ e'
  | [] => rfl
  | s :: L => by simp [UE.val, pad_val x ρ e' L]

lemma pad_nodes (e' : UE) : ∀ L : List UE, ∀ r,
    r ∈ (L.foldr (fun s acc ↦ .add acc (.mul (.cst 0) s)) e').nodes ↔
      r ∈ e'.nodes ∨ ∃ s ∈ L, r ∈ s.nodes
  | [] => by simp
  | s :: L => by
    intro r
    simp only [List.foldr_cons, UE.nodes, List.nil_append, List.mem_append, pad_nodes e' L r,
      List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)

section Sem

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)

lemma zeroNF_val {e : UE} (hR : Realizes x ρ e) (hx : x′ = 1) (t : UE)
    (h : zeroNF (.x :: e.nodes) t = true) : UE.val x ρ t = 0 := by
  set A : List UE := .x :: e.nodes
  have hmemA : ∀ i, A.getD i (.cst 0) = .cst 0 ∨ A.getD i (.cst 0) ∈ A := by
    intro i
    by_cases hl : i < A.length
    · right
      rw [List.getD_eq_getElem _ _ hl]
      exact List.getElem_mem hl
    · left
      exact List.getD_eq_default _ _ (by omega)
  have hf : ∀ i, LD.nzA A i = true → LD.gA x ρ A i ≠ 0 := by
    intro i hi
    rcases hmemA i with h0 | h0
    · simp only [LD.nzA, h0] at hi
      simp [LD.nzAt] at hi
    · refine nzAt_ne x ρ hR hx _ ?_ hi
      simpa [A] using h0
  have hrl : LD.RelOK (LD.gA x ρ A) (LD.relA A (LD.nzA A)) := by
    intro i n c m h hn
    obtain ⟨a, hu, hv⟩ := LD.rootRel_val x ρ A _ hf _ n c m h
    have hmem : UE.root n a ∈ e.nodes := by
      rcases hmemA i with h0 | h0
      · rw [h0] at hu
        cases hu
      · rw [hu] at h0
        rcases List.mem_cons.mp h0 with h0 | h0
        · cases h0
        · exact h0
    simp only [LD.gA, hu, UE.val]
    rw [hR.1 n a hmem, hv]
  unfold zeroNF at h
  split at h
  · next r hr =>
    obtain ⟨-, v⟩ := LD.nf_val x ρ A _ _ hf hrl t r hr
    have hc := LD.pev_clean (LD.gA x ρ A) _ hrl r.1
    rw [decide_eq_true_eq.mp h, LD.pev_nil] at hc
    rw [v, ← hc, zero_mul]
  · cases h

/-- **One step**: `val e = (G xᵏ)′ + val (R − k G xᵏ⁻¹)`. -/
lemma step_val {e : UE} (hR : Realizes x ρ e) (hx : x′ = 1) (G dG R : UE) (k : ℕ)
    (hd : dUE G = some dG) (h : stepChk e G dG R k = true) :
    UE.val x ρ e = (UE.val x ρ G * x ^ k)′ + UE.val x ρ (stepRest G R k) := by
  simp only [stepChk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hG, -⟩, hz⟩ := h
  have h0 := zeroNF_val x ρ hR hx _ hz
  have hdv := dUE_val x ρ hR hx G dG hG hd
  simp only [UE.val, xpow_val] at h0
  simp only [stepRest, UE.val, xpow_val]
  rw [Derivation.leibniz, Derivation.leibniz_pow, hx, ← hdv]
  rcases k with _ | k
  · simp only [smul_eq_mul, pow_zero, Nat.cast_zero, zero_mul, mul_one, zero_tsub, neg_zero,
      add_zero, mul_zero, zero_smul]
    linear_combination h0
  · simp only [smul_eq_mul, Nat.cast_succ, Nat.add_sub_cancel, mul_one]
    push_cast
    linear_combination h0

/-- **The reduction is correct**: the nodes of the result are nodes of `e`, and `val e` is a
derivative plus the value of the result. -/
theorem ibpRed_spec (P : UE → Option (UE × UE × ℕ)) (hx : x′ = 1) :
    ∀ (n : ℕ) (e e' : UE), ibpRed P n e = some e' → Realizes x ρ e →
      (∀ s ∈ e'.nodes, s ∈ e.nodes) ∧ ∃ H : E, UE.val x ρ e = H′ + UE.val x ρ e'
  | 0, e, e', h, _ => by
    obtain rfl := Option.some.inj h
    exact ⟨fun _ hs ↦ hs, 0, by simp⟩
  | n + 1, e, e', h, hR => by
    unfold ibpRed at h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨fun _ hs ↦ hs, 0, by simp⟩
    · next G R k _ =>
      split at h
      · next dG hd =>
        split_ifs at h with hc
        have hsub : ∀ s ∈ (stepRest G R k).nodes, s ∈ e.nodes := by
          have hc' := hc
          simp only [stepChk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc'
          intro s hs
          simp only [stepRest, UE.nodes, xpow_nodes, List.append_nil, List.nil_append,
            List.mem_append] at hs
          rcases hs with hs | hs
          · exact hc'.1.2 s hs
          · exact hc'.1.1 s hs
        have hR' : Realizes x ρ (stepRest G R k) := realizes_mono hsub hR
        obtain ⟨h1, H, hH⟩ := ibpRed_spec P hx n _ e' h hR'
        refine ⟨fun s hs ↦ hsub s (h1 s hs), UE.val x ρ G * x ^ k + H, ?_⟩
        rw [step_val x ρ hR hx G dG R k hd hc, hH, map_add]
        ring
      · cases h

end Sem

/-- **Integration by parts, then `D`, is correct** for every proposal function `P`. -/
theorem ibpX_ok (P : UE → Option (UE × UE × ℕ)) (D : UE → Option Bool) (hD : UOK D) :
    UOK (ibpX P D) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold ibpX at h
  split at h
  · next e' he' =>
    split_ifs at h with hee
    obtain ⟨hsub, H, hH⟩ := ibpRed_spec x ρ P hx 4 e e' he' hR
    have hpn : ∀ r ∈ (pad e e').nodes, r ∈ e.nodes := by
      intro r hr
      rcases (pad_nodes e' e.nodes r).mp hr with hr | ⟨s, hs, hr⟩
      · exact hsub r hr
      · exact nodes_sub e s hs r hr
    have hR' : Realizes x ρ (pad e e') := realizes_mono hpn hR
    have hG' : Gen K x ρ (pad e e') := by
      intro z
      exact gen_mono hG (pad e e').nodes (fun s hs ↦ (pad_nodes e' e.nodes s).mpr
        (Or.inr ⟨s, hs, self_mem_nodes e s hs⟩)) (insert x (ρ '' {t | t ∈ (pad e e').nodes}))
        (Set.mem_insert _ _) (fun s hs ↦ Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩) z
    rw [hD _ ans h K F hC hconst x ρ hx hR' hG', pad, pad_val, hH, add_comm,
      hasElementaryIntegral_add_iff_left (hasElementaryIntegral_of_deriv H)]
  · cases h

end IB

end Uni

/-! ## A logarithm of the variable on top of one hyperexponential (`primHexp`)

a140's arcsine products with a quotient (`cos x asin x/(2 + sin x)`, `tan x asin x`) read, after
`x = sin u` and `T = exp(i u)` the variable, as rational functions of `T`, `t = exp(i sin u)` and
`u`. a133's `tqFor1` takes the tower `ℚ(i)(T)(θ)(t)` (`hexpPrim`, `θ = i u` under the
exponential): the quotient by a polynomial in `t` is then at the top, and the decision takes
10–20 s and more. Here the exponential is at the bottom and the logarithm `θ` of `T` on top
(`primHexp`, `θ = log U`, `U = T`, `θ′ = 1/T`): the shape a136 used for `tqChainQ`. -/

namespace Tower

open Differential CPoly GenAnti

variable {R : Type} [Field R] [DecidableEq R] [CharZero R] [Differential R]
variable [HasNatTest R] [HasRatRoots R]
variable {L : Type} [Field L] [Differential L]

/-- The code of `W = 1/x` at the level `R(x)(t₁)`. -/
def wInvX : GFrac (GFrac R) := ([([1], [0, 1])], [([1], [1])])

/-- The code of `U = x`. -/
def uX : GFrac (GFrac R) := ([([0, 1], [1])], [([1], [1])])

set_option maxHeartbeats 1600000 in
/-- **A hyperexponential `t₁` over `R(x)` and the logarithm `t₂ = log x` on top**, in any
differential field: the tree decision of the shape `primHexp` with `U = x`, `W = 1/x`. -/
theorem decide3_primHexpX_spec (h0 : ∀ r : R, r′ = 0) (Hn Hd μ : CPoly R)
    (hc : (Tower3Spec.primHexp Hn Hd μ wInvX uX).certs = true)
    (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (ht₁ : t₁′ = eval₂ ι x (toPoly Hn) / eval₂ ι x (toPoly Hd) * t₁)
    (ht₂ : t₂′ = x⁻¹) (h₁ : t₁ ≠ 0)
    (gen : ∀ z : L, z ∈ Subfield.closure (({x, t₁, t₂} : Set L) ∪ {c : L | c′ = 0}))
    (cs : ℕ → R) (e : ME) :
    HasElementaryIntegral (e.ev (envEE ι x t₁ t₂ cs)) ↔
      decide3 (.primHexp Hn Hd μ wInvX uX) cs e = true := by
  classical
  letI iK₁ : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
  have hc' := hc
  simp only [Tower3Spec.certs, Bool.and_eq_true, Bool.not_eq_true'] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩, -⟩ := hc'
  obtain ⟨T, e1, e2, e3, e4⟩ : ∃ T : TowerReal R
      (C (algebraMap R[X] (RatFunc R) (toPoly Hn) / algebraMap R[X] (RatFunc R) (toPoly Hd)) * X)
      (C (val₂ (RatFunc R) (RatFunc (RatFunc R)) (wInvX (R := R)))) L,
      T.ι = ι ∧ T.x = x ∧ T.t₁ = t₁ ∧ T.t₂ = t₂ := by
    refine exists_towerReal h0 _ _ ι x t₁ t₂ hι hx (fun inj₁ ↦ ?_) (fun inj₁ inj₂ ↦ ?_)
      (Or.inr ⟨_, rfl, h₁, tr2_hexp h0 Hn Hd μ (ne_zero_of_isZero_false h1)
        (ne_zero_of_isZero_false h2) (coprimeCheck_sound h3) h4⟩)
      (Or.inl ⟨_, rfl, W_not_deriv_hexp h0 Hn Hd μ (ne_zero_of_isZero_false h1)
        (ne_zero_of_isZero_false h2) (coprimeCheck_sound h3) h4 wInvX h5 h6⟩) gen
    · rw [eval₂_mul, eval₂_C, eval₂_X, map_div₀, liftT_algebraMap, liftT_algebraMap]
      exact ht₁
    · rw [eval₂_C, ht₂]
      simp only [val₂, val₁, wInvX, polyVal, map_div₀, liftT_algebraMap, eval₂_add, eval₂_C,
        eval₂_mul, eval₂_X, eval₂_zero, mul_zero, add_zero, CPoly.toPoly_cons, CPoly.toPoly_nil,
        map_one, eval₂_one, one_div]
      simp [liftT_X]
  have key := decide3_spec_real h0 _ hc T cs e
  rw [e1, e2, e3, e4] at key
  exact key

end Tower

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

namespace TQP

/-- Atoms `1` and `2` exchanged. -/
def swap12 : ME → ME
  | .atom 1 => .atom 2
  | .atom 2 => .atom 1
  | .atom i => .atom i
  | .cst q => .cst q
  | .add a b => .add (swap12 a) (swap12 b)
  | .mul a b => .mul (swap12 a) (swap12 b)
  | .neg a => .neg (swap12 a)
  | .inv a => .inv (swap12 a)

/-- The exchange of `1` and `2` on indices. -/
def sw (i : ℕ) : ℕ := if i = 1 then 2 else if i = 2 then 1 else i

lemma swap12_ev {L : Type*} [Field L] [Differential L] [CharZero L] (g : ℕ → L) :
    ∀ t : ME, (swap12 t).ev g = t.ev (fun i ↦ g (sw i))
  | .atom i => by
    rcases i with _ | _ | _ | i <;> simp [swap12, ME.ev, sw]
  | .cst q => rfl
  | .add a b => by simp only [swap12, ME.ev, swap12_ev g a, swap12_ev g b]
  | .mul a b => by simp only [swap12, ME.ev, swap12_ev g a, swap12_ev g b]
  | .neg a => by simp only [swap12, ME.ev, swap12_ev g a]
  | .inv a => by simp only [swap12, ME.ev, swap12_ev g a]

/-- The shape `primHexp` for `t₁′ = (Gn/Gd) t₁` and `θ = log v` on top. -/
def tqSpP {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] (G : CPoly (NFC.NF f) × CPoly (NFC.NF f)) :
    Tower.Tower3Spec (NFC.NF f) :=
  .primHexp G.1 G.2 (CPoly.findMu (CPoly.simplePart G.2) (CPoly.residuePolyW G.1 G.2))
    Tower.wInvX Tower.uX

/-- **`tqFor1` with the exponential at the bottom**: the variable `v = exp av`, one more
exponential `exp b` (`b = p x + R(v)`), `x = θ/α` with `θ = log v` on top (`primHexp`). -/
def tqFor1P (av b e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, .exp av, .exp b] then
      (polyK fIae UT.kap av).bind fun pv ↦
      (linXR fIae UT.kap (.exp av) b).bind fun r ↦
        match trim pv with
        | [_, α] =>
          (tqAlpha fIae α).bind fun ak ↦
            if tqEtaChk (tqRed (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2)).1
                (tqRed (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2)).2
                (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2) &&
              (tqSpP (tqRed (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2))).certs then
              (toMEθ UT.kap (.exp av) (.exp b) (tqAT ak) e).map fun t ↦
                Tower.decide3 (tqSpP (tqRed (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2)))
                  (fun _ ↦ NFC.mk fIae [0, 1])
                  (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) (swap12 t))
            else none
        | _ => none
    else none
  else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the rescaled derivation, the number field `ℚ(i)` as a field of constants
theorem tqFor1P_spec (av b e : UE) (ans : Bool) (h : tqFor1P av b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold tqFor1P at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨pv, hpv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i β α htrimv
    obtain ⟨ak, hak, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hη, hcert⟩ := hchk
    set G := tqRed (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2) with hGdef
    -- `i`
    have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) :=
      hR.1 2 (.cst (-1)) (hmem UT.kap List.mem_cons_self)
    have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
    have hκ0 : ρ UT.kap ≠ 0 := by
      intro h0
      rw [h0] at hκn
      norm_num at hκn
    have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
      simp [fIae, CPoly.toPoly]
      push_cast at hκn
      linear_combination hκn
    obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
    have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
    have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
    -- `α`, as a tree
    obtain ⟨a, hadef⟩ : ∃ a : E, a = ι α := ⟨_, rfl⟩
    obtain ⟨k, c⟩ := ak
    obtain ⟨hc0, hk⟩ := tqAlpha_spec fIae α k c hak
    have haT : ∀ g : ℕ → E, g 3 = ρ UT.kap → (tqAT (k, c)).ev g = a := by
      intro g hg3
      rcases hk with ⟨rfl, hα⟩ | ⟨rfl, hα⟩
      · rw [hadef, hα, map_ratCast]
        rfl
      · rw [hadef, hα, map_mul, map_ratCast, hιg]
        show ((c : ℚ) : E) * g 3 = _
        rw [hg3]
    have ha0 : a ≠ 0 := by
      rcases hk with ⟨rfl, hα⟩ | ⟨rfl, hα⟩
      · rw [hadef, hα, map_ratCast]
        exact Rat.cast_ne_zero.mpr hc0
      · rw [hadef, hα, map_mul, map_ratCast, hιg]
        exact mul_ne_zero (Rat.cast_ne_zero.mpr hc0) hκ0
    -- the variable
    have hV := hR.2.1 av (hmem _ (by simp))
    have hT := hR.2.1 b (hmem _ (by simp))
    obtain ⟨V, hVdef⟩ : ∃ V : E, V = ρ (.exp av) := ⟨_, rfl⟩
    rw [← hVdef] at hV
    have hvd : (UE.val x ρ av)′ = a := by
      rw [polyK_val x ρ fIae UT.kap ι hιg av pv hpv, deriv_eval₂_const ι hιc x hx,
        ← toPoly_trim pv, htrimv, hadef]
      simp [CPoly.toPoly]
    have hV1 : V′ = a * V := by rw [hV.1, hvd]
    have hV0 := hV.2
    have hVd0 : V′ ≠ 0 := by rw [hV1]; exact mul_ne_zero ha0 hV0
    have hP : ∀ q : CPoly (NFC.NF fIae), isZero q = false → eval₂ ι V (toPoly q) ≠ 0 :=
      fun q hq ↦ nf_eval_ne_zero hC hconst ι hιc V hVd0 q hq
    -- the exponent
    obtain ⟨hD0, hbv⟩ := linXR_val x ρ fIae UT.kap (.exp av) ι hιg (by rw [← hVdef]; exact hP) b r hr
    rw [← hVdef] at hbv
    obtain ⟨φ, hφdef⟩ : ∃ φ : E, φ = (a * V)⁻¹ := ⟨_, rfl⟩
    have hφ0 : φ ≠ 0 := by rw [hφdef]; exact inv_ne_zero (mul_ne_zero ha0 hV0)
    -- the derivation `(α v)⁻¹ d/dx`
    have hd : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun z ↦ rfl
    have hDA' : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) :=
      @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE φ) (fun k ↦ by
        change φ * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
        rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
          hC k, map_zero, mul_zero])
    have hu : (rescale dE φ).deriv V = 1 := by
      rw [hd, hV1, hφdef, inv_mul_cancel₀ (mul_ne_zero ha0 hV0)]
    have hιc' : ∀ r, (rescale dE φ).deriv (ι r) = 0 := fun r ↦ by
      rw [hd, hιc, mul_zero]
    obtain ⟨θ, hθdef⟩ : ∃ θ : E, θ = a * x := ⟨_, rfl⟩
    have ha' : a′ = 0 := by rw [hadef]; exact hιc α
    have hθ : (rescale dE φ).deriv θ = eval₂ ι V (toPoly ([1] : CPoly (NFC.NF fIae))) /
        eval₂ ι V (toPoly ([0, 1] : CPoly (NFC.NF fIae))) := by
      rw [hd, hθdef, Derivation.leibniz, ha', hx, hφdef]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
      simp [CPoly.toPoly]
      field_simp
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx
      exact zero_ne_one hx
    have hθ0 : θ ≠ 0 := by rw [hθdef]; exact mul_ne_zero ha0 hx0
    -- `η`
    have hdP : ∀ P : (NFC.NF fIae)[X], (rescale dE φ).deriv (eval₂ ι V P) =
        eval₂ ι V (derivative P) := fun P ↦
      @deriv_eval₂_const _ E _ _ (rescale dE φ) ι hιc' V hu P
    have hDb : (rescale dE φ).deriv (UE.val x ρ b) = eval₂ ι V (toPoly G.1) /
        eval₂ ι V (toPoly G.2) := by
      simp only [tqEtaChk, Bool.and_eq_true, Bool.not_eq_true'] at hη
      obtain ⟨hGd, hcross⟩ := hη
      have hGd' := hP _ hGd
      have hDd := hP _ hD0
      have h0 := (isZero_iff _).mp hcross
      have hc : eval₂ ι V (toPoly G.1) * eval₂ ι V (toPoly (tqEtaD α r.2.2)) =
          eval₂ ι V (toPoly G.2) * eval₂ ι V (toPoly (tqEtaN α r.1 r.2.1 r.2.2)) := by
        have := congrArg (eval₂ ι V) h0
        simp only [toPoly_sub, toPoly_mul, eval₂_sub, eval₂_mul, eval₂_zero] at this
        exact sub_eq_zero.mp this
      simp only [tqEtaD, tqEtaN, toPoly_mul, toPoly_add, toPoly_smul, toPoly_sub, toPoly_deriv,
        eval₂_mul, eval₂_add, eval₂_sub, eval₂_C, map_ratCast] at hc
      have hlin : eval₂ ι V (toPoly ([0, α] : CPoly (NFC.NF fIae))) = a * V := by
        rw [toPoly_cons, toPoly_cons, toPoly_nil]
        simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero, map_zero, mul_zero,
          add_zero, zero_add, hadef]
        ring
      rw [hlin] at hc
      rw [hbv, map_add, Derivation.leibniz, Derivation.leibniz_div, hdP, hdP]
      have hcx : (rescale dE φ).deriv (((r.1 : ℚ) : E)) = 0 := by
        rw [hd, deriv_ratCast_L, mul_zero]
      rw [hcx, hd x, hx, hφdef]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
      field_simp
      linear_combination (-1 : E) * hc
    have hT1 : (rescale dE φ).deriv (ρ (.exp b)) =
        eval₂ ι V (toPoly G.1) / eval₂ ι V (toPoly G.2) * ρ (.exp b) := by
      rw [← hDb, hd, hd, hT.1]
      ring
    have gen : ∀ z : E, z ∈ @Subfield.closure E _ (({V, ρ (.exp b), θ} : Set E) ∪
        {c : E | (rescale dE φ).deriv c = 0}) := by
      intro z
      have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
          insert x (ρ '' {s | s ∈ e.nodes})) := hG z
      refine Subfield.closure_le.mpr ?_ hz
      have hcst : ∀ k : Kc, algebraMap Kc E k ∈ @Subfield.closure E _ (({V, ρ (.exp b), θ} : Set E) ∪
          {c : E | (rescale dE φ).deriv c = 0}) := fun k ↦ Subfield.subset_closure (Or.inr (by
        show (rescale dE φ).deriv (algebraMap Kc E k) = 0
        rw [hd, deriv_algebraMap, hC, map_zero, mul_zero]))
      rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
      · exact hcst k
      · have hxe : w = a⁻¹ * θ := by rw [hθdef]; field_simp
        rw [hxe]
        obtain ⟨k, hk⟩ := hconst _ (show (a⁻¹)′ = 0 by rw [Derivation.leibniz_inv, ha', smul_zero])
        rw [← hk]
        exact mul_mem (hcst k) (Subfield.subset_closure (Or.inl (Or.inr (Or.inr rfl))))
      · rcases List.mem_cons.mp (hsub s hs) with rfl | h2
        · obtain ⟨k, hk⟩ := hconst _ hκ'
          rw [← hk]
          exact hcst k
        · rcases List.mem_cons.mp h2 with rfl | h3
          · rw [← hVdef]
            exact Subfield.subset_closure (Or.inl (Or.inl rfl))
          · rw [List.mem_singleton.mp h3]
            exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
    have hθ' : (rescale dE φ).deriv θ = V⁻¹ := by
      rw [hθ]
      simp [CPoly.toPoly]
    letI : Differential (NFC.NF fIae) := ⟨0⟩
    have key := @Tower.decide3_primHexpX_spec (NFC.NF fIae) _ _ _ _ _ _ E _ (rescale dE φ)
      (fun _ ↦ rfl) G.1 G.2
      (CPoly.findMu (CPoly.simplePart G.2) (CPoly.residuePolyW G.1 G.2)) hcert ι V
      (ρ (.exp b)) θ hιc' hu hT1 hθ' hT.2 gen (fun _ ↦ NFC.mk fIae [0, 1])
      (ME.mul (ME.inv (ME.mul (tqAT (k, c)) (ME.atom 0))) (swap12 t))
    have htv := toMEθ_val x ρ UT.kap (.exp av) (.exp b) (tqAT (k, c))
      (fun i ↦ Tower.envEE ι V (ρ (.exp b)) θ (fun _ ↦ NFC.mk fIae [0, 1]) (sw i)) a
      (haT _ (by show ι (NFC.mk fIae [0, 1]) = _; exact hιg)) hVdef hθdef rfl
      (by show ι (NFC.mk fIae [0, 1]) = _; exact hιg) ha0 e t ht
    have hval : (ME.mul (ME.inv (ME.mul (tqAT (k, c)) (ME.atom 0))) (swap12 t)).ev
        (Tower.envEE ι V (ρ (.exp b)) θ fun _ ↦ NFC.mk fIae [0, 1]) = φ * UE.val x ρ e := by
      rw [ME.ev, ME.ev, ME.ev, swap12_ev, htv,
        haT _ (by show ι (NFC.mk fIae [0, 1]) = _; exact hιg), hφdef]
      rfl
    rw [hval] at key
    have hres := hasElementaryIntegral_rescale_iff dE φ (UE.val x ρ e) hφ0
    exact ⟨fun h1 ↦ hres.mp (key.mpr h1), fun h1 ↦ key.mp (hres.mpr h1)⟩
  · cases h

end Spec

/-- **The exponential nodes as the variable, in turn, the other at the bottom.** -/
def tqDecideP (e : UE) : Option Bool :=
  match expNodes e with
  | [.exp a, .exp b] => firstAns [tqFor1P a b e, tqFor1P b a e]
  | _ => none

theorem tqDecideP_ok : UOK tqDecideP := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold tqDecideP at h
  split at h
  · have hm := firstAns_mem _ ans h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1
    · exact tqFor1P_spec _ _ e ans h1.symm hC hconst x ρ hx hR hG
    · exact tqFor1P_spec _ _ e ans h1.symm hC hconst x ρ hx hR hG
  · cases h

end TQP

namespace AT

/-- **The deciders after the reading in `u`**: one exponential at the bottom with `θ = log T` on
top (`tqDecideP`), else integration by parts in `u` and `tqChain`. -/
def asMoreD (e : UE) : Option Bool :=
  (TQP.tqDecideP e).orElse fun _ ↦ IB.ibpX IB.PR.prop tqChain e

theorem asMoreD_ok : UOK asMoreD :=
  UOK.orElse TQP.tqDecideP_ok (IB.ibpX_ok _ _ tqChain_ok)

/-- **The decider of the tool** (a145): a140's reading, then `asMoreD`, also after other square
roots of a multiple of `1 − L²` are written `± c √(1 − L²)`. -/
def asMore (e : UE) : Option Bool := sgnTry (asTrig asMoreD) e

theorem asMore_ok : UOK asMore := sgnTry_ok _ (asTrig_ok _ asMoreD_ok)

end AT

end Uni
