import RischTragerBronstein.Mixed.MTAtan
import RischTragerBronstein.Mixed.UnifiedTrigSub
import RischTragerBronstein.Mixed.UnifiedRtX

/-!
# An arctangent or an arcsine over one radical curve `yⁿ = p(x)` (a205)

`atan(x)/∛(x³ + 1)`, `atan(x) √(x³ + 1)`, `asin(u)` beside `⁶√(1 − u²)`: the expression has two
kinds of nodes, one root `r = ⁿ√a` (`a` a polynomial, `p = a` squarefree of positive degree) and
one arctangent `θ = atan u` (an arcsine is parsed as `atan(u/√(1 − u²))`), `u` a rational
expression in `x` and `r`. The field is the tower `Cc(x, y)(θ)` over the curve `yⁿ = p(x)`, with
the arctangent on top, decided by `elM` under the certificate `certAtan` (`Mixed/MTAtan.lean`:
`elMA_sound`). No hypothesis: the arctangent is realized as any primitive with
`θ′ = u′/(1 + u²)` (`Realizes`).

* `toEEa r θ`: the tree in `x`, `y = r` and the placeholder node `akPH` for `θ`;
* `atanKumRun n a u Ns e`: the codes, the certificate, `elM` at the bounds `Ns`;
* **`atanKumRun_ok`**: `UOK (atanKumRun n a u Ns)`;
* `atanKumD Ns`: the root and the arctangent read off the expression (`atanKumD_ok`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front Sup UE

/-- The placeholder node of the arctangent in the tree (a logarithm of a constant that no
expression of the class contains: `toEEa` reads no logarithm). -/
def akPH : EE := EE.log (EE.cst (-7919))

/-- The tree of an expression in `x`, the root `r` (as `y`) and the arctangent `θ` (as `akPH`). -/
def toEEa (r θ : UE) : UE → Option EE
  | .x => some EE.x
  | .cst q => some (EE.cst q)
  | .add a b => (toEEa r θ a).bind fun a' ↦ (toEEa r θ b).bind fun b' ↦ some (EE.add a' b')
  | .mul a b => (toEEa r θ a).bind fun a' ↦ (toEEa r θ b).bind fun b' ↦ some (EE.mul a' b')
  | .neg a => (toEEa r θ a).bind fun a' ↦ some (EE.neg a')
  | .inv a => (toEEa r θ a).bind fun a' ↦ some (EE.inv a')
  | .root n a => if UE.root n a = r then some EE.y else none
  | .exp _ => none
  | .log _ => none
  | .atan a => if UE.atan a = θ then some akPH else none

/-- `η = b′/(1 + b²)` on the curve. -/
def akEta (Fc : BPoly ℚ) (b : LC 0) : LC 0 :=
  let O := curveOps Fc
  O.mul (O.deriv b) (O.inv (O.add O.one (O.mul b b)))

/-- The kinds: the arctangent `η` at level `0`. -/
def akKs (η : LC 0) : (m : ℕ) → KindC m
  | 0 => .prim η
  | m + 1 => .prim (zeroL (m + 1))

/-- The logarithm arguments (none). -/
def akLv : (m : ℕ) → LC m := zeroL

/-- **An arctangent over `yⁿ = p(x)`**: the root `ⁿ√a`, the arctangent `atan u`, the search
bounds `Ns` of the curve decision. `none` outside the class or without an answer at these
bounds. -/
def atanKumRun (n : ℕ) (a u : UE) (Ns : List ℕ) (e : UE) : Option Bool :=
  (polyOf a).bind fun p ↦
    let Fc := kumC n (trim p)
    if kumOK n (trim p) && curveShape Fc &&
        e.nodes.all (fun s ↦ decide (s = .root n a ∨ s = .atan u)) &&
        decide (UE.root n a ∈ e.nodes) && decide (UE.atan u ∈ e.nodes) &&
        decide (UE.atan u ∉ u.nodes) then
      (toEEa (.root n a) (.atan u) u).bind fun ub ↦
      (toEEa (.root n a) (.atan u) e).bind fun t ↦
      (comp0 (curveOps Fc) ub).bind fun bc ↦
        let ks := akKs (akEta Fc bc)
        if certAtan Fc ks akLv 0 bc then
          (comp Fc [akPH] ks 1 t).bind fun q ↦ Ns.findSome? fun N ↦ elM Fc ks akLv 1 q N
        else none
    else none

section Spec

variable {Cc L : Type} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- The value of the tree is the value of the expression, in a tower whose curve variables are
`x` and the value of the root and whose level `0` is the value of the arctangent (when the
arctangent occurs). -/
lemma toEEa_val {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} (T : MTower Fc ks Cc L) (x : L)
    (ρ : UE → L) (r θ : UE) (hSx : T.S.x = x) (hSy : T.S.y = ρ r) :
    ∀ (e : UE) (t : EE), toEEa r θ e = some t → (θ ∈ e.nodes → T.ts 0 = ρ θ) →
      evE Fc T [akPH] t = val x ρ e
  | .x, t, h, _ => by
    obtain rfl := Option.some.inj h
    exact hSx
  | .cst q, t, h, _ => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, t, h, h0 => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [evE, UE.val, toEEa_val T x ρ r θ hSx hSy a a' h₁
        (fun hm ↦ h0 (by simp [nodes, hm])),
      toEEa_val T x ρ r θ hSx hSy b b' h₂ (fun hm ↦ h0 (by simp [nodes, hm]))]
  | .mul a b, t, h, h0 => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [evE, UE.val, toEEa_val T x ρ r θ hSx hSy a a' h₁
        (fun hm ↦ h0 (by simp [nodes, hm])),
      toEEa_val T x ρ r θ hSx hSy b b' h₂ (fun hm ↦ h0 (by simp [nodes, hm]))]
  | .neg a, t, h, h0 => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [evE, UE.val, toEEa_val T x ρ r θ hSx hSy a a' h₁ (fun hm ↦ h0 (by simp [nodes, hm]))]
  | .inv a, t, h, h0 => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [evE, UE.val, toEEa_val T x ρ r θ hSx hSy a a' h₁ (fun hm ↦ h0 (by simp [nodes, hm]))]
  | .root n a, t, h, _ => by
    by_cases hr : UE.root n a = r
    · rw [toEEa, if_pos hr] at h
      obtain rfl := Option.some.inj h
      simp only [evE, UE.val, hSy, hr]
    · rw [toEEa, if_neg hr] at h
      cases h
  | .exp _, t, h, _ => by cases h
  | .log _, t, h, _ => by cases h
  | .atan a, t, h, h0 => by
    by_cases hr : UE.atan a = θ
    · rw [toEEa, if_pos hr] at h
      obtain rfl := Option.some.inj h
      have h1 := h0 (by rw [← hr]; simp [nodes])
      simp only [akPH, evE, UE.val, List.idxOf?, List.findIdx?_cons, beq_self_eq_true]
      rw [hr]
      exact h1
    · rw [toEEa, if_neg hr] at h
      cases h

set_option maxHeartbeats 1600000 in
/-- **`atanKumRun` is correct**: its answer is the decision for the value of the expression in
every differential field generated by `x` and values realizing its nodes. -/
theorem atanKumRun_ok (n : ℕ) (a u : UE) (Ns : List ℕ) : UOK (atanKumRun n a u Ns) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  classical
  unfold atanKumRun at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp only at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hk, hsh⟩, hnodes⟩, hrm⟩, hθm⟩, hθu⟩ := hchk
  obtain ⟨ub, hub, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bc, hbc, h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp only at h
  split_ifs at h with hcert
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨N, -, hN⟩ := List.exists_of_findSome?_eq_some h
  set pt := trim p with hpt
  set Fc := kumC n pt with hFc
  set η := akEta Fc bc with hη
  set ks := akKs η with hks
  -- the curve
  have hk' := hk
  simp only [kumOK, Bool.and_eq_true, decide_eq_true_eq] at hk'
  obtain ⟨⟨hn, hsqc⟩, hlen⟩ := hk'
  have hsq : Squarefree (toPoly pt) := squarefreeCheck_sound hsqc
  have htr' : trim pt ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly pt).natDegree := by
    have hL := length_trim htr'
    omega
  have hy : ρ (.root n a) ^ n = aeval x ((toPoly pt).map (algebraMap ℚ K')) := by
    rw [aeval_map_algebraMap, hpt, toPoly_trim]
    exact (hR.1 n a hrm).trans (polyOf_val x ρ a p hp)
  obtain ⟨T₀, h0, hSx0, hSy0⟩ :=
    exists_kumBase hC hconst x (ρ (.root n a)) hx n hn pt hsq hdeg hy ks
  -- the value of `η`
  obtain ⟨hθd, -⟩ := hR.2.2.2.1 u hθm
  have hT0 : T₀.Tr 0 := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  have hub' : T₀.ev 0 bc = val x ρ u := by
    rw [comp0_spec Fc T₀ [akPH] hT0 ub bc hbc]
    exact toEEa_val T₀ x ρ _ _ hSx0 hSy0 u ub hub (fun hm ↦ absurd hm hθu)
  have hηv : T₀.ev 0 η = (val x ρ u)′ / (1 + val x ρ u ^ 2) := by
    set M := T₀.MP 0 hT0
    rw [← T₀.sem_MP 0 hT0]
    change ((M.sem ((MO Fc ks 0).mul ((MO Fc ks 0).deriv bc) ((MO Fc ks 0).inv
      ((MO Fc ks 0).add (MO Fc ks 0).one ((MO Fc ks 0).mul bc bc)))) : T₀.F 0) : F') = _
    rw [M.sem_mul, M.sem_deriv, M.sem_inv, M.sem_add, M.sem_one, M.sem_mul,
      IntermediateField.coe_mul, IntermediateField.coe_inv, IntermediateField.coe_add,
      IntermediateField.coe_one, IntermediateField.coe_mul, T₀.coe_deriv, T₀.sem_MP, hub']
    rw [div_eq_mul_inv, sq]
  -- the tower of height `1`
  let T₁ : MTower Fc ks K' F' :=
    { S := T₀.S
      hC := T₀.hC
      hx := T₀.hx
      hSF := T₀.hSF
      n := 1
      ts := fun i ↦ if i = 0 then ρ (.atan u) else 0
      hts := fun i hi ↦ by
        show (if i = 0 then ρ (.atan u) else 0) = 0
        rw [if_neg (by omega)]
      ht := fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        change (ρ (.atan u))′ = T₀.ev 0 η
        rw [hηv, hθd]
      hts0 := fun i hi a' ha' ↦ by
        obtain rfl : i = 0 := by omega
        simp [hks, akKs] at ha'
      hconst := T₀.hconst }
  have hmon := kumC_monic n hn pt
  have hdg := kumC_deg n hn pt
  obtain ⟨hTr1, -⟩ := T₁.atan_tr_nd (lv := akLv) hmon hdg (b := bc) (η := η) rfl hcert le_rfl
  have hval : T₁.ev 1 q = val x ρ e := by
    rw [comp_spec Fc T₁ [akPH] 1 hTr1 t q hq]
    exact toEEa_val T₁ x ρ _ _ hSx0 hSy0 e t ht (fun _ ↦ by
      show (if (0 : ℕ) = 0 then ρ (.atan u) else 0) = _
      rw [if_pos rfl])
  have hgen : ∀ z : F', z ∈ T₁.F 1 := by
    intro z
    have hx0 : x ∈ T₁.F 1 := by
      rw [← hSx0]
      exact T₁.F_mono (Nat.zero_le 1)
        ((K'⟮T₁.S.x⟯⟮T₁.S.y⟯).algebraMap_mem ⟨T₁.S.x, mem_adjoin_simple_self _ T₁.S.x⟩)
    have hy0 : ρ (.root n a) ∈ T₁.F 1 := by
      rw [← hSy0]
      refine T₁.F_mono (Nat.zero_le 1) ?_
      change T₁.S.y ∈ (K'⟮T₁.S.x⟯⟮T₁.S.y⟯).restrictScalars K'
      exact mem_adjoin_simple_self _ T₁.S.y
    have hθ0 : ρ (.atan u) ∈ T₁.F 1 := by
      have := T₁.ts_mem 0
      simpa [T₁] using this
    have hsub : insert x (ρ '' {s | s ∈ e.nodes}) ⊆ (T₁.F 1 : Set F') := by
      rintro w (rfl | ⟨s, hs, rfl⟩)
      · exact hx0
      · rcases hnodes s hs with rfl | rfl
        · exact hy0
        · exact hθ0
    exact (IntermediateField.adjoin_le_iff.mpr hsub) (hG z)
  have hdec := (elMA_sound hmon hdg hsh T₁ 0 bc rfl hcert hgen q N ans hN).1
  rw [hval] at hdec
  exact hdec.symm

end Spec

/-- The only root node and the only arctangent node of an expression. -/
def akNodes (e : UE) : Option (ℕ × UE × UE) :=
  let ns := e.nodes.eraseDups
  match ns.filter (fun s ↦ match s with | .root _ _ => true | _ => false),
      ns.filter (fun s ↦ match s with | .atan _ => true | _ => false) with
  | [.root n a], [.atan u] => some (n, a, u)
  | _, _ => none

/-- **An arctangent over one radical curve**, the root and the arctangent read off the
expression. -/
def atanKumD (Ns : List ℕ) (e : UE) : Option Bool :=
  (akNodes e).bind fun nau ↦ atanKumRun nau.1 nau.2.1 nau.2.2 Ns e

theorem atanKumD_ok (Ns : List ℕ) : UOK (atanKumD Ns) := by
  intro e ans h
  unfold atanKumD at h
  obtain ⟨nau, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact atanKumRun_ok _ _ _ Ns e ans h

/-- `atanKumD` after the reading `w = root(x, k)` (`uDecideRtG`). -/
def atanKumRt (Ns : List ℕ) (k : ℕ) (e : UE) : Option Bool := uDecideRtG (atanKumD Ns) k e

theorem atanKumRt_ok (Ns : List ℕ) (k : ℕ) : UOK (atanKumRt Ns k) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uDecideRtG_spec (atanKumD Ns) (atanKumD_ok Ns) k e ans h hC hconst x ρ hx hR hG

/-- The indices `k` of the nodes `root(x, k)`. -/
def akRootXs (e : UE) : List ℕ :=
  (e.nodes.filterMap fun s ↦ match s with | .root k .x => some k | _ => none).eraseDups

/-- **The decision** (`atanKumA_ok`): `atanKumD`, else after `w = root(x, k)` for a node
`root(x, k)`; with the index used (`0`: none). -/
def atanKumA (Ns : List ℕ) (e : UE) : Option (ℕ × Bool) :=
  ((atanKumD Ns e).map ((0 : ℕ), ·)).orElse fun _ ↦
    (akRootXs e).findSome? fun k ↦ (atanKumRt Ns k e).map (k, ·)

theorem atanKumA_ok (Ns : List ℕ) : UOK fun e ↦ (atanKumA Ns e).map Prod.snd := by
  intro e ans h
  unfold atanKumA at h
  dsimp only at h
  cases hd : atanKumD Ns e with
  | some b =>
    rw [hd] at h
    have h' : b = ans := by simpa [Option.orElse] using h
    subst h'
    exact atanKumD_ok Ns e b hd
  | none =>
    rw [hd] at h
    simp only [Option.map_none, Option.orElse] at h
    obtain ⟨kb, hkb, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some hkb
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hk
    exact atanKumRt_ok Ns k e b hb

end Uni
