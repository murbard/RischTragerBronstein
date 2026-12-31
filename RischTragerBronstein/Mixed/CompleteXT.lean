import RischTragerBronstein.Mixed.CompleteXH

/-!
# (a249) Sums decided part by part, as a decider of unified expressions

The tool decides a sum part by part (`termwiseRef` on parsed expressions; the theorem is
`Differential.hei_iff_steps` of `Mixed/StepExt.lean`): the terms are grouped into parts without
common nodes, each part is decided in the field of its own nodes, and

* every part elementary: the sum is elementary;
* exactly one part not elementary: the sum is not elementary;
* two parts or more not elementary: no answer.

Here this is a decider of unified expressions, `CT.splitD D n`, for every correct decider `D`
(`CT.splitD_ok`: `UOK`). The lifting of a part to the field of the sum is `zsum_spec`
(`Mixed/UnifiedTrigSub.lean`): the nodes of the other parts are put back as `0 · n`, each over
the nodes before it (`zOK`).

**Existence.** The reading is not monotone (the answer depends on the answers on the parts, not
only on their existence), so its class is not `CX.clsOf`. `CT.sCls C n e` is the check on the
input: the parts pass the checks of the lifting and are in the class `C` of the decider.
`CT.nFalse D n e` is the number of parts that `D` decides *not elementary*. On `sCls`:

* **`CT.splitD_total`**: `nFalse ≤ 1` gives an answer;
* `CT.splitD_none`: `nFalse ≥ 2` gives none.

So the class of the total decision, `clsS`, is `sCls` **and** `nFalse ≤ 1`: unlike the other
classes of the total decision, *it runs the decider on the parts* (a sum with two non-elementary
parts cannot be excluded by a check on the input alone: `eˣ/x − eˣ/x` written with two
different nodes is elementary). On `sCls` the condition is, by the correctness of `D`, "at most
one part has no elementary integral".

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace Uni

open UE Curves Curves.LT Curves.MT Curves.MT.Front Sup CPoly Biquad

open CX

namespace CT

/-! ### Terms and parts -/

/-- The terms of a sum. -/
def terms : UE → List UE
  | .add a b => terms a ++ terms b
  | .x => [.x]
  | .cst q => [.cst q]
  | .mul a b => [.mul a b]
  | .neg a => [.neg a]
  | .inv a => [.inv a]
  | .root n a => [.root n a]
  | .exp a => [.exp a]
  | .log a => [.log a]
  | .atan a => [.atan a]

/-- The sum of a list of terms. -/
def sumUE : List UE → UE
  | [] => .cst 0
  | [t] => t
  | t :: s :: ts => .add t (sumUE (s :: ts))

/-- Two terms have a common node. -/
def shares (a b : UE) : Bool := a.nodes.any fun s ↦ decide (s ∈ b.nodes)

/-- The terms connected to the group `g` by common nodes (not verified: any group will do). -/
def grow : ℕ → List UE → List UE → List UE
  | 0, g, _ => g
  | n + 1, g, ts =>
    let g' := ts.filter fun t ↦ decide (t ∈ g) || g.any (shares t)
    if g'.length = g.length then g else grow n g' ts

/-- The group of the first term. -/
def compOf (ts : List UE) : List UE :=
  match ts with
  | [] => []
  | t :: _ => grow ts.length [t] ts

/-- **The first part**: the terms connected to the first term by common nodes. -/
def partA (e : UE) : UE := sumUE ((terms e).filter fun t ↦ decide (t ∈ compOf (terms e)))

/-- **The rest**: the other terms. -/
def partB (e : UE) : UE := sumUE ((terms e).filter fun t ↦ !decide (t ∈ compOf (terms e)))

section Val

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

lemma val_sumUE : ∀ l : List UE, UE.val x ρ (sumUE l) = (l.map (UE.val x ρ)).sum
  | [] => by simp [sumUE, UE.val]
  | [t] => by simp [sumUE]
  | t :: s :: ts => by
    have ih := val_sumUE (s :: ts)
    simp only [sumUE, UE.val, ih, List.map_cons, List.sum_cons]

lemma val_terms : ∀ e : UE, UE.val x ρ e = ((terms e).map (UE.val x ρ)).sum
  | .add a b => by
    simp only [terms, UE.val, List.map_append, List.sum_append, ← val_terms a, ← val_terms b]
  | .x => by simp [terms]
  | .cst q => by simp [terms]
  | .mul a b => by simp [terms]
  | .neg a => by simp [terms]
  | .inv a => by simp [terms]
  | .root n a => by simp [terms]
  | .exp a => by simp [terms]
  | .log a => by simp [terms]
  | .atan a => by simp [terms]

lemma sum_filter_split {α : Type*} (f : α → E) (p : α → Bool) : ∀ l : List α,
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun t ↦ !p t).map f).sum
  | [] => by simp
  | t :: l => by
    have ih := sum_filter_split f p l
    rcases hp : p t with _ | _
    · rw [List.filter_cons_of_neg (by simp [hp]), List.filter_cons_of_pos (by simp [hp]),
        List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
      ring
    · rw [List.filter_cons_of_pos (by simp [hp]), List.filter_cons_of_neg (by simp [hp]),
        List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
      ring

/-- **The value of a sum is the value of its first part plus that of the rest.** -/
lemma val_parts (e : UE) : UE.val x ρ e = UE.val x ρ (partA e) + UE.val x ρ (partB e) := by
  unfold partA partB
  rw [val_sumUE, val_sumUE, val_terms x ρ e]
  exact sum_filter_split (UE.val x ρ) (fun t ↦ decide (t ∈ compOf (terms e))) (terms e)

end Val

/-! ### A part in the field of the sum -/

/-- The nodes of `e` that are not nodes of the part `q`, the last first. -/
def rOf (q e : UE) : List UE := (e.nodes.eraseDups.filter fun s ↦ decide (s ∉ q.nodes)).reverse

/-- **The checks of the lifting** of the part `q` to the field of `e`: the other nodes of `e`,
each over the nodes before it (`zOK`), and `q` with them has the nodes of `e`. -/
def okPart (q e : UE) : Bool :=
  zOK q (rOf q e) && nodesIn (.add q (zsum (rOf q e))) e.nodes

/-- **The decision of a part in its own field is its decision in the field of the sum**
(`zsum_spec`). -/
lemma part_spec {D : UE → Option Bool} (hD : UOK D) (q e : UE) (v : Bool) (hq : D q = some v)
    (hok : okPart q e = true)
    (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K'] [Differential F']
    [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen K' x ρ e) :
    v = true ↔ HasElementaryIntegral (UE.val x ρ q) := by
  unfold okPart at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hz, hn⟩ := hok
  obtain ⟨hn1, hn2⟩ := nodesIn_iff hn
  refine zsum_spec q v (hD q v hq) (rOf q e) hz K' F' hC hconst x ρ hx
    ⟨fun k a hm ↦ hR.1 k a (hn1 _ hm), fun a hm ↦ hR.2.1 a (hn1 _ hm),
      fun a hm ↦ hR.2.2.1 a (hn1 _ hm), fun a hm ↦ hR.2.2.2.1 a (hn1 _ hm),
      fun c hm ↦ hR.2.2.2.2 c (hn1 _ hm)⟩ (fun z ↦ ?_)
  exact gen_mono hG (UE.add q (zsum (rOf q e))).nodes hn2
    (insert x (ρ '' {t | t ∈ (UE.add q (zsum (rOf q e))).nodes})) (Set.mem_insert _ _)
    (fun s hs ↦ Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩) z

/-! ### The decider -/

/-- Two parts: both elementary; exactly one not elementary. -/
def comb : Option Bool → Option Bool → Option Bool
  | some true, some true => some true
  | some true, some false => some false
  | some false, some true => some false
  | _, _ => none

/-- **A sum part by part**: `D` on the whole; else `D` on the first part and, with one unit of
fuel less, the rest, both lifted to the field of the sum. -/
def splitD (D : UE → Option Bool) : ℕ → UE → Option Bool
  | 0, e => D e
  | n + 1, e =>
    match D e with
    | some v => some v
    | none =>
      if (okPart (partA e) e && okPart (partB e) e) = true then
        comb (D (partA e)) (splitD D n (partB e))
      else none

/-- **Every answer of `splitD D n` is the decision**, for a correct decider `D`. -/
theorem splitD_ok {D : UE → Option Bool} (hD : UOK D) : ∀ n : ℕ, UOK (splitD D n)
  | 0 => fun e ans h ↦ hD e ans h
  | n + 1 => by
    intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
    rcases hde : D e with _ | v
    · simp only [splitD, hde] at h
      split_ifs at h with hok
      rw [Bool.and_eq_true] at hok
      obtain ⟨hoa, hob⟩ := hok
      rcases hda : D (partA e) with _ | aa
      · rw [hda] at h
        simp [comb] at h
      rcases hdb : splitD D n (partB e) with _ | ab
      · rw [hda, hdb] at h
        cases aa <;> simp [comb] at h
      rw [hda, hdb] at h
      have Ha : aa = true ↔ HasElementaryIntegral (UE.val x ρ (partA e)) :=
        part_spec hD _ e aa hda hoa K' F' hC hconst x ρ hx hR hG
      have Hb : ab = true ↔ HasElementaryIntegral (UE.val x ρ (partB e)) :=
        part_spec (splitD_ok hD n) _ e ab hdb hob K' F' hC hconst x ρ hx hR hG
      rw [val_parts x ρ e]
      cases aa <;> cases ab
      · simp [comb] at h
      · simp [comb] at h
        subst h
        refine ⟨fun h ↦ (by cases h), fun hs ↦ ?_⟩
        have h1 : HasElementaryIntegral (UE.val x ρ (partA e)) := by
          simpa using hs.sub (Hb.mp rfl)
        exact Ha.mpr h1
      · simp [comb] at h
        subst h
        refine ⟨fun h ↦ (by cases h), fun hs ↦ ?_⟩
        have h1 : HasElementaryIntegral (UE.val x ρ (partB e)) := by
          simpa using hs.sub (Ha.mp rfl)
        exact Hb.mpr h1
      · simp [comb] at h
        subst h
        exact ⟨fun _ ↦ (Ha.mp rfl).add (Hb.mp rfl), fun _ ↦ rfl⟩
    · simp only [splitD, hde] at h
      obtain rfl := Option.some.inj h
      exact hD e v hde K' F' hC hconst x ρ hx hR hG

/-! ### Existence -/

/-- **The check on the input**: `e` in the class `C`, or the parts pass the checks of the
lifting, the first part is in `C` and the rest is in the class with one unit of fuel less. -/
def sCls (C : UE → Bool) : ℕ → UE → Bool
  | 0, e => C e
  | n + 1, e =>
    C e || (okPart (partA e) e && okPart (partB e) e && C (partA e) && sCls C n (partB e))

/-- `1` when `D` answers *not elementary*. -/
def isF (o : Option Bool) : ℕ :=
  match o with
  | some false => 1
  | _ => 0

/-- **The number of parts decided not elementary** (the parts that `splitD` decides). -/
def nFalse (D : UE → Option Bool) : ℕ → UE → ℕ
  | 0, e => isF (D e)
  | n + 1, e =>
    match D e with
    | some v => isF (some v)
    | none => isF (D (partA e)) + nFalse D n (partB e)

/-- On the check `sCls`: no part not elementary gives *elementary*, exactly one gives *not
elementary*, two or more give no answer. -/
theorem splitD_cases {C : UE → Bool} {D : UE → Option Bool}
    (hDt : ∀ e, C e = true → (D e).isSome = true) : ∀ (n : ℕ) (e : UE), sCls C n e = true →
      (nFalse D n e = 0 → splitD D n e = some true) ∧
      (nFalse D n e = 1 → splitD D n e = some false) ∧
      (2 ≤ nFalse D n e → splitD D n e = none)
  | 0, e, h => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hDt e h)
    simp only [nFalse, splitD, hv]
    cases v <;> simp [isF]
  | n + 1, e, h => by
    rcases hde : D e with _ | v
    · have hC : C e = false := by
        by_contra hc
        have := hDt e (by simpa using hc)
        rw [hde] at this
        simp at this
      simp only [sCls, hC, Bool.false_or, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hoa, hob⟩, hca⟩, hsb⟩ := h
      obtain ⟨aa, haa⟩ := Option.isSome_iff_exists.mp (hDt _ hca)
      obtain ⟨i0, i1, i2⟩ := splitD_cases hDt n (partB e) hsb
      have hif : (okPart (partA e) e && okPart (partB e) e) = true := by
        rw [Bool.and_eq_true]; exact ⟨hoa, hob⟩
      simp only [nFalse, splitD, hde, if_pos hif, haa]
      cases aa
      · refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
        · simp [isF] at h0
        · have hb0 : nFalse D n (partB e) = 0 := by
            simp only [isF] at h1
            omega
          rw [i0 hb0]
          rfl
        · have hb1 : 1 ≤ nFalse D n (partB e) := by
            simp only [isF] at h2
            omega
          rcases Nat.lt_or_ge (nFalse D n (partB e)) 2 with hlt | hge
          · rw [i1 (by omega)]
            rfl
          · rw [i2 hge]
            rfl
      · refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
        · have hb0 : nFalse D n (partB e) = 0 := by
            simp only [isF] at h0
            omega
          rw [i0 hb0]
          rfl
        · have hb1 : nFalse D n (partB e) = 1 := by
            simp only [isF] at h1
            omega
          rw [i1 hb1]
          rfl
        · have hb2 : 2 ≤ nFalse D n (partB e) := by
            simp only [isF] at h2
            omega
          rw [i2 hb2]
          rfl
    · simp only [nFalse, splitD, hde]
      cases v <;> simp [isF]

/-- **An answer exists** on `sCls` when at most one part is decided not elementary. -/
theorem splitD_total {C : UE → Bool} {D : UE → Option Bool}
    (hDt : ∀ e, C e = true → (D e).isSome = true) (n : ℕ) (e : UE) (h : sCls C n e = true)
    (h1 : nFalse D n e ≤ 1) : (splitD D n e).isSome = true := by
  obtain ⟨i0, i1, -⟩ := splitD_cases hDt n e h
  rcases Nat.eq_zero_or_pos (nFalse D n e) with h0 | hp
  · rw [i0 h0]; rfl
  · rw [i1 (by omega)]; rfl

/-- **No answer** on `sCls` when two parts or more are decided not elementary. -/
theorem splitD_none {C : UE → Bool} {D : UE → Option Bool}
    (hDt : ∀ e, C e = true → (D e).isSome = true) (n : ℕ) (e : UE) (h : sCls C n e = true)
    (h2 : 2 ≤ nFalse D n e) : splitD D n e = none :=
  (splitD_cases hDt n e h).2.2 h2

end CT

/-- **A sum part by part over `decH`**, the fuel the number of terms. -/
def decS (e : UE) : Option Bool := CT.splitD decH (CT.terms e).length e

/-- **The class of `decS`**: the parts pass the checks of the lifting and are in `clsH`
(`CT.sCls`, a check on the input), and at most one part is decided *not elementary* by `decH`
(`CT.nFalse`: this condition runs the decider on the parts). -/
def clsS (e : UE) : Bool :=
  CT.sCls clsH (CT.terms e).length e && decide (CT.nFalse decH (CT.terms e).length e ≤ 1)

theorem decS_total (e : UE) (h : clsS e = true) : (decS e).isSome = true := by
  unfold clsS at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact CT.splitD_total decH_total _ e h.1 h.2

/-- **Every answer of `decS` is the decision.** -/
theorem decS_ok : UOK decS := fun e ans h ↦ CT.splitD_ok decH_ok _ e ans h

/-- The class contains `clsH`. -/
theorem clsS_of_clsH (e : UE) (h : clsH e = true) : clsS e = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (decH_total e h)
  unfold clsS
  rw [Bool.and_eq_true, decide_eq_true_eq]
  rcases hn : (CT.terms e).length with _ | n
  · refine ⟨h, ?_⟩
    simp only [CT.nFalse, hv]
    cases v <;> simp [CT.isF]
  · refine ⟨by simp only [CT.sCls, h, Bool.true_or], ?_⟩
    simp only [CT.nFalse, hv]
    cases v <;> simp [CT.isF]

end Uni
