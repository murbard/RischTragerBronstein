import RischTragerBronstein.Mixed.UnifiedRadExact
import RischTragerBronstein.Mixed.UnifiedAsinB

/-!
# Dependent exponentials with transcendental arguments (a151)

`normDep` (`CompleteDep`) writes `exp(k b)` as `exp(b)ᵏ` when the arguments are *polynomials in
`x`* with a rational ratio. In a nest such as `exp(exp(eˣ + e⁻ˣ) + exp(−eˣ − e⁻ˣ))` the arguments
`eˣ + e⁻ˣ` and `−eˣ − e⁻ˣ` are transcendental: the two exponentials are separate nodes, the
expression is outside `uClass`, although `exp(exp(eˣ + 1/eˣ) + 1/exp(eˣ + 1/eˣ))` (one node per
level) is decided by `uDecideS` (the mixed towers of `Curves.MT`, of any height).

* `EDN.propZ e a b q`: `b − q a` has the normal form `0` (`exNF`), so `val b = q val a`
  (`propZ_val`); `EDN.step e`: the first pair of exponential nodes `exp a`, `exp b` with
  `b = q a` (`q ∈ {±1, ±2, ±3}`), `exp b` replaced by `exp(a)^q` (`UE.repl`, checked by
  `replOK`); in the function semantics (`RealizesF`: `exp(q a) = exp(a)^q`) the replacement keeps
  the value, the realization, the field and the function semantics (**`step_spec`**, from
  `repl_core`);
* `EDN.run D k e`: at most `k` steps (the inner nodes first, as found), then `D`;
  `edDecide D e`: `run` when at least one step applies; **`edDecide_ok`**: for `D` correct in
  the function semantics (`UOKF`), every answer is the decision in the function semantics.
* `edDecideU srch e`: `D` = `depDecide` when the normal form still has dependent polynomial
  exponentials, else `uDecideS` (**`edDecideU_spec`**).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open UE

namespace EDN

/-- The arguments of the exponential nodes. -/
def args (e : UE) : List UE :=
  e.nodes.filterMap fun n ↦
    match n with
    | .exp a => some a
    | _ => none

lemma mem_args {e a : UE} (h : a ∈ args e) : UE.exp a ∈ e.nodes := by
  unfold args at h
  obtain ⟨n, hn, hna⟩ := List.mem_filterMap.mp h
  cases n with
  | exp c =>
    simp only [Option.some.injEq] at hna
    subst hna
    exact hn
  | _ => simp at hna

/-- **`b = q a` formally**: the normal form of `b − q a` over the atoms of `e` is `0`. -/
def propZ (e a b : UE) (q : ℤ) : Bool :=
  match exNF e (.add b (.mul (.cst (-(q : ℚ))) a)) with
  | some r => r.1.isEmpty
  | none => false

lemma propZ_val {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e a b : UE) (q : ℤ) (hR : Realizes x ρ e) (hx : x′ = 1) (h : propZ e a b q = true) :
    UE.val x ρ b = (q : E) * UE.val x ρ a := by
  unfold propZ at h
  split at h
  · next r hr =>
    obtain ⟨-, -, hv⟩ := EX.nf3_val x ρ _ _ _ _ (ex_hf x ρ hR hx) (ex_hrl x ρ hR hx)
      (exNZ_ne x ρ hR hx) _ r hr
    have h0 : r.1 = [] := List.isEmpty_iff.mp h
    rw [h0, LD.pev_nil, zero_mul] at hv
    simp only [UE.val] at hv
    push_cast at hv
    linear_combination hv
  · cases h

/-- The term replacing `exp b` for `b = q a`: `exp(a)^q` (`1 · exp a` for `q = 1`). -/
def tOf (a : UE) (q : ℤ) : UE := if q = 1 then .mul (.cst 1) (.exp a) else depPowZU (.exp a) q

lemma val_tOf {E : Type*} [Field E] (x : E) (ρ : UE → E) (a : UE) (q : ℤ) (hq : q ≠ 0) :
    UE.val x ρ (tOf a q) = ρ (.exp a) ^ q := by
  unfold tOf
  split_ifs with h1
  · subst h1
    simp [UE.val]
  · rw [val_depPowZU x ρ _ q hq]
    rfl

lemma tOf_ne_exp (a : UE) (q : ℤ) (c : UE) : tOf a q ≠ .exp c := by
  unfold tOf
  split_ifs with h1
  · simp
  · unfold depPowZU
    split_ifs with h2
    · have : q.toNat - 1 = (q.toNat - 2) + 1 := by omega
      rw [this]
      simp [depPowU]
    · simp

/-- The multiples tried. -/
def qs : List ℤ := [1, -1, 2, -2, 3, -3]

/-- **One step**: a pair of exponential nodes with `b = q a`, `exp b` replaced by `exp(a)^q`. -/
def step (e : UE) : Option UE :=
  (args e).findSome? fun b ↦ (args e).findSome? fun a ↦
    if a = b then none else
    qs.findSome? fun q ↦
      if propZ e a b q && replOK (.exp b) (tOf a q) (repl (.exp b) (tOf a q) e) e then
        some (repl (.exp b) (tOf a q) e)
      else none

section Sem

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **One replacement keeps the function semantics.** -/
theorem repl_F (r t e' e : UE) (hok : replOK r t e' e = true) (htn : ∀ c, t ≠ .exp c)
    (htr : ∀ k c, t ≠ .root k c) (x : E) (ρ : UE → E) (hRF : RealizesF x ρ e)
    (hG : Gen Kc x ρ e) (hrt : UE.val x ρ t = UE.val x ρ r) :
    RealizesF x (fun n ↦ UE.val x ρ (repl t r n)) e' ∧
      Gen Kc x (fun n ↦ UE.val x ρ (repl t r n)) e' ∧
      UE.val x (fun n ↦ UE.val x ρ (repl t r n)) e' = UE.val x ρ e := by
  obtain ⟨hR', hG', hv'⟩ := repl_core r t e' e hok x ρ hRF.1 hG hrt
  have hok' := hok
  simp only [replOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    at hok'
  obtain ⟨⟨⟨⟨⟨-, -⟩, hfwd⟩, -⟩, htn'⟩, -⟩ := hok'
  have h1 : UE.val x (fun n ↦ UE.val x ρ (repl t r n)) t = UE.val x ρ r := by
    rw [← hrt]
    refine val_congr x _ ρ t fun n hn ↦ ?_
    show UE.val x ρ (repl t r n) = ρ n
    rw [(htn' n hn).2]
    exact val_of_node x ρ t n hn
  have hB := val_repl x ρ r t h1
  refine ⟨⟨hR', ?_, ?_⟩, hG', hv'⟩
  · intro a b ha hb m n hmn
    have hna : UE.exp a ≠ t := fun h ↦ htn a h.symm
    have hnb : UE.exp b ≠ t := fun h ↦ htn b h.symm
    have ea : repl t r (.exp a) = .exp (repl t r a) := by simp [repl, hna]
    have eb : repl t r (.exp b) = .exp (repl t r b) := by simp [repl, hnb]
    have ha' := hfwd _ ha
    have hb' := hfwd _ hb
    rw [ea] at ha'
    rw [eb] at hb'
    rw [hB a, hB b] at hmn
    have := hRF.2.1 _ _ ha' hb' m n hmn
    show UE.val x ρ (repl t r (.exp a)) ^ m = UE.val x ρ (repl t r (.exp b)) ^ n
    rw [ea, eb]
    exact this
  · intro m n a hm hn hm0 hn0 m' n' hmn
    have hnm : UE.root m a ≠ t := fun h ↦ htr m a h.symm
    have hnn : UE.root n a ≠ t := fun h ↦ htr n a h.symm
    have em : repl t r (.root m a) = .root m (repl t r a) := by simp [repl, hnm]
    have en : repl t r (.root n a) = .root n (repl t r a) := by simp [repl, hnn]
    have hm' := hfwd _ hm
    have hn' := hfwd _ hn
    rw [em] at hm'
    rw [en] at hn'
    have := hRF.2.2 m n _ hm' hn' hm0 hn0 m' n' hmn
    show UE.val x ρ (repl t r (.root m a)) ^ m' = UE.val x ρ (repl t r (.root n a)) ^ n'
    rw [em, en]
    exact this

lemma tOf_ne_root (a : UE) (q : ℤ) (k : ℕ) (c : UE) : tOf a q ≠ .root k c := by
  unfold tOf
  split_ifs with h1
  · simp
  · unfold depPowZU
    split_ifs with h2
    · have : q.toNat - 1 = (q.toNat - 2) + 1 := by omega
      rw [this]
      simp [depPowU]
    · simp

/-- **`step` keeps the value, the realization, the field and the function semantics.** -/
theorem step_spec (e e' : UE) (h : step e = some e') (x : E) (ρ : UE → E) (hx : x′ = 1)
    (hRF : RealizesF x ρ e) (hG : Gen Kc x ρ e) :
    ∃ ρ' : UE → E, RealizesF x ρ' e' ∧ Gen Kc x ρ' e' ∧ UE.val x ρ' e' = UE.val x ρ e := by
  unfold step at h
  obtain ⟨b, hb, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨a, ha, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with hab
  obtain ⟨q, hq, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hz, hok⟩ := hc
  have hq0 : q ≠ 0 := by
    intro h0; subst h0; simp [qs] at hq
  have hv := propZ_val x ρ e a b q hRF.1 hx hz
  have hrel := hRF.2.1 a b (mem_args ha) (mem_args hb) q 1 (by rw [hv]; push_cast; ring)
  refine ⟨_, repl_F (.exp b) (tOf a q) _ e hok (tOf_ne_exp a q) (tOf_ne_root a q) x ρ hRF hG ?_⟩
  rw [val_tOf x ρ a q hq0, hrel, zpow_one]
  rfl

end Sem

/-- **At most `k` steps, then `D`.** -/
def run (D : UE → Option Bool) : ℕ → UE → Option Bool
  | 0, e => D e
  | k + 1, e =>
    match step e with
    | some e' => run D k e'
    | none => D e

theorem run_ok (D : UE → Option Bool) (hD : UOKF D) : ∀ k, UOKF (run D k)
  | 0 => hD
  | k + 1 => by
    intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hRF hG
    unfold run at h
    split at h
    · next e' he =>
      obtain ⟨ρ', hRF', hG', hv'⟩ := step_spec e e' he x ρ hx hRF hG
      rw [← hv']
      exact run_ok D hD k e' ans h Kc E hC hconst x ρ' hx hRF' hG'
    · exact hD e ans h Kc E hC hconst x ρ hx hRF hG

/-- The bound on the steps. -/
def maxSteps : ℕ := 8

end EDN

/-- **The decision after the dependent exponentials with transcendental arguments are written
as powers of one node** (at least one replacement), by `D`. -/
def edDecide (D : UE → Option Bool) (e : UE) : Option Bool :=
  match EDN.step e with
  | some e' => EDN.run D EDN.maxSteps e'
  | none => none

theorem edDecide_ok (D : UE → Option Bool) (hD : UOKF D) : UOKF (edDecide D) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hRF hG
  unfold edDecide at h
  split at h
  · next e' he =>
    obtain ⟨ρ', hRF', hG', hv'⟩ := EDN.step_spec e e' he x ρ hx hRF hG
    rw [← hv']
    exact EDN.run_ok D hD _ e' ans h Kc E hC hconst x ρ' hx hRF' hG'
  · cases h

/-- **The decider on the normal form**: `depDecide` when dependent polynomial exponentials are
left, else `uDecideS` with the search `srch`. -/
def edBase (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  if depOK e then depDecide srch true e else uDecideS (srch e) e

theorem edBase_ok (srch : UE → (α : Type) → (UCert → Option α) → Option α) :
    UOKF (edBase srch) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hRF hG
  unfold edBase at h
  split_ifs at h
  · exact depDecide_spec srch true e ans h hC hconst x ρ hx hRF hG
  · exact uDecideS_spec _ e ans h hC hconst x ρ hx hRF.1 hG

/-- **`edDecide` with `edBase`.** -/
def edDecideU (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  edDecide (edBase srch) e

/-- **Every answer of `edDecideU` is the decision in the function semantics** (`RealizesF`:
`exp(q a) = exp(a)^q` for the exponential nodes, the roots of one radicand powers of one
branch), in every differential field generated over its constants by `x` and the values of the
nodes. -/
theorem edDecideU_spec (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : edDecideU srch e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hRF : RealizesF x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  edDecide_ok _ (edBase_ok srch) e ans h Kc E hC hconst x ρ hx hRF hG

end Uni
