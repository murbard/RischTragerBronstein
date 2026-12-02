import RischTragerBronstein.Mixed.UnifiedAsinTX

/-!
# A constant node read as an arbitrary constant

`exp(2/3 + √6/2)` in a41#158: the certificate search of `AXS.cands` computes modulo a prime `ℓ`
in which `6` has no square root, and finds nothing; the same input with `exp(1)` in its place is
decided. A node `r` without `x` (an exponential, or a root of a nonzero rational) has a constant,
nonzero value; replaced by a fresh node `t = exp(c)` (`c ∈ ℚ`, `t` not a node of `e`), the new
expression `e' = repl r t e` is realized by the values `ρ' n = val ρ (repl t r n)` (so `ρ' t = ρ r`),
over the field of constants: the nodes that disappear are constants. A decision of `e'` correct in
every realization (whatever the constant value of `t`) is the decision of `e` (`cgen_core`,
`cgRun_ok`, `cgN_ok`). Nothing about the value of `r` is used.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- No `x`, and the roots of positive orders: the value is constant. -/
def cstX : UE → Bool
  | .x => false
  | .cst _ => true
  | .add a b => cstX a && cstX b
  | .mul a b => cstX a && cstX b
  | .neg a => cstX a
  | .inv a => cstX a
  | .root n a => decide (0 < n) && cstX a
  | .exp a => cstX a
  | .log a => cstX a
  | .atan a => cstX a

section Const

variable {E : Type} [Field E] [CharZero E] [Differential E]

/-- **An expression without `x` has a constant value** (its nodes realized). -/
lemma cstX_deriv (x : E) (ρ : UE → E) (e : UE) (hR : Realizes x ρ e) :
    ∀ m : UE, cstX m = true → (∀ n ∈ m.nodes, n ∈ e.nodes) → (UE.val x ρ m)′ = 0
  | .x, h, _ => by simp [cstX] at h
  | .cst q, _, _ => Differential.deriv_ratCast_L q
  | .add a b, h, hn => by
    simp only [cstX, Bool.and_eq_true] at h
    simp only [UE.val, Derivation.map_add]
    rw [cstX_deriv x ρ e hR a h.1 fun n hm ↦ hn n (by simp [UE.nodes, hm]),
      cstX_deriv x ρ e hR b h.2 fun n hm ↦ hn n (by simp [UE.nodes, hm]), add_zero]
  | .mul a b, h, hn => by
    simp only [cstX, Bool.and_eq_true] at h
    simp only [UE.val, Derivation.leibniz]
    rw [cstX_deriv x ρ e hR a h.1 fun n hm ↦ hn n (by simp [UE.nodes, hm]),
      cstX_deriv x ρ e hR b h.2 fun n hm ↦ hn n (by simp [UE.nodes, hm])]
    simp
  | .neg a, h, hn => by
    simp only [cstX] at h
    simp only [UE.val, Derivation.map_neg]
    rw [cstX_deriv x ρ e hR a h fun n hm ↦ hn n (by simpa [UE.nodes] using hm), neg_zero]
  | .inv a, h, hn => by
    simp only [cstX] at h
    have ha := cstX_deriv x ρ e hR a h fun n hm ↦ hn n (by simpa [UE.nodes] using hm)
    simp only [UE.val]
    rw [← one_div, Derivation.leibniz_div, ha]
    simp
  | .root k a, h, hn => by
    simp only [cstX, Bool.and_eq_true, decide_eq_true_eq] at h
    have ha := cstX_deriv x ρ e hR a h.2 fun n hm ↦ hn n (by simp [UE.nodes, hm])
    have hr := hR.1 k a (hn _ (by simp [UE.nodes]))
    change (ρ (.root k a))′ = 0
    by_cases h0 : ρ (.root k a) = 0
    · rw [h0, Derivation.map_zero]
    · have h1 := congrArg (fun z : E ↦ z′) hr
      simp only [Derivation.leibniz_pow, ha] at h1
      obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      subst hj
      simp only [Nat.add_one_sub_one, smul_eq_mul, nsmul_eq_mul] at h1
      have hne : ((j + 1 : ℕ) : E) * ρ (.root (j + 1) a) ^ j ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ h0)
      have h2 : ((j + 1 : ℕ) : E) * ρ (.root (j + 1) a) ^ j * (ρ (.root (j + 1) a))′ = 0 := by
        rw [← h1]; ring
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 hne
      · exact h3
  | .exp a, h, hn => by
    simp only [cstX] at h
    have ha := cstX_deriv x ρ e hR a h fun n hm ↦ hn n (by simp [UE.nodes, hm])
    change (ρ (.exp a))′ = 0
    rw [(hR.2.1 a (hn _ (by simp [UE.nodes]))).1, ha, zero_mul]
  | .log a, h, hn => by
    simp only [cstX] at h
    have ha := cstX_deriv x ρ e hR a h fun n hm ↦ hn n (by simp [UE.nodes, hm])
    change (ρ (.log a))′ = 0
    rw [(hR.2.2.1 a (hn _ (by simp [UE.nodes]))).1, ha, zero_div]
  | .atan a, h, hn => by
    simp only [cstX] at h
    have ha := cstX_deriv x ρ e hR a h fun n hm ↦ hn n (by simp [UE.nodes, hm])
    change (ρ (.atan a))′ = 0
    rw [(hR.2.2.2.1 a (hn _ (by simp [UE.nodes]))).1, ha, zero_div]

end Const

/-- **The checks of a generalization** of the constant node `r` of `e` into the fresh node `t`,
giving `e'`. -/
def cgOK (r t e' e : UE) : Bool :=
  decide (repl t r e' = e) && decide (t ∉ e.nodes) && decide (r ∈ e.nodes) && cstX r &&
  (match t with
    | .exp (.cst _) => true
    | _ => false) &&
  (match r with
    | .exp _ => true
    | .root _ (.cst q) => decide (q ≠ 0)
    | _ => false) &&
  e'.nodes.all (fun n' ↦ decide (n' = t) || decide (repl t r n' ∈ e.nodes)) &&
  e.nodes.all (fun n ↦ cstX n || decide (n ∈ e'.nodes.map (repl t r)))

set_option maxHeartbeats 1600000 in
/-- **A constant node generalized**: the new expression is realized over the field of constants,
generates the same field, and has the same value. -/
theorem cgen_core {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (r t e' e : UE) (hok : cgOK r t e' e = true) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    Realizes x (fun n ↦ UE.val x ρ (repl t r n)) e' ∧
      (∀ z : E, z ∈ adjoin (constants E) (insert x
        ((fun n ↦ UE.val x ρ (repl t r n)) '' {s | s ∈ e'.nodes}))) ∧
      UE.val x (fun n ↦ UE.val x ρ (repl t r n)) e' = UE.val x ρ e := by
  unfold cgOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hinv, hte⟩, hre⟩, hnr⟩, htc⟩, hrc⟩, hfwd⟩, hback⟩ := hok
  obtain ⟨c, rfl⟩ : ∃ c : ℚ, t = .exp (.cst c) := by
    split at htc
    · next c => exact ⟨c, rfl⟩
    · cases htc
  set ρ' : UE → E := fun n ↦ UE.val x ρ (repl (.exp (.cst c)) r n) with hρ'
  -- `repl t r t = r`
  have hrt : repl (.exp (.cst c)) r (.exp (.cst c)) = r := by simp [repl]
  have h1 : UE.val x ρ' (.exp (.cst c)) = UE.val x ρ r := by
    change UE.val x ρ (repl (.exp (.cst c)) r (.exp (.cst c))) = _
    rw [hrt]
  have hB := val_repl x ρ r (.exp (.cst c)) h1
  -- the value of `r`: constant, nonzero
  have hrn : ∀ s ∈ r.nodes, s ∈ e.nodes := fun s hs ↦ nodes_sub e r hre s hs
  have hr0 : (UE.val x ρ r)′ = 0 := cstX_deriv x ρ e hR r hnr hrn
  have hrv : UE.val x ρ r = ρ r := val_of_node x ρ e r hre
  have hrne : ρ r ≠ 0 := by
    split at hrc
    · next a => exact (hR.2.1 a hre).2
    · next k q =>
      simp only [decide_eq_true_eq] at hrc
      intro h0
      have h2 := hR.1 k (.cst q) hre
      have hk : 0 < k := by
        simp only [cstX, Bool.and_eq_true, decide_eq_true_eq] at hnr
        exact hnr.1
      change _ = ((q : ℚ) : E) at h2
      rw [h0, zero_pow (by omega)] at h2
      exact hrc (by exact_mod_cast h2.symm)
    · cases hrc
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
  refine ⟨⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
    fun c' hn hc P hP ↦ ?_⟩, fun z ↦ ?_, ?_⟩
  · have hne : UE.root k a ≠ .exp (.cst c) := by simp
    have e2 : repl (.exp (.cst c)) r (.root k a) = .root k (repl (.exp (.cst c)) r a) := by
      simp [repl]
    rcases hfwd _ hn with h | h
    · exact absurd h hne
    rw [e2] at h
    have := hRr k _ h
    show UE.val x ρ (repl (.exp (.cst c)) r (.root k a)) ^ k = _
    rw [e2, hB a]
    exact this
  · by_cases hat : UE.exp a = .exp (.cst c)
    · -- the new node: the constant value of `r`
      obtain rfl : a = .cst c := by injection hat
      show (UE.val x ρ (repl (.exp (.cst c)) r (.exp (.cst c))))′ =
          (UE.val x ρ' (.cst c))′ * UE.val x ρ (repl (.exp (.cst c)) r (.exp (.cst c))) ∧
        UE.val x ρ (repl (.exp (.cst c)) r (.exp (.cst c))) ≠ 0
      rw [hrt, hr0, hrv]
      exact ⟨by rw [show (UE.val x ρ' (.cst c))′ = 0 from Differential.deriv_ratCast_L c,
        zero_mul], hrne⟩
    · have e2 : repl (.exp (.cst c)) r (.exp a) = .exp (repl (.exp (.cst c)) r a) := by
        simp [repl, hat]
      rcases hfwd _ hn with h | h
      · exact absurd h hat
      rw [e2] at h
      have := hRe _ h
      show (UE.val x ρ (repl (.exp (.cst c)) r (.exp a)))′ =
          (UE.val x ρ' a)′ * UE.val x ρ (repl (.exp (.cst c)) r (.exp a)) ∧
        UE.val x ρ (repl (.exp (.cst c)) r (.exp a)) ≠ 0
      rw [e2, hB a]
      exact this
  · have hne : UE.log a ≠ .exp (.cst c) := by simp
    have e2 : repl (.exp (.cst c)) r (.log a) = .log (repl (.exp (.cst c)) r a) := by
      simp [repl]
    rcases hfwd _ hn with h | h
    · exact absurd h hne
    rw [e2] at h
    have := hRl _ h
    show (UE.val x ρ (repl (.exp (.cst c)) r (.log a)))′ =
        (UE.val x ρ' a)′ / UE.val x ρ' a ∧ UE.val x ρ' a ≠ 0
    rw [e2, hB a]
    exact this
  · have hne : UE.atan a ≠ .exp (.cst c) := by simp
    have e2 : repl (.exp (.cst c)) r (.atan a) = .atan (repl (.exp (.cst c)) r a) := by
      simp [repl]
    rcases hfwd _ hn with h | h
    · exact absurd h hne
    rw [e2] at h
    have := hRa _ h
    show (UE.val x ρ (repl (.exp (.cst c)) r (.atan a)))′ =
        (UE.val x ρ' a)′ / (1 + UE.val x ρ' a ^ 2) ∧ 1 + UE.val x ρ' a ^ 2 ≠ 0
    rw [e2, hB a]
    exact this
  · have hne : UE.log (.cst c') ≠ .exp (.cst c) := by simp
    have e2 : repl (.exp (.cst c)) r (.log (.cst c')) = .log (.cst c') := by simp [repl]
    rcases hfwd _ hn with h | h
    · exact absurd h hne
    rw [e2] at h
    have := hRt c' h hc P hP
    show P.eval₂ (algebraMap ℚ E) (UE.val x ρ (repl (.exp (.cst c)) r (.log (.cst c')))) ≠ 0
    rw [e2]
    exact this
  · -- the field, over the constants
    set S' := insert x (ρ' '' {s | s ∈ e'.nodes}) with hS'
    have hcM : ∀ z : E, z′ = 0 → z ∈ adjoin (constants E) S' := fun z hz ↦
      (adjoin (constants E) S').algebraMap_mem (⟨z, hz⟩ : constants E)
    let M : IntermediateField Kc E :=
      { carrier := adjoin (constants E) S'
        mul_mem' := fun hk hl ↦ mul_mem hk hl
        one_mem' := one_mem _
        add_mem' := fun hk hl ↦ add_mem hk hl
        zero_mem' := zero_mem _
        algebraMap_mem' := fun k ↦ hcM _ (by rw [deriv_algebraMap, hC, map_zero])
        inv_mem' := fun k hk ↦ inv_mem hk }
    have hxM : x ∈ adjoin (constants E) S' := subset_adjoin _ _ (Set.mem_insert _ _)
    have : adjoin Kc (insert x (ρ '' {t | t ∈ e.nodes})) ≤ M := adjoin_le_iff.mpr (by
      rintro w (rfl | ⟨n, hn, rfl⟩)
      · exact hxM
      · rcases hback n hn with h | h
        · rw [← val_of_node x ρ e n hn]
          exact hcM _ (cstX_deriv x ρ e (⟨hRr, hRe, hRl, hRa, hRt⟩) n h
            fun s hs ↦ nodes_sub e n hn s hs)
        · obtain ⟨n', hn', rfl⟩ := List.mem_map.mp h
          refine subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨n', hn', ?_⟩)
          exact val_of_node x ρ e _ hn)
    exact this (hG z)
  · rw [hB e', hinv]

/-- **The decision after the generalization** of the constant node `r` into `t`. -/
def cgRun (D : UE → Option Bool) (r t : UE) (e : UE) : Option Bool :=
  if cgOK r t (repl r t e) e then D (repl r t e) else none

lemma cgRun_ok (D : UE → Option Bool) (hD : UOK D) (r t : UE) : UOK (cgRun D r t) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold cgRun at h
  split_ifs at h with hok
  obtain ⟨hR', hG', hval⟩ := cgen_core r t _ e hok hC x ρ hR hG
  let _ : Differential (constants F') := ⟨0⟩
  have hDA : DifferentialAlgebra (constants F') F' := ⟨fun c ↦ c.2⟩
  have hch : CharZero (constants F') := ⟨fun m n h ↦ by
    have := congrArg (fun z : constants F' ↦ (z : F')) h
    simpa using this⟩
  have key := hD _ ans h (constants F') F' (fun _ ↦ rfl) (fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩) x _ hx hR'
    hG'
  rw [hval] at key
  exact key

/-! ### The plan (untrusted) -/

/-- A root of a rational constant inside. -/
def hasCstRoot : UE → Bool
  | .x => false
  | .cst _ => false
  | .add a b => hasCstRoot a || hasCstRoot b
  | .mul a b => hasCstRoot a || hasCstRoot b
  | .neg a => hasCstRoot a
  | .inv a => hasCstRoot a
  | .root _ a => (match a with
    | .cst _ => true
    | _ => false) || hasCstRoot a
  | .exp a => hasCstRoot a
  | .log a => hasCstRoot a
  | .atan a => hasCstRoot a

/-- The outermost constant node with a root of a rational constant inside (an exponential, or the
root itself), and a fresh `exp(k)`. -/
def cgPlan (e : UE) : Option (UE × UE) := do
  let ns := e.nodes.eraseDups
  let cs := ns.filter fun n ↦ cstX n && hasCstRoot n && match n with
    | .exp _ => true
    | .root _ (.cst q) => q ≠ 0
    | _ => false
  let r ← cs.find? fun n ↦ !(cs.any fun m ↦ m != n && decide (n ∈ m.nodes))
  let k ← (List.range 64).find? fun k ↦ !decide (UE.exp (.cst ((k + 1 : ℕ) : ℚ)) ∈ ns)
  pure (r, .exp (.cst ((k + 1 : ℕ) : ℚ)))

/-- **The constant nodes generalized in turn** (at most `fuel` of them), then `D`. -/
def cgN (D : UE → Option Bool) : ℕ → UE → Option Bool
  | 0, e => D e
  | fuel + 1, e =>
    match cgPlan e with
    | some (r, t) => if cgOK r t (repl r t e) e then cgN D fuel (repl r t e) else none
    | none => D e

lemma cgN_ok (D : UE → Option Bool) (hD : UOK D) : ∀ fuel, UOK (cgN D fuel)
  | 0 => hD
  | fuel + 1 => by
    intro e ans h
    unfold cgN at h
    split at h
    · next r t _ =>
      have h' : cgRun (cgN D fuel) r t e = some ans := by
        unfold cgRun
        split_ifs at h ⊢
        exact h
      exact cgRun_ok _ (cgN_ok D hD fuel) r t e ans h'
    · exact hD e ans h

/-- **`axS` after the real branch of one root, the constant nodes generalized** (a41#158:
`exp(2/3 + √6/2)`). -/
def axBC (e : UE) : Option Bool :=
  match brFind e with
  | some pl => brRun (cgN AX.axS 3) pl e
  | none => none

/-- **`axBC` is correct** under `RealBranch` for the plan of `brFind`. -/
theorem axBC_spec (e : UE) (ans : Bool) (h : axBC e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB : ∀ pl, brFind e = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold axBC at h
  split at h
  next pl hpl =>
    exact brRun_spec _ (cgN_ok _ AX.axS_ok 3) pl e ans h hC hconst x ρ hx hR hG (hB pl hpl)
  next => cases h

/-- When to try `axBC` (the tool's choice): an arcsine, and a constant node with a root of a
rational constant inside. -/
def axBCGate (e : UE) : Bool := AX.axGate e && (cgPlan e).isSome

end Uni
