import RischTragerBronstein.Mixed.Unified

/-!
# a164's split reading, proved (a168)

a164's route (`a164SplitText` in `CLI/Parse.lean`) reads a quotient whose numerator has one
factor that is a sum as the sum of the terms of that factor over the common denominator, the
factors common to a term and the denominator cancelled (A0517). Here the reading is computed on
`UE` (`splitU`, the mirror of the CLI's `PE.a164Split`: `facU`, `cancelU`, `mkU`, `termsU`) and

* **`split_val`**: in every field, `val p = Σ val tᵢ` for the parts `tᵢ` of `splitU p`, wherever no
  denominator of `p` vanishes (`InvNZ`: every `inv a` met through sums, products, negations and
  inverses has `val a ≠ 0`). The cancelled factors are denominators of the input, so the
  condition is that the input is defined at the point: for the real functions (`ℝ`, the value
  of each node at `t`) it holds at every `t` where the input is defined, for the germs wherever
  the input's denominators are not the zero germ.

No axiom: `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false

namespace Uni

namespace RM

/-- A product: its constant, the factors of its numerator and those of its denominator (the
mirror of `PE.a164Fac`). -/
def facU : UE → ℚ × List UE × List UE
  | .mul a b =>
    let r₁ := facU a
    let r₂ := facU b
    (r₁.1 * r₂.1, r₁.2.1 ++ r₂.2.1, r₁.2.2 ++ r₂.2.2)
  | .neg a => let r := facU a; (-r.1, r.2.1, r.2.2)
  | .cst q => (q, [], [])
  | .inv a => let r := facU a; (if r.1 = 0 then 0 else r.1⁻¹, r.2.2, r.2.1)
  | e => (1, [e], [])

/-- The factors of `n` that occur in `d` removed from both, once each (`a164Cancel`). -/
def cancelU : List UE → List UE → List UE × List UE
  | [], d => ([], d)
  | f :: n, d =>
    if d.contains f then cancelU n (d.erase f)
    else let r := cancelU n d; (f :: r.1, r.2)

/-- A product of a list (`a164Mk`'s `pr`). -/
def prU (l : List UE) : UE :=
  (l.foldl (fun (acc : Option UE) (f : UE) ↦ some ((acc.map fun a ↦ UE.mul a f).getD f)) none).getD
    (.cst 1)

/-- `c · ∏ n / ∏ d` (`a164Mk`). -/
def mkU (c : ℚ) (n d : List UE) : UE :=
  let num : UE := if c = 1 then prU n else if n.isEmpty then .cst c else .mul (.cst c) (prU n)
  if d.isEmpty then num else .mul num (.inv (prU d))

/-- The top-level terms of a sum (`PE.terms`). -/
def termsU : UE → List UE
  | .add a b => termsU a ++ termsU b
  | .neg a => (termsU a).map UE.neg
  | e => [e]

/-- A list of terms as a sum (`sumPE`). -/
def sumU : List UE → UE
  | [] => .cst 0
  | [t] => t
  | t :: r => .add t (sumU r)

/-- **The split reading** (the mirror of `PE.a164Split`). -/
def splitU (p : UE) : Option (List UE) :=
  let r := facU p
  if r.2.2.isEmpty then none
  else match r.2.1.filter fun f ↦ decide (2 ≤ (termsU f).length) with
    | [sm] =>
      let rest := r.2.1.erase sm
      let ts := (termsU sm).map fun t ↦
        let rt := facU t
        let nd := cancelU (rest ++ rt.2.1) (r.2.2 ++ rt.2.2)
        mkU (r.1 * rt.1) nd.1 nd.2
      if ts.length < 2 then none else some ts
    | _ => none

section Field

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

/-- The product of the values. -/
noncomputable def prV (l : List UE) : E := (l.map (UE.val x ρ)).prod

/-- **No denominator vanishes** (through sums, products, negations and inverses): the input is
defined at the point. -/
def InvNZ : UE → Prop
  | .add a b => InvNZ a ∧ InvNZ b
  | .mul a b => InvNZ a ∧ InvNZ b
  | .neg a => InvNZ a
  | .inv a => InvNZ a ∧ UE.val x ρ a ≠ 0
  | _ => True

lemma prV_append (l₁ l₂ : List UE) : prV x ρ (l₁ ++ l₂) = prV x ρ l₁ * prV x ρ l₂ := by
  simp [prV]

lemma facU_val : ∀ e : UE,
    UE.val x ρ e = ((facU e).1 : E) * prV x ρ (facU e).2.1 * (prV x ρ (facU e).2.2)⁻¹
  | .mul a b => by
    simp only [facU, UE.val, prV_append, facU_val a, facU_val b, Rat.cast_mul]
    rw [mul_inv]
    ring
  | .neg a => by
    simp only [facU, UE.val, facU_val a]
    push_cast
    ring
  | .cst q => by simp [facU, UE.val, prV]
  | .inv a => by
    simp only [facU, UE.val, facU_val a]
    have h : ((if (facU a).1 = 0 then 0 else (facU a).1⁻¹ : ℚ) : E) = ((facU a).1 : E)⁻¹ := by
      split_ifs with h0
      · rw [h0]; simp
      · rw [Rat.cast_inv]
    rw [h, mul_inv, mul_inv, inv_inv]
    ring
  | .x => by simp [facU, prV]
  | .root _ _ => by simp [facU, prV]
  | .exp _ => by simp [facU, prV]
  | .log _ => by simp [facU, prV]
  | .atan _ => by simp [facU, prV]
  | .add _ _ => by simp [facU, prV]

/-- The denominators of a product are nonzero, and so are the factors of its numerator when the
product is. -/
lemma facU_nz : ∀ e : UE, InvNZ x ρ e →
    (∀ f ∈ (facU e).2.2, UE.val x ρ f ≠ 0) ∧
      (UE.val x ρ e ≠ 0 → ∀ f ∈ (facU e).2.1, UE.val x ρ f ≠ 0)
  | .mul a b, h => by
    obtain ⟨ha1, ha2⟩ := facU_nz a h.1
    obtain ⟨hb1, hb2⟩ := facU_nz b h.2
    refine ⟨fun f hf ↦ ?_, fun hv f hf ↦ ?_⟩
    · rcases List.mem_append.mp hf with hf | hf
      · exact ha1 f hf
      · exact hb1 f hf
    · simp only [UE.val, mul_ne_zero_iff] at hv
      rcases List.mem_append.mp hf with hf | hf
      · exact ha2 hv.1 f hf
      · exact hb2 hv.2 f hf
  | .neg a, h => by
    obtain ⟨ha1, ha2⟩ := facU_nz a h
    exact ⟨ha1, fun hv ↦ ha2 (by simpa [UE.val] using hv)⟩
  | .cst q, _ => by simp [facU]
  | .inv a, h => by
    obtain ⟨ha1, ha2⟩ := facU_nz a h.1
    exact ⟨ha2 h.2, fun _ ↦ ha1⟩
  | .x, _ => ⟨by simp [facU], fun hv f hf ↦ by simp [facU] at hf; rw [hf]; exact hv⟩
  | .root _ _, _ => ⟨by simp [facU], fun hv f hf ↦ by simp [facU] at hf; rw [hf]; exact hv⟩
  | .exp _, _ => ⟨by simp [facU], fun hv f hf ↦ by simp [facU] at hf; rw [hf]; exact hv⟩
  | .log _, _ => ⟨by simp [facU], fun hv f hf ↦ by simp [facU] at hf; rw [hf]; exact hv⟩
  | .atan _, _ => ⟨by simp [facU], fun hv f hf ↦ by simp [facU] at hf; rw [hf]; exact hv⟩
  | .add _ _, _ => ⟨by simp [facU], fun hv f hf ↦ by simp [facU] at hf; rw [hf]; exact hv⟩

/-- `InvNZ` holds for the factors of a product. -/
lemma facU_inv : ∀ e : UE, InvNZ x ρ e → ∀ f ∈ (facU e).2.1 ++ (facU e).2.2, InvNZ x ρ f
  | .mul a b, h, f, hf => by
    simp only [facU, List.mem_append] at hf
    rcases hf with (hf | hf) | (hf | hf)
    · exact facU_inv a h.1 f (List.mem_append_left _ hf)
    · exact facU_inv b h.2 f (List.mem_append_left _ hf)
    · exact facU_inv a h.1 f (List.mem_append_right _ hf)
    · exact facU_inv b h.2 f (List.mem_append_right _ hf)
  | .neg a, h, f, hf => facU_inv a h f hf
  | .cst _, _, f, hf => by simp [facU] at hf
  | .inv a, h, f, hf => by
    simp only [facU, List.mem_append] at hf
    rcases hf with hf | hf
    · exact facU_inv a h.1 f (List.mem_append_right _ hf)
    · exact facU_inv a h.1 f (List.mem_append_left _ hf)
  | .x, h, f, hf => by simp [facU] at hf; rw [hf]; exact h
  | .root _ _, h, f, hf => by simp [facU] at hf; rw [hf]; exact h
  | .exp _, h, f, hf => by simp [facU] at hf; rw [hf]; exact h
  | .log _, h, f, hf => by simp [facU] at hf; rw [hf]; exact h
  | .atan _, h, f, hf => by simp [facU] at hf; rw [hf]; exact h
  | .add _ _, h, f, hf => by simp [facU] at hf; rw [hf]; exact h

lemma termsU_val : ∀ e : UE, UE.val x ρ e = ((termsU e).map (UE.val x ρ)).sum
  | .add a b => by simp [termsU, UE.val, termsU_val a, termsU_val b]
  | .neg a => by
    have key : ∀ l : List UE, ((l.map UE.neg).map (UE.val x ρ)).sum =
        -(l.map (UE.val x ρ)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, UE.val]; ring
    simp only [termsU, UE.val, termsU_val a, key]
  | .x => by simp [termsU]
  | .cst _ => by simp [termsU]
  | .mul _ _ => by simp [termsU]
  | .inv _ => by simp [termsU]
  | .root _ _ => by simp [termsU]
  | .exp _ => by simp [termsU]
  | .log _ => by simp [termsU]
  | .atan _ => by simp [termsU]

lemma termsU_inv : ∀ e : UE, InvNZ x ρ e → ∀ t ∈ termsU e, InvNZ x ρ t
  | .add a b, h, t, ht => by
    rcases List.mem_append.mp ht with ht | ht
    · exact termsU_inv a h.1 t ht
    · exact termsU_inv b h.2 t ht
  | .neg a, h, t, ht => by
    simp only [termsU, List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact termsU_inv a h u hu
  | .x, h, t, ht => by simp [termsU] at ht; rw [ht]; exact h
  | .cst _, h, t, ht => by simp [termsU] at ht; rw [ht]; exact h
  | .mul _ _, h, t, ht => by simp [termsU] at ht; rw [ht]; exact h
  | .inv _, h, t, ht => by simp [termsU] at ht; rw [ht]; exact h
  | .root _ _, h, t, ht => by simp [termsU] at ht; rw [ht]; exact h
  | .exp _, h, t, ht => by simp [termsU] at ht; rw [ht]; exact h
  | .log _, h, t, ht => by simp [termsU] at ht; rw [ht]; exact h
  | .atan _, h, t, ht => by simp [termsU] at ht; rw [ht]; exact h

/-- **The cancellation**: `∏ n / ∏ d = ∏ n' / ∏ d'` when the factors of `d` are nonzero. -/
lemma cancelU_val : ∀ (n d : List UE), (∀ f ∈ d, UE.val x ρ f ≠ 0) →
    prV x ρ n * (prV x ρ d)⁻¹ = prV x ρ (cancelU n d).1 * (prV x ρ (cancelU n d).2)⁻¹
  | [], d, _ => by simp [cancelU]
  | f :: n, d, hd => by
    simp only [cancelU]
    split_ifs with hf
    · have hf' : f ∈ d := List.contains_iff_mem.mp hf
      have hd' : ∀ g ∈ d.erase f, UE.val x ρ g ≠ 0 := fun g hg ↦ hd g (List.mem_of_mem_erase hg)
      rw [← cancelU_val n (d.erase f) hd']
      have hp : prV x ρ d = UE.val x ρ f * prV x ρ (d.erase f) := by
        unfold prV
        rw [← List.prod_cons, ← List.map_cons]
        exact ((List.perm_cons_erase hf').map _).prod_eq
      have h0 := hd f hf'
      simp only [prV, List.map_cons, List.prod_cons] at hp ⊢
      rw [hp, mul_inv]
      field_simp
    · simp only
      rw [prV, List.map_cons, List.prod_cons, mul_assoc, ← prV, cancelU_val n d hd]
      simp [prV, mul_assoc]

lemma prU_val (l : List UE) : UE.val x ρ (prU l) = prV x ρ l := by
  have key : ∀ (l : List UE) (o : Option UE),
      UE.val x ρ ((l.foldl (fun (acc : Option UE) (f : UE) ↦
        some ((acc.map fun a ↦ UE.mul a f).getD f)) o).getD (.cst 1)) =
        (o.map (UE.val x ρ)).getD 1 * prV x ρ l := by
    intro l
    induction l with
    | nil => intro o; cases o <;> simp [prV, UE.val]
    | cons f l ih =>
      intro o
      rw [List.foldl_cons, ih]
      cases o <;> simp [prV, UE.val, mul_assoc]
  rw [prU, key l none]
  simp

lemma mkU_val (c : ℚ) (n d : List UE) :
    UE.val x ρ (mkU c n d) = (c : E) * prV x ρ n * (prV x ρ d)⁻¹ := by
  have hnum : UE.val x ρ (if c = 1 then prU n else if n.isEmpty then .cst c
      else .mul (.cst c) (prU n)) = (c : E) * prV x ρ n := by
    split_ifs with h1 h2
    · rw [prU_val, h1]; simp
    · rw [List.isEmpty_iff.mp h2]; simp [UE.val, prV]
    · simp [UE.val, prU_val]
  have hm : mkU c n d = if d.isEmpty then (if c = 1 then prU n else if n.isEmpty then .cst c
      else .mul (.cst c) (prU n)) else .mul (if c = 1 then prU n else if n.isEmpty then .cst c
      else .mul (.cst c) (prU n)) (.inv (prU d)) := rfl
  rw [hm]
  by_cases hd : d.isEmpty
  · simp only [hd, ↓reduceIte]; rw [hnum, List.isEmpty_iff.mp hd]; simp [prV]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]; rw [UE.val, hnum, UE.val, prU_val]

lemma sumU_val : ∀ l : List UE, UE.val x ρ (sumU l) = (l.map (UE.val x ρ)).sum
  | [] => by simp [sumU, UE.val]
  | [t] => by simp [sumU]
  | t :: s :: r => by
    show UE.val x ρ t + UE.val x ρ (sumU (s :: r)) = _
    rw [sumU_val (s :: r)]
    simp

/-- **The split reading is an identity wherever the input is defined**: `val p = Σ val tᵢ` for the
parts `tᵢ` of `splitU p`, in every field, when no denominator of `p` vanishes (`InvNZ`). -/
theorem split_val {p : UE} {ts : List UE} (h : splitU p = some ts) (hnz : InvNZ x ρ p) :
    UE.val x ρ p = UE.val x ρ (sumU ts) := by
  rw [sumU_val]
  unfold splitU at h
  simp only at h
  split_ifs at h with hd
  split at h
  next sm hsm =>
    split_ifs at h with hl
    simp only [Option.some.injEq] at h
    subst h
    have hsm' : sm ∈ (facU p).2.1 := by
      have : sm ∈ (facU p).2.1.filter fun f ↦ decide (2 ≤ (termsU f).length) := by
        rw [hsm]; exact List.mem_singleton_self _
      exact (List.mem_filter.mp this).1
    obtain ⟨hden, -⟩ := facU_nz x ρ p hnz
    have hsmI : InvNZ x ρ sm := facU_inv x ρ p hnz sm (List.mem_append_left _ hsm')
    have hprod : prV x ρ (facU p).2.1 = UE.val x ρ sm * prV x ρ ((facU p).2.1.erase sm) := by
      unfold prV
      rw [← List.prod_cons, ← List.map_cons]
      exact ((List.perm_cons_erase hsm').map _).prod_eq
    have hdist : ∀ (l : List UE) (f : UE → E) (A B C : E),
        A * ((l.map f).sum * B) * C = (l.map fun t ↦ A * (f t * B) * C).sum := by
      intro l f A B C
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
    rw [facU_val x ρ p, hprod, termsU_val x ρ sm, hdist, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    have htI := termsU_inv x ρ sm hsmI t ht
    obtain ⟨hdt, -⟩ := facU_nz x ρ t htI
    have hall : ∀ f ∈ (facU p).2.2 ++ (facU t).2.2, UE.val x ρ f ≠ 0 := by
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hden f hf
      · exact hdt f hf
    simp only [Function.comp]
    rw [mkU_val, mul_assoc _ (prV x ρ _), ← cancelU_val x ρ _ _ hall, facU_val x ρ t,
      prV_append, prV_append]
    push_cast
    rw [mul_inv]
    ring
  next => simp at h

end Field

end RM

end Uni
