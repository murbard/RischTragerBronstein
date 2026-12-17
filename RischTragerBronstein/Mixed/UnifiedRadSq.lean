import RischTragerBronstein.Mixed.UnifiedRadNorm
import RischTragerBronstein.Mixed.UnifiedRadNormG
import RischTragerBronstein.Mixed.UnifiedTrigSub

/-!
# A radical of a rational function with a square factor, beside any other nodes (a147)

`y = root(n, a)` a node of `e` with `a = N/D ∈ ℚ(x)`. With `N Dⁿ⁻¹ = r₀ snⁿ` (`KS.rootSplit`,
`r₀` free of `n`-th powers; untrusted, checked as `N sdⁿ = D r₀ snⁿ`, `sd = D`) and the new node
`y' = root(n, r₀)`, `y = y' sn/sd`: `√(x²(x² + 1)) = x √(x² + 1)`, `√((x² + 1)/x²) = √(x² + 1)/x`.
`uDecideRN` (`UnifiedRadNorm.lean`) and `OneRad.rnRunD` do this when `y` is the only node; here
the other nodes stay (`√(x²(x² + 1)) e^{x²}`, `acsch` read as a logarithm of a radical):

* `e₁ = e + 0 · y'` is realized by the values of `e` and `y' ↦ y sd/sn`
  (`(y sd/sn)ⁿ = (N/D) sdⁿ/snⁿ = r₀`), generates the same field, has the same value (`sq_add`);
* `e₂ = repl y (y' sn/sd) e₁` (`repl_core`) is realized, generates the same field, has the same
  value; `e₂ = e₃ + 0 · y'` with `y'` a node of `e₃`, so `e₃` too (`sq_drop`).

`RSQ.sqRun D` decides `e` by `D` on `e₃` (`RSQ.sqRun_ok : UOK D → UOK (sqRun D)`): the reading
of `y` as `y' sn/sd` (the cofactor `co = sn/sd`; a139's display `y = R/co`) without certificate
data, for `rtb --nocert`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace RSQ

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- **The plan** (the tool's choice of the radical): the first node `root(n, a)`, `n ≥ 2`,
`a = N/D ∈ ℚ(x)`, whose normalization `N Dⁿ⁻¹ = r₀ snⁿ` moves a factor out (`sn` or `D` not
constant), `r₀` not constant: `(n, a, N, D, r₀, sn)`. -/
def plan (e : UE) : Option (ℕ × UE × CPoly ℚ × CPoly ℚ × CPoly ℚ × CPoly ℚ) :=
  e.nodes.findSome? fun y ↦
    match y with
    | .root n a =>
      if n < 2 then none else
      match ratOf a with
      | some ND =>
        let sr := KS.rootSplit n (trim (CPoly.mul ND.1 (cpowN ND.2 (n - 1))))
        let r₀ := trim sr.1
        let sn := trim sr.2
        if r₀.length < 2 ∨ (sn.length ≤ 1 ∧ (trim ND.2).length ≤ 1) then none
        else some (n, a, ND.1, ND.2, r₀, sn)
      | none => none
    | _ => none

/-- The new node `root(n, r₀)`. -/
def newY (n : ℕ) (r₀ : CPoly ℚ) : UE := .root n (ofPolyU r₀)

/-- `e + 0 · y'`. -/
def e₁ (e y' : UE) : UE := .add e (.mul (.cst 0) y')

/-- **The checks** of a plan: `a = N/D`, `N Dⁿ = D r₀ snⁿ`, `D`, `sn` nonzero, `y` a node of `e`
and `y'` not one. -/
def chk (e : UE) (n : ℕ) (a : UE) (N D r₀ sn : CPoly ℚ) : Bool :=
  decide (ratOf a = some (N, D)) && decide (0 < n) && !CPoly.isZero D && !CPoly.isZero sn &&
    CPoly.isZero (CPoly.sub (CPoly.mul N (cpowN D n)) (CPoly.mul D (CPoly.mul r₀ (cpowN sn n)))) &&
    decide (UE.root n a ∈ e.nodes) && decide (newY n r₀ ∉ e.nodes)

/-- **One reading**, with its checks: `e₃`. -/
def step (e : UE) : Option UE :=
  match plan e with
  | some (n, a, N, D, r₀, sn) =>
    let y' := newY n r₀
    let t := rnT n r₀ sn D
    let f₂ := repl (.root n a) t (e₁ e y')
    match f₂ with
    | .add f₃ (.mul c z) =>
      if chk e n a N D r₀ sn && replOK (.root n a) t f₂ (e₁ e y') && decide (c = .cst 0) &&
          decide (z = y') &&
          f₂.nodes.all (fun s ↦ decide (s ∈ f₃.nodes)) then some f₃
      else none
    | _ => none
  | none => none

/-- **The decision after the reading** (`none` without one). -/
def sqRun (D : UE → Option Bool) (e : UE) : Option Bool :=
  (step e).bind D

universe u

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the five clauses of `Realizes`
/-- **The new node added**: `e + 0 · y'` with `y' ↦ y D/sn`. -/
theorem sq_add (e : UE) (n : ℕ) (a : UE) (N D r₀ sn : CPoly ℚ)
    (hok : chk e n a N D r₀ sn = true)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) :
    let ρ₁ := Function.update ρ (newY n r₀) (ρ (.root n a) * P x D / P x sn)
    Realizes x ρ₁ (e₁ e (newY n r₀)) ∧ Gen Kc x ρ₁ (e₁ e (newY n r₀)) ∧
      UE.val x ρ₁ (e₁ e (newY n r₀)) = UE.val x ρ e ∧
      ρ₁ (.root n a) = ρ (.root n a) ∧
      ρ₁ (newY n r₀) = ρ (.root n a) * P x D / P x sn ∧ P x D ≠ 0 ∧ P x sn ≠ 0 := by
  intro ρ₁
  classical
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨⟨hND, hn⟩, hD0⟩, hsn0⟩, hid⟩, hyn⟩, hy'⟩ := hok
  set y' := newY n r₀ with hy'def
  have hP : ∀ q : CPoly ℚ, CPoly.isZero q = false → P x q ≠ 0 := fun q hq ↦
    P_ne_zero hC x hx q hq
  have hPD := hP _ hD0
  have hPsn := hP _ hsn0
  have hA : UE.val x ρ a = P x N / P x D := ratOf_val x ρ hP a (N, D) hND
  have hidP : P x N * P x D ^ n = P x D * (P x r₀ * P x sn ^ n) := by
    have h0 := (CPoly.isZero_iff _).mp hid
    have : P x (CPoly.sub (CPoly.mul N (cpowN D n))
        (CPoly.mul D (CPoly.mul r₀ (cpowN sn n)))) = 0 := by unfold P; rw [h0, map_zero]
    rw [P_sub, P_mul, P_mul, P_mul, P_cpowN, P_cpowN] at this
    exact sub_eq_zero.mp this
  -- agreement on the nodes of `e`
  have hag : ∀ s ∈ e.nodes, ρ₁ s = ρ s := fun s hs ↦ by
    have : s ≠ y' := fun h ↦ hy' (h ▸ hs)
    exact Function.update_of_ne this _ _
  have hvc : ∀ w : UE, (∀ s ∈ w.nodes, s ∈ e.nodes) → UE.val x ρ₁ w = UE.val x ρ w :=
    fun w hw ↦ val_congr x ρ₁ ρ w fun s hs ↦ hag s (hw s hs)
  have hy'v : ρ₁ y' = ρ (.root n a) * P x D / P x sn := Function.update_self _ _ _
  -- the nodes of `e₁`
  have hsub : ∀ s ∈ (e₁ e y').nodes, s ∈ e.nodes ∨ s = y' := by
    intro s hs
    simp only [e₁, hy'def, newY, UE.nodes, ofPolyU_nodes, List.mem_append, List.mem_singleton,
      List.not_mem_nil, false_or, List.nil_append] at hs
    rcases hs with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hnode : ∀ s ∈ e.nodes, ∀ r ∈ s.nodes, r ∈ e.nodes := fun s hs r hr ↦ nodes_sub e s hs r hr
  have hself : ∀ (b : UE) (s : UE), s ∈ e.nodes → (∀ r ∈ b.nodes, r ∈ s.nodes) →
      UE.val x ρ₁ b = UE.val x ρ b := fun b s hs hb ↦ hvc b fun r hr ↦ hnode s hs r (hb r hr)
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
  refine ⟨⟨fun k b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, fun c hb hc Pq hP' ↦ ?_⟩,
    fun z ↦ ?_, ?_, hag _ hyn, hy'v, hPD, hPsn⟩
  · rcases hsub _ hb with h | h
    · rw [hag _ h, hself b _ h (fun r hr ↦ by simp [UE.nodes, hr])]
      exact hRr k b h
    · rw [h, hy'v]
      simp only [hy'def, newY] at h
      obtain ⟨hk, hb'⟩ := UE.root.inj h
      subst hk hb'
      rw [ofPolyU_val]
      have hyn' : ρ (.root k a) ^ k = P x N / P x D := by rw [← hA]; exact hRr k a hyn
      rw [div_pow, mul_pow, hyn']
      field_simp
      linear_combination hidP
  · rcases hsub _ hb with h | h
    · rw [hag _ h, hself b _ h (fun r hr ↦ by simp [UE.nodes, hr])]
      exact hRe b h
    · simp [hy'def, newY] at h
  · rcases hsub _ hb with h | h
    · rw [hag _ h, hself b _ h (fun r hr ↦ by simp [UE.nodes, hr])]
      exact hRl b h
    · simp [hy'def, newY] at h
  · rcases hsub _ hb with h | h
    · rw [hag _ h, hself b _ h (fun r hr ↦ by simp [UE.nodes, hr])]
      exact hRa b h
    · simp [hy'def, newY] at h
  · rcases hsub _ hb with h | h
    · rw [hag _ h]
      exact hRt c h hc Pq hP'
    · simp [hy'def, newY] at h
  · refine adjoin.mono Kc _ _ ?_ (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨s, ?_, hag s hs⟩
      change s ∈ (e₁ e y').nodes
      simp only [e₁, UE.nodes, List.mem_append]
      exact Or.inl hs
  · simp only [e₁, UE.val, Rat.cast_zero, zero_mul, add_zero]
    exact hvc e fun s hs ↦ hs

set_option maxHeartbeats 1600000 in
-- the reading and the padding dropped
/-- **`sqRun` is correct** for a correct decision function. -/
theorem sqRun_ok (D : UE → Option Bool) (hD : UOK D) : UOK (sqRun D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold sqRun at h
  obtain ⟨e₃, hst, h⟩ := Option.bind_eq_some_iff.mp h
  unfold step at hst
  split at hst
  · next n a N Dn r₀ sn hpl =>
    simp only at hst
    split at hst
    · next f₃ c z hf₂ =>
      split_ifs at hst with hok
      obtain rfl := Option.some.inj hst
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
      obtain ⟨⟨⟨⟨hchk, hrep⟩, hc⟩, hz⟩, hall⟩ := hok
      subst hc
      obtain ⟨hR₁, hG₁, hv₁, hya, hyv, hPD, hPsn⟩ :=
        sq_add (Kc := K') e n a N Dn r₀ sn hchk hC x ρ hx hR hG
      rw [hf₂] at hrep
      obtain ⟨hR₂, hG₂, hv₂⟩ := repl_core _ _ _ _ hrep x _ hR₁ hG₁ (by
        simp only [rnT, UE.val, ofPolyU_val]
        rw [show UE.root n (ofPolyU r₀) = newY n r₀ from rfl, hyv, hya]
        field_simp)
      -- drop `0 · y'`
      set ρ₂ := fun m ↦ UE.val x (Function.update ρ (newY n r₀)
        (ρ (.root n a) * P x Dn / P x sn)) (repl (rnT n r₀ sn Dn) (.root n a) m)
      have hR₃ : Realizes x ρ₂ f₃ := realizes_mono (fun s hs ↦ by
        simp only [UE.nodes, List.mem_append]; exact Or.inl hs) hR₂
      have hG₃ : Gen K' x ρ₂ f₃ := by
        intro w
        refine adjoin.mono K' _ _ ?_ (hG₂ w)
        rintro v (rfl | ⟨s, hs, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨s, hall s (by rw [hf₂]; exact hs), rfl⟩
      have hv₃ : UE.val x ρ₂ f₃ = UE.val x ρ e := by
        rw [← hv₁, ← hv₂]
        simp only [UE.val, Rat.cast_zero, zero_mul, add_zero]
      have key := hD _ ans h K' F' hC hconst x ρ₂ hx hR₃ hG₃
      rw [hv₃] at key
      exact key
    · cases hst
  · cases hst

end RSQ

end Uni
