import RischTragerBronstein.Mixed.LogLin

/-!
# `c₁^q c₂^q` used through their product, under `LogLin`

`A = exp(q log c₁)`, `B = exp(q log c₂)`, `q` linear (`q′ = m ≠ 0`), `c₁ c₂ ≠ 1`, the expression
using `A`, `B` only through `A B`, and `x` absent or only as a factor `1/x` (`2ˣ 3ˣ / x`).
With `λ = ρ(log c₁) + ρ(log c₂)`, non-zero by `LogLin` (it may be algebraic: nothing else is
assumed), the derivation is rescaled by `1/λ`: the variable is `y = λ x` and `U = A B` satisfies
`U′ = m U`, so the expression is `e₀ = mergeMul A B exp(m x)` (times `1/x`), with **rational
constants only**, decided by `uDecide0` in the field `N` of `e₀`; `E = N(A)`, `A` an exponential
over `N` (`subG_spec`). The value of `e₀` in `y` is the value of `e` (or `1/λ` times it), and
`hasElementaryIntegral_rescale_iff` transports the answer (`prodLLDecide_spec`).

Compared with `prodDecideL` (under `LogRel`, Hermite–Lindemann), the class is smaller (linear
`q`, homogeneous in `x`) — for other uses of `x` the answer may depend on the algebraic nature
of `λ`: `6ˣ (1/x − 1/x²)` is elementary when `λ = 1`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- `exp(m x)`. -/
def expMX (m : ℚ) : UE := .exp (.mul (.cst m) .x)

/-- The expression in `U = exp(m x)`: `mergeMul A B U e`, or `(1/x) · mergeMul A B U g` when
`e = g/x`. -/
def prodLLExpr (A B U e : UE) : Option UE :=
  if noX e then some (mergeMul A B U e) else
    match divX e with
    | some g => if noX g then some (.mul (.inv .x) (mergeMul A B U g)) else none
    | none => none

/-- **`c₁^q c₂^q` used through the product, under `LogLin`.** -/
def prodLL (q₁ : UE) (c₁ : ℚ) (q₂ : UE) (c₂ : ℚ) (e : UE) : Option Bool :=
  match polyOf q₁ with
  | some p₁ =>
    match CPoly.trim (CPoly.deriv p₁) with
    | [m] =>
      if decide (q₁ = q₂) && decide (0 < c₁) && decide (0 < c₂) && decide (c₁ * c₂ ≠ 1) &&
          nodesIn e [.log (.cst c₁), .exp (.mul q₁ (.log (.cst c₁))), .log (.cst c₂),
            .exp (.mul q₂ (.log (.cst c₂)))] && decide (expMX m ∉ e.nodes) then
        match prodLLExpr (.exp (.mul q₁ (.log (.cst c₁)))) (.exp (.mul q₂ (.log (.cst c₂))))
            (expMX m) e with
        | some e₀ => if nodesIn e₀ [expMX m] && rootsPos e₀ then uDecide0 e₀ else none
        | none => none
      else none
    | _ => none
  | none => none

/-- **Two bases used through their product (under `LogLin`).** -/
def prodLLDecide (e : UE) : Option Bool :=
  match expArgsU e with
  | [a₁, a₂] =>
    match expLogArg a₁, expLogArg a₂ with
    | some (q₁, c₁), some (q₂, c₂) => prodLL q₁ c₁ q₂ c₂ e
    | _, _ => none
  | _ => none

/-! ### Correctness -/

lemma mulX_nodes : ∀ (a a₀ : UE), mulX a = some a₀ → ∀ n ∈ a₀.nodes, n ∈ a.nodes
  | .x, a₀, h => by
    simp only [mulX, Option.some.injEq] at h
    subst h
    simp [UE.nodes]
  | .mul a b, a₀, h => by
    simp only [mulX] at h
    split at h
    · rename_i a₁ ha
      cases h
      intro n hn
      simp only [UE.nodes, List.mem_append] at hn ⊢
      rcases hn with hn | hn
      · exact Or.inl (mulX_nodes a a₁ ha n hn)
      · exact Or.inr hn
    · obtain ⟨b₀, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      intro n hn
      simp only [UE.nodes, List.mem_append] at hn ⊢
      rcases hn with hn | hn
      · exact Or.inl hn
      · exact Or.inr (mulX_nodes b b₀ hb n hn)
  | .neg a, a₀, h => by
    simp only [mulX] at h
    obtain ⟨b₀, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    exact mulX_nodes a b₀ hb
  | .cst _, _, h => by simp [mulX] at h
  | .add _ _, _, h => by simp [mulX] at h
  | .inv _, _, h => by simp [mulX] at h
  | .root _ _, _, h => by simp [mulX] at h
  | .exp _, _, h => by simp [mulX] at h
  | .log _, _, h => by simp [mulX] at h
  | .atan _, _, h => by simp [mulX] at h

lemma divX_nodes : ∀ (e g : UE), divX e = some g → ∀ n ∈ g.nodes, n ∈ e.nodes
  | .inv a, g, h => by
    simp only [divX] at h
    obtain ⟨a₀, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact mulX_nodes a a₀ ha
  | .mul a b, g, h => by
    simp only [divX] at h
    split at h
    · rename_i g₁ ha
      cases h
      intro n hn
      simp only [UE.nodes, List.mem_append] at hn ⊢
      rcases hn with hn | hn
      · exact Or.inl (divX_nodes a g₁ ha n hn)
      · exact Or.inr hn
    · obtain ⟨b₀, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      intro n hn
      simp only [UE.nodes, List.mem_append] at hn ⊢
      rcases hn with hn | hn
      · exact Or.inl hn
      · exact Or.inr (divX_nodes b b₀ hb n hn)
  | .neg a, g, h => by
    simp only [divX] at h
    obtain ⟨b₀, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    exact divX_nodes a b₀ hb
  | .add a b, g, h => by
    simp only [divX] at h
    obtain ⟨ga, hga, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨gb, hgb, rfl⟩ := Option.map_eq_some_iff.mp h
    intro n hn
    simp only [UE.nodes, List.mem_append] at hn ⊢
    rcases hn with hn | hn
    · exact Or.inl (divX_nodes a ga hga n hn)
    · exact Or.inr (divX_nodes b gb hgb n hn)
  | .x, _, h => by simp [divX] at h
  | .cst _, _, h => by simp [divX] at h
  | .root _ _, _, h => by simp [divX] at h
  | .exp _, _, h => by simp [divX] at h
  | .log _, _, h => by simp [divX] at h
  | .atan _, _, h => by simp [divX] at h

/-- `subG_spec` with `uDecide0`, for an explicit derivation. -/
theorem prodLLCore {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [CharZero Kc] [CharZero E] (D : Differential E)
    (hKc : ∀ k : Kc, D.deriv (algebraMap Kc E k) = 0) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, D.deriv z = 0 → z ∈ Set.range (algebraMap Kc E))
    (e₀ : UE) (ans : Bool) (h : uDecide0 e₀ = some ans) (hk : rootsPos e₀ = true)
    (y : E) (ρ₀ : UE → E) (hy : D.deriv y = 1) (hR₀ : @Realizes E _ _ D y ρ₀ e₀)
    (θ a : E) (ha : a ∈ adjoin Kc (insert y (ρ₀ '' {s | s ∈ e₀.nodes})))
    (hθ : D.deriv θ = D.deriv a * θ) (hθ0 : θ ≠ 0)
    (hgen : ∀ z : E, z ∈ adjoin Kc (insert θ (insert y (ρ₀ '' {s | s ∈ e₀.nodes})))) :
    ans = true ↔ @HasElementaryIntegral E _ D (val y ρ₀ e₀) := by
  letI := D
  haveI : DifferentialAlgebra Kc E := ⟨fun k ↦ by
    change D.deriv (algebraMap Kc E k) = _
    rw [hKc, hC, map_zero]⟩
  exact subG_spec e₀ ans (fun _ _ _ _ _ _ _ _ _ _ hC' hc' x'' ρ'' hx'' hR'' hG'' ↦
      uDecide0_spec e₀ ans h hC' hc' x'' ρ'' hx'' hR'' hG'') hk hC hconst y ρ₀ hy hR₀ θ a ha
    (Or.inl ⟨hθ, hθ0⟩) hgen

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [dE : Differential E]
  [Differential Kc] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the rescaled derivation
/-- **`prodLL` is correct under `LogLin`.** -/
theorem prodLL_spec (q₁ : UE) (c₁ : ℚ) (q₂ : UE) (c₂ : ℚ) (e : UE) (ans : Bool)
    (h : prodLL q₁ c₁ q₂ c₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hL : LogLin ρ e)
    (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold prodLL at h
  split at h
  · rename_i p₁ hp₁
    split at h
    · rename_i m hm
      split_ifs at h with hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨⟨rfl, hc₁⟩, hc₂⟩, hc12⟩, hN⟩, hUn⟩ := hchk
      split at h
      · rename_i e₀ he₀
        split_ifs at h with hchk₀
        simp only [Bool.and_eq_true] at hchk₀
        obtain ⟨hN₀, hk⟩ := hchk₀
        set A : UE := .exp (.mul q₁ (.log (.cst c₁))) with hA
        set B : UE := .exp (.mul q₁ (.log (.cst c₂))) with hB
        set U : UE := expMX m with hU
        obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
        obtain ⟨hsub₀, hmem₀⟩ := nodesIn_iff hN₀
        have hm₁ : UE.log (.cst c₁) ∈ e.nodes := hmem _ (by simp)
        have hm₂ : UE.log (.cst c₂) ∈ e.nodes := hmem _ (by simp)
        have hmA : A ∈ e.nodes := hmem _ (by simp)
        have hmB : B ∈ e.nodes := hmem _ (by simp)
        set L₁ := ρ (.log (.cst c₁)) with hL₁
        set L₂ := ρ (.log (.cst c₂)) with hL₂
        have hl₁' : L₁′ = 0 := logCst_deriv x ρ e hR c₁ hm₁
        have hl₂' : L₂′ = 0 := logCst_deriv x ρ e hR c₂ hm₂
        have hτA := hR.2.1 _ hmA
        have hτB := hR.2.1 _ hmB
        have hm0 : m ≠ 0 := by
          intro h0
          have := CPoly.trim_trim (CPoly.deriv p₁)
          rw [hm, h0] at this
          simp [CPoly.trim] at this
        have hq' : (val x ρ q₁)′ = (m : E) := by
          rw [deriv_polyOf x hx ρ q₁ p₁ hp₁, hm, aeval_short x _ (by simp)]; rfl
        -- `λ ≠ 0`
        set lam : E := L₁ + L₂ with hlam
        have hlam0 : lam ≠ 0 := by
          intro h0
          have key := hL [(c₁, 1), (c₂, 1)] (by
            intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact ⟨hm₁, hc₁⟩
            · exact ⟨hm₂, hc₂⟩) (by simpa [hL₁, hL₂] using h0)
          simp at key
          exact hc12 key
        have hlam' : lam′ = 0 := by rw [hlam, map_add, hl₁', hl₂', add_zero]
        have hA' : (ρ A)′ = (m : E) * L₁ * ρ A := by
          rw [hτA.1]
          simp only [UE.val]
          rw [Derivation.leibniz, hl₁', hq']
          simp only [smul_zero, zero_add, smul_eq_mul, hL₁]
          ring
        have hB' : (ρ B)′ = (m : E) * L₂ * ρ B := by
          rw [hτB.1]
          simp only [UE.val]
          rw [Derivation.leibniz, hl₂', hq']
          simp only [smul_zero, zero_add, smul_eq_mul, hL₂]
          ring
        -- the rescaled derivation
        set φ : E := lam⁻¹ with hφ
        have hφ0 : φ ≠ 0 := inv_ne_zero hlam0
        have hφ' : φ′ = 0 := by
          have h1 : (lam * lam⁻¹)′ = 0 := by rw [mul_inv_cancel₀ hlam0]; simp
          rw [Derivation.leibniz, hlam', smul_zero, add_zero, smul_eq_mul] at h1
          exact (mul_eq_zero.mp h1).resolve_left hlam0
        have hdD : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun z ↦ rfl
        set y : E := lam * x with hy
        have hy' : (rescale dE φ).deriv y = 1 := by
          rw [hdD, hy, Derivation.leibniz, hlam', hx, hφ]
          simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
          exact inv_mul_cancel₀ hlam0
        have hxy : x = φ * y := by rw [hy, hφ, ← mul_assoc, inv_mul_cancel₀ hlam0, one_mul]
        set ρ₀ : UE → E := fun n ↦ if n = U then ρ A * ρ B else ρ n with hρ₀
        have hρU : ρ₀ U = ρ A * ρ B := if_pos rfl
        have hρe : ∀ n ∈ e.nodes, ρ₀ n = ρ n := fun n hn ↦ by
          have h1 : n ≠ U := fun h' ↦ hUn (h' ▸ hn)
          simp [hρ₀, h1]
        have hne : ∀ n ∈ e₀.nodes, n = U := fun n hn ↦ by simpa using hsub₀ n hn
        have hR₀ : @Realizes E _ _ (rescale dE φ) y ρ₀ e₀ := by
          refine ⟨fun n a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
            fun c hn hc P hP ↦ ?_⟩
          · have := hne _ hn; simp [hU, expMX] at this
          · have h' := hne _ hn
            rw [hU, expMX, UE.exp.injEq] at h'
            subst h'
            change (rescale dE φ).deriv (ρ₀ U) = (rescale dE φ).deriv (val y ρ₀ (.mul (.cst m) .x)) * ρ₀ U ∧ ρ₀ U ≠ 0
            refine ⟨?_, by rw [hρU]; exact mul_ne_zero hτA.2 hτB.2⟩
            have e1 : val y ρ₀ (.mul (.cst m) .x) = (m : E) * y := rfl
            rw [e1, hdD, hdD, hρU, Derivation.leibniz, Derivation.leibniz, hA', hB',
              Tower.deriv_ratCast_T, hy, Derivation.leibniz, hlam', hx]
            simp only [smul_eq_mul, mul_zero, add_zero, mul_one, hφ, hlam]
            field_simp
            ring
          · have := hne _ hn; simp [hU, expMX] at this
          · have := hne _ hn; simp [hU, expMX] at this
          · have := hne _ hn; simp [hU, expMX] at this
        -- membership facts
        have hcm : ∀ (M : IntermediateField Kc E) (z : E), z′ = 0 → z ∈ M := fun M z hz ↦ by
          obtain ⟨k, rfl⟩ := hconst z hz
          exact M.algebraMap_mem k
        have hxS : x ∈ adjoin Kc (insert y (ρ₀ '' {s | s ∈ e₀.nodes})) := by
          rw [hxy]
          exact mul_mem (hcm _ _ hφ') (subset_adjoin Kc _ (Or.inl rfl))
        have ha : val x ρ (.mul q₁ (.log (.cst c₁))) ∈
            adjoin Kc (insert y (ρ₀ '' {s | s ∈ e₀.nodes})) := by
          refine val_mem_of_nodes x ρ _ hxS _ fun n hn ↦ ?_
          simp only [UE.nodes, polyOf_nodesL q₁ p₁ hp₁, List.nil_append,
            List.mem_singleton] at hn
          rw [hn]
          exact hcm _ _ hl₁'
        have hU₀ : U ∈ e₀.nodes := hmem₀ _ (by simp)
        have hgen : ∀ z : E, z ∈ adjoin Kc (insert (ρ A) (insert y (ρ₀ '' {s | s ∈ e₀.nodes}))) := by
          intro z
          refine (adjoin_le_iff.mpr ?_) (hG z)
          rintro w (rfl | ⟨n, hn, rfl⟩)
          · rw [hxy]
            exact mul_mem (hcm _ _ hφ') (subset_adjoin Kc _ (Or.inr (Or.inl rfl)))
          · have hs' := hsub n hn
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
            rcases hs' with rfl | rfl | rfl | rfl
            · exact hcm _ _ hl₁'
            · exact subset_adjoin Kc _ (Or.inl rfl)
            · exact hcm _ _ hl₂'
            · have e1 : ρ B = ρ₀ U / ρ A := by rw [hρU, mul_div_cancel_left₀ _ hτA.2]
              rw [e1]
              exact div_mem (subset_adjoin Kc _ (Or.inr (Or.inr ⟨U, hU₀, rfl⟩)))
                (subset_adjoin Kc _ (Or.inl rfl))
        have key := prodLLCore (rescale dE φ) (fun k ↦ by rw [hdD, deriv_algebraMap, hC, map_zero, mul_zero])
          hC (fun z hz ↦ hconst z (by
            rw [hdD] at hz; exact (mul_eq_zero.mp hz).resolve_left hφ0))
          e₀ ans h hk y ρ₀ hy' hR₀ (ρ A) _ ha
          (by rw [hdD, hdD, hτA.1]; ring) hτA.2 hgen
        rw [key, ← hasElementaryIntegral_rescale_iff dE φ _ hφ0]
        -- the value of `e₀`
        have hmerge : ∀ g : UE, (∀ n ∈ g.nodes, ρ₀ n = ρ n) →
            val y ρ₀ (mergeMul A B U g) = val y ρ g := fun g hg ↦ by
          rw [val_mergeMul A B U y ρ₀ (by
              change ρ₀ U = ρ₀ A * ρ₀ B
              rw [hρU, hρe A hmA, hρe B hmB]),
            val_congr' y ρ₀ ρ g hg]
        unfold prodLLExpr at he₀
        split_ifs at he₀ with hX
        · cases he₀
          rw [hmerge e (hρe), val_noX y x ρ e hX]
          exact (@hei_const_mul_iff E _ (rescale dE φ) φ _ (by rw [hdD, hφ', mul_zero]) hφ0).symm
        · split at he₀
          · rename_i g hg
            split_ifs at he₀ with hgX
            cases he₀
            have hgn : ∀ n ∈ g.nodes, ρ₀ n = ρ n := fun n hn ↦
              hρe n (divX_nodes e g hg n hn)
            have hv : val y ρ₀ (.mul (.inv .x) (mergeMul A B U g)) = φ * val x ρ e := by
              change y⁻¹ * val y ρ₀ (mergeMul A B U g) = _
              rw [hmerge g hgn, divX_val x ρ e g hg, val_noX y x ρ g hgX, hy, hφ, mul_inv,
                mul_assoc]
            rw [hv]
          · cases he₀
      · cases h
    · cases h
  · cases h

/-- **`prodLLDecide` is correct under `LogLin`.** -/
theorem prodLLDecide_spec (e : UE) (ans : Bool) (h : prodLLDecide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hL : LogLin ρ e)
    (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold prodLLDecide at h
  split at h
  · split at h
    · exact prodLL_spec _ _ _ _ e ans h hC hconst x ρ hx hR hL hG
    · cases h
  · cases h

end Spec

end Uni
