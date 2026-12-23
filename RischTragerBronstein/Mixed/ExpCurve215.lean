import RischTragerBronstein.Mixed.ExpCurve197
import RischTragerBronstein.Mixed.WhereCurve183

/-!
# (a215) Curves `A(y) + eˣ B(y) = 0` over `ℚ`: the change of variable `u = y`

a197's reading (`Mixed/ExpCurve197.lean`) takes a `where` curve `P(y) = c eˣ`. A curve whose
equation is linear in `eˣ` with coefficients in `ℚ[y]`, `A(y) + eˣ B(y) = 0` with `B` not a
constant (`y³ + eˣ y = 1`, survey208 cause 1), is read the same way: on the curve
`eˣ = N(y)/M(y)` (`N = −A`, `M = B`, coprime: a Bézout certificate `α N + β M = 1` is checked),
so `x = log(N(y)/M(y))` up to a constant and, with `W = N′M − N M′`,

* `W(y) y′ = N(y) M(y)` (from `N(y) = t M(y)`, `t′ = t`), so `φ = W(y)/(N(y) M(y))` is `1/y′`;
* `M(y) ≠ 0` (else `N(y) = 0` too, against `α N + β M = 1`), `N(y) = t M(y) ≠ 0`;
* for the derivation `φ d/dx`, `y′ = 1` and `x` is a logarithm of `N(y)/M(y) = t`.

**`ecrSpec`**: for every correct decider `D` (`UOK`), the answer of `D` on `g · (d/p)` (`d`, `p`
polynomial expressions of `m W`, `m N M`, `m ≠ 0`; the node `log(a)`, `a = a₁ · a₂⁻¹` with `a₁`,
`a₂` polynomial expressions of `m N`, `M`; checked by `ecrOK`) is the decision for `g` at `u = y`,
`log(a) = x`, for every root `y` of `N(y) = eˣ M(y)` in every differential field generated over
its constants by `x`, `eˣ` and `y`.

**`whereSqNM_spec`**: a quadratic curve `c y² + c₁ y + c₀ = 0` over a tower whose leading
coefficient `c` is not a constant (`x y² + y = eˣ`, survey208 cause 1), `c ≠ 0`: `w = c y + c₁/2`
is a root of `w² = c₁²/4 − c c₀` (`sqNM_root`), the field generated with `w` is the one generated
with `y`, so the answer of a correct decider on the integrand written with `root(c₁²/4 − c c₀, 2)`
is the decision for its value with the radical read as `c y + c₁/2`. `monoX_val_ne_zero`: a
leading coefficient `q xʲ`, `q ≠ 0`, is nonzero (`x′ = 1`).

**`ecrSpecN`**: the same curve with an integrand that has further nodes (`log x`, `e^{x²}`,
`e^{eˣ}`, `√(y² + 1)`: survey208 cause 4). The clauses of `UE.Realizes` are homogeneous in the
derivation (`realizes_rescale`), so a realization of the nodes of the read integrand for `d/dx`
(the node `log(log(a))` by a logarithm of `x`, …) is one for `(1/y′) d/dx`, and the answer of a
correct decider on `g · W/(N M)` is the decision for the value of `g`.

**`xrSpecN`**: a curve `N(y) = x M(y)` (`x` a rational function of `y`: `y³ + x y = 1`) with an
integrand that has nodes (`eˣ`, `log x`): `dx = W(y)/M(y)² dy`, the answer of a correct decider
on `g · W/M²` is the decision for the value of `g`.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace EC215

open CPoly Biquad UE EC197

/-- `W = N′ M − N M′`. -/
def wronsk (pn pm : CPoly ℚ) : CPoly ℚ :=
  CPoly.sub (CPoly.mul (CPoly.deriv pn) pm) (CPoly.mul pn (CPoly.deriv pm))

/-- **The checks** on `e = g · (d/p)`, the node `log(a)` and the Bézout certificate `(α, β)`. -/
def ecrOK (pn pm ca cb : CPoly ℚ) (m : ℚ) (a e : UE) : Bool :=
  decide (m ≠ 0) &&
  (match e with
    | .mul _ (.mul d (.inv p)) =>
      (match polyOf d, polyOf p with
        | some pd, some pp => isZero (CPoly.sub pd (CPoly.smul m (wronsk pn pm))) &&
            isZero (CPoly.sub pp (CPoly.smul m (CPoly.mul pn pm)))
        | _, _ => false)
    | _ => false) &&
  (match a with
    | .mul a₁ (.inv a₂) =>
      (match polyOf a₁, polyOf a₂ with
        | some q₁, some q₂ => isZero (CPoly.sub q₁ (CPoly.smul m pn)) &&
            isZero (CPoly.sub q₂ pm)
        | _, _ => false)
    | _ => false) &&
  isZero (CPoly.sub (CPoly.add (CPoly.mul ca pn) (CPoly.mul cb pm)) [1]) &&
  (UE.add e (zsum [.log a])).nodes.all (fun s ↦ decide (s = .log a)) &&
  zOK e [.log a]

set_option maxHeartbeats 1600000 in
-- the five clauses of `Realizes` and the field generated, for the rescaled derivation
/-- **The decision of a correct decider on `g · W/(N M)` is the decision for `g` at `u = y`,
`log(a) = x`**, for every root `y` of `N(y) = eˣ M(y)` in every differential field generated over
its constants by `x`, `eˣ` and `y`. -/
theorem ecrSpec {D : UE → Option Bool} (hD : UOK D) (pn pm ca cb : CPoly ℚ) (m : ℚ)
    (a g d p : UE) (ans : Bool)
    (hok : ecrOK pn pm ca cb m a (.mul g (.mul d (.inv p))) = true)
    (h : D (.mul g (.mul d (.inv p))) = some ans)
    (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K'] [dF : Differential F']
    [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x t y : F') (hx : x′ = 1) (ht : t′ = t) (ht0 : t ≠ 0) (hy : P y pn = t * P y pm)
    (hG : ∀ z : F', z ∈ IntermediateField.adjoin K' {x, t, y}) :
    ans = true ↔ HasElementaryIntegral (UE.val y (fun _ ↦ x) g) := by
  classical
  -- the checks
  simp only [ecrOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hm, h1⟩, h2⟩, hbz⟩, h4⟩, hz⟩ := hok
  have hm0 : (m : F') ≠ 0 := by
    have : m ≠ 0 := by simpa using hm
    exact_mod_cast this
  obtain ⟨a₁, a₂, rfl⟩ : ∃ a₁ a₂, a = .mul a₁ (.inv a₂) := by
    revert h2
    rcases a with _ | _ | _ | ⟨a₁, _ | _ | _ | _ | _ | ⟨a₂⟩ | _ | _ | _ | _⟩ |
      _ | _ | _ | _ | _ | _ <;> simp
  obtain ⟨q₁, q₂, hq₁, hq₂, hz₁, hz₂⟩ : ∃ q₁ q₂, polyOf a₁ = some q₁ ∧ polyOf a₂ = some q₂ ∧
      isZero (CPoly.sub q₁ (CPoly.smul m pn)) = true ∧ isZero (CPoly.sub q₂ pm) = true := by
    revert h2
    simp only
    rcases polyOf a₁ with _ | q₁ <;> rcases polyOf a₂ with _ | q₂ <;> simp
  set e : UE := .mul g (.mul d (.inv p)) with he
  set L : UE := .log (.mul a₁ (.inv a₂)) with hL
  set ρ' : UE → F' := fun _ ↦ x with hρ'
  obtain ⟨pd, pp, hpd, hpp, hdz, hpz⟩ : ∃ pd pp, polyOf d = some pd ∧ polyOf p = some pp ∧
      isZero (CPoly.sub pd (CPoly.smul m (wronsk pn pm))) = true ∧
      isZero (CPoly.sub pp (CPoly.smul m (CPoly.mul pn pm))) = true := by
    revert h1
    rcases polyOf d with _ | pd <;> rcases polyOf p with _ | pp <;> simp
  have hnodes : ∀ s ∈ (UE.add e (zsum [L])).nodes, s = L := fun s hs ↦ by
    have := List.all_eq_true.mp h4 s hs
    simpa using this
  have hLmem : L ∈ (UE.add e (zsum [L])).nodes := by
    simp only [UE.nodes, List.mem_append]
    exact Or.inr (nodes_zsum [L] L (List.mem_singleton.mpr rfl) L (by simp [hL, UE.nodes]))
  -- `M(y) ≠ 0`, `N(y) ≠ 0`
  have hbez : P y ca * P y pn + P y cb * P y pm = 1 := by
    rw [← P_mul, ← P_mul, ← P_add, P_eq_of_isZero_sub y hbz, P_one]
  have hpm0 : P y pm ≠ 0 := by
    intro h0
    have hn : P y pn = 0 := by rw [hy, h0, mul_zero]
    rw [hn, h0] at hbez
    simp at hbez
  have hpn0 : P y pn ≠ 0 := by rw [hy]; exact mul_ne_zero ht0 hpm0
  -- `W(y) y′ = N(y) M(y)`
  have e1 : P y (CPoly.deriv pn) * y′ = t * P y pm + t * (P y (CPoly.deriv pm) * y′) := by
    have := congrArg (fun z : F' ↦ z′) hy
    rw [deriv_P_chain, Derivation.leibniz, deriv_P_chain, ht, smul_eq_mul, smul_eq_mul] at this
    rw [this]
    ring
  have hW : P y (wronsk pn pm) * y′ = P y pn * P y pm := by
    simp only [wronsk, P_sub, P_mul]
    linear_combination (P y pm) * e1 - (P y (CPoly.deriv pm) * y′ + P y pm) * hy
  have hW0 : P y (wronsk pn pm) ≠ 0 := fun h0 ↦
    mul_ne_zero hpn0 hpm0 (by rw [← hW, h0, zero_mul])
  set φ : F' := P y (wronsk pn pm) / (P y pn * P y pm) with hφ
  have hφ0 : φ ≠ 0 := div_ne_zero hW0 (mul_ne_zero hpn0 hpm0)
  have hφy : φ * y′ = 1 := by
    rw [hφ, div_mul_eq_mul_div, hW, div_self (mul_ne_zero hpn0 hpm0)]
  have hd : ∀ z : F', (rescale dF φ).deriv z = φ * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra K' F' _ _ _ _ (rescale dF φ) :=
    @DifferentialAlgebra.mk K' F' _ _ _ _ (rescale dF φ) (fun c ↦ by
      change φ * dF.deriv (algebraMap K' F' c) = algebraMap K' F' (c′)
      rw [show dF.deriv (algebraMap K' F' c) = algebraMap K' F' (c′) from deriv_algebraMap c,
        hC c, map_zero, mul_zero])
  have hconst' : ∀ z : F', (rescale dF φ).deriv z = 0 → z ∈ Set.range (algebraMap K' F') :=
    fun z hz ↦ hconst z ((mul_eq_zero.mp (by rw [← hd]; exact hz)).resolve_left hφ0)
  have hy1 : (rescale dF φ).deriv y = 1 := by rw [hd, hφy]
  -- the node `log(a)` is realized by `x`
  have hva : UE.val y ρ' (.mul a₁ (.inv a₂)) = m * t := by
    simp only [UE.val]
    rw [polyOf_val y ρ' a₁ q₁ hq₁, polyOf_val y ρ' a₂ q₂ hq₂, P_eq_of_isZero_sub y hz₁,
      P_eq_of_isZero_sub y hz₂, P_smul, hy]
    field_simp
  have hR : @UE.Realizes F' _ _ (rescale dF φ) y ρ' (UE.add e (zsum [L])) := by
    refine ⟨fun k b hm ↦ ?_, fun b hm ↦ ?_, fun b hm ↦ ?_, fun b hm ↦ ?_, fun c hm _ ↦ ?_⟩
    · exact absurd (hnodes _ hm) (by simp [hL])
    · exact absurd (hnodes _ hm) (by simp [hL])
    · have hb : b = .mul a₁ (.inv a₂) := by simpa [hL] using hnodes _ hm
      subst hb
      refine ⟨?_, by rw [hva]; exact mul_ne_zero hm0 ht0⟩
      change (rescale dF φ).deriv x = (rescale dF φ).deriv (UE.val y ρ' _) / UE.val y ρ' _
      rw [hva, hd, hd, hx, Derivation.leibniz, ht, Differential.deriv_ratCast_L, smul_zero,
        add_zero, smul_eq_mul]
      field_simp
    · exact absurd (hnodes _ hm) (by simp [hL])
    · have hc : UE.cst c = .mul a₁ (.inv a₂) := by simpa [hL] using hnodes _ hm
      cases hc
  have hGen : UE.Gen K' y ρ' (UE.add e (zsum [L])) := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    have hyS : y ∈ adjoin K' (insert y (ρ' '' {s | s ∈ (UE.add e (zsum [L])).nodes})) :=
      subset_adjoin K' _ (Set.mem_insert _ _)
    rintro w (rfl | rfl | rfl)
    · exact subset_adjoin K' _ (Set.mem_insert_of_mem _ ⟨L, hLmem, rfl⟩)
    · have htq : w = P y pn / P y pm := by rw [hy]; field_simp
      rw [htq]
      exact div_mem (P_mem_adjoin _ _ hyS pn) (P_mem_adjoin _ _ hyS pm)
    · exact hyS
  -- the decision for the rescaled derivation
  have key := @zsum_spec e ans (hD e ans h) [L] hz K' F' _ _ _ _ (rescale dF φ) hDA _ _ hC
    hconst' y ρ' hy1 hR hGen
  have hval : UE.val y ρ' e = φ * UE.val y ρ' g := by
    simp only [he, UE.val]
    rw [polyOf_val y ρ' d pd hpd, polyOf_val y ρ' p pp hpp, P_eq_of_isZero_sub y hdz,
      P_eq_of_isZero_sub y hpz, P_smul, P_smul, P_mul, hφ]
    field_simp
  rw [key, hval]
  exact hasElementaryIntegral_rescale_iff dF φ _ hφ0

/-- **Completing the square with a leading coefficient**. -/
theorem sqNM_root {E : Type*} [Field E] [CharZero E] (c c₁ c₀ y : E)
    (h : c * y ^ 2 + c₁ * y + c₀ = 0) : (c * y + c₁ / 2) ^ 2 = c₁ ^ 2 / 4 - c * c₀ := by
  linear_combination c * h

/-- The radicand `c₁²/4 − c c₀`. -/
def sqRadNM (c c₁ c₀ : UE) : UE := .add (.mul (.cst (1 / 4)) (.mul c₁ c₁)) (.neg (.mul c c₀))

section

variable {K' F' : Type} [Field K'] [Field F'] [Algebra K' F'] [Differential K']
  [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']

lemma sqRadNM_val (x : F') (ρ : UE → F') (c c₁ c₀ : UE) :
    UE.val x ρ (sqRadNM c c₁ c₀) = UE.val x ρ c₁ ^ 2 / 4 - UE.val x ρ c * UE.val x ρ c₀ := by
  simp only [sqRadNM, UE.val]
  push_cast
  ring

/-- `q xʲ ≠ 0` when `x′ = 1` and `q ≠ 0`. -/
lemma monoX_val_ne_zero (x : F') (hx : x′ = 1) (ρ : UE → F') (c : UE) (j : ℕ) (q : ℚ)
    (hq : q ≠ 0) (hc : polyOf c = some (List.replicate j 0 ++ [q])) : UE.val x ρ c ≠ 0 := by
  have hx0 : x ≠ 0 := fun h0 ↦ by
    rw [h0, Derivation.map_zero] at hx
    exact zero_ne_one hx
  have hP : ∀ k : ℕ, P x (List.replicate k 0 ++ [q]) = (q : F') * x ^ k := by
    intro k
    induction k with
    | zero => simp [P_cst]
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, show ∀ l : CPoly ℚ, P x (0 :: l) = x * P x l from
        fun l ↦ by simp [P, toPoly_cons], ih]
      ring
  rw [polyOf_val x ρ c _ hc, hP]
  exact mul_ne_zero (by exact_mod_cast hq) (pow_ne_zero _ hx0)

/-- **A quadratic curve with a nonconstant leading coefficient over a tower, every root**: `e`
written with `root(c₁²/4 − c c₀, 2)`, `w` the tower; for every root `y` of
`c y² + c₁ y + c₀ = 0` with `c ≠ 0`, in a field generated by `x`, the tower and `y`, the answer of
`D` is the decision for the value of `e` with the radical read as `c y + c₁/2`. -/
theorem whereSqNM_spec {D : UE → Option Bool} (hD : UOK D) (c c₁ c₀ w e : UE) (ans : Bool)
    (h : D e = some ans)
    (hne : ∀ s ∈ e.nodes, s ∈ w.nodes ∨ s = .root 2 (sqRadNM c c₁ c₀))
    (hwe : ∀ s ∈ w.nodes, s ∈ e.nodes) (hre : UE.root 2 (sqRadNM c c₁ c₀) ∈ e.nodes)
    (haw : ∀ s ∈ (sqRadNM c c₁ c₀).nodes, s ∈ w.nodes)
    (hnr : UE.root 2 (sqRadNM c c₁ c₀) ∉ w.nodes)
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (y : F') (hx : x′ = 1) (hR : UE.Realizes x ρ w)
    (hc0 : UE.val x ρ c ≠ 0)
    (hy : UE.val x ρ c * y ^ 2 + UE.val x ρ c₁ * y + UE.val x ρ c₀ = 0)
    (hG : ∀ z : F', z ∈ IntermediateField.adjoin K'
      (insert y (insert x (ρ '' {t | t ∈ w.nodes})))) :
    ans = true ↔ HasElementaryIntegral (UE.val x (Function.update ρ (.root 2 (sqRadNM c c₁ c₀))
      (UE.val x ρ c * y + UE.val x ρ c₁ / 2)) e) := by
  have hy' : (UE.val x ρ c * y + UE.val x ρ c₁ / 2) ^ 2 = UE.val x ρ (sqRadNM c c₁ c₀) := by
    rw [sqRadNM_val]
    exact sqNM_root _ _ _ y hy
  refine WC.whereRad_spec hD 2 (sqRadNM c c₁ c₀) w e ans h hne hwe hre haw hnr hC hconst x ρ _
    hx hR hy' ?_
  intro z
  refine IntermediateField.adjoin_le_iff.mpr ?_ (hG z)
  set S := IntermediateField.adjoin K' (insert (UE.val x ρ c * y + UE.val x ρ c₁ / 2)
    (insert x (ρ '' {t | t ∈ w.nodes}))) with hS
  have hmem : ∀ u : UE, (∀ s ∈ u.nodes, s ∈ (sqRadNM c c₁ c₀).nodes) → UE.val x ρ u ∈ S :=
    fun u hu ↦ UE.val_mem_of_nodes x ρ _
      (IntermediateField.subset_adjoin K' _ (Or.inr (Or.inl rfl))) u fun s hs ↦
      IntermediateField.subset_adjoin K' _ (Or.inr (Or.inr ⟨s, haw s (hu s hs), rfl⟩))
  have hcS : UE.val x ρ c ∈ S := hmem c fun s hs ↦ by
    simp only [sqRadNM, UE.nodes, List.mem_append, List.nil_append]
    tauto
  have hc₁S : UE.val x ρ c₁ ∈ S := hmem c₁ fun s hs ↦ by
    simp only [sqRadNM, UE.nodes, List.mem_append, List.nil_append]
    tauto
  have hwS : UE.val x ρ c * y + UE.val x ρ c₁ / 2 ∈ S :=
    IntermediateField.subset_adjoin K' _ (Or.inl rfl)
  have h2 : (2 : F') ∈ S := by
    rw [show (2 : F') = ((2 : ℕ) : F') by norm_num]; exact IntermediateField.natCast_mem _ 2
  rintro u (rfl | hu)
  · have e : u = ((UE.val x ρ c * u + UE.val x ρ c₁ / 2) - UE.val x ρ c₁ / 2) / UE.val x ρ c := by
      field_simp
      ring
    rw [e]
    exact div_mem (sub_mem hwS (div_mem hc₁S h2)) hcS
  · exact IntermediateField.subset_adjoin K' _ (Or.inr hu)

end

section Nodes

/-- **The clauses of `Realizes` are homogeneous in the derivation**: a realization for `d` is one
for `φ d`. -/
lemma realizes_rescale {F' : Type} [Field F'] [CharZero F'] [dF : Differential F'] (φ : F')
    (x : F') (ρ : UE → F') (e : UE) (h : UE.Realizes x ρ e) :
    @UE.Realizes F' _ _ (rescale dF φ) x ρ e := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, fun a hm ↦ ⟨?_, (h2 a hm).2⟩, fun a hm ↦ ⟨?_, (h3 a hm).2⟩,
    fun a hm ↦ ⟨?_, (h4 a hm).2⟩, h5⟩
  · change φ * (ρ (.exp a))′ = φ * (UE.val x ρ a)′ * ρ (.exp a)
    rw [(h2 a hm).1]
    ring
  · change φ * (ρ (.log a))′ = φ * (UE.val x ρ a)′ / UE.val x ρ a
    rw [(h3 a hm).1]
    ring
  · change φ * (ρ (.atan a))′ = φ * (UE.val x ρ a)′ / (1 + UE.val x ρ a ^ 2)
    rw [(h4 a hm).1]
    ring

/-- **The checks, an integrand with further nodes**: as `ecrOK` without the condition that
`log(a)` is the only node. -/
def ecrOKN (pn pm ca cb : CPoly ℚ) (m : ℚ) (a e : UE) : Bool :=
  decide (m ≠ 0) &&
  (match e with
    | .mul _ (.mul d (.inv p)) =>
      (match polyOf d, polyOf p with
        | some pd, some pp => isZero (CPoly.sub pd (CPoly.smul m (wronsk pn pm))) &&
            isZero (CPoly.sub pp (CPoly.smul m (CPoly.mul pn pm)))
        | _, _ => false)
    | _ => false) &&
  (match a with
    | .mul a₁ (.inv a₂) =>
      (match polyOf a₁, polyOf a₂ with
        | some q₁, some q₂ => isZero (CPoly.sub q₁ (CPoly.smul m pn)) &&
            isZero (CPoly.sub q₂ pm)
        | _, _ => false)
    | _ => false) &&
  isZero (CPoly.sub (CPoly.add (CPoly.mul ca pn) (CPoly.mul cb pm)) [1]) &&
  zOK e [.log a]

set_option maxHeartbeats 1600000 in
-- the rescaled derivation and the value of the integrand
/-- **A curve `N(y) = eˣ M(y)` and an integrand with further nodes** (`log x`, `e^{x²}`,
`√(y² + 1)`, read as `log(log(a))`, `exp(log(a)²)`, `root(u² + 1, 2)`): the answer of a correct
decider on `g · W/(N M)` is the decision for the value of `g` at `u = y` in every differential
field generated over its constants by `y` and the values of the nodes of `g` and `log(a)`
(`a = m N/M`, so the value of `log(a)` has derivative `1`: it is `x` up to a constant), for every
realization `ρ` of these nodes *for the derivation `d/dx`* (a node `log(b)` by an element of
derivative `b′/b`, …), `t = eˣ` and every root `y` of `N(y) = t M(y)`. -/
theorem ecrSpecN {D : UE → Option Bool} (hD : UOK D) (pn pm ca cb : CPoly ℚ) (m : ℚ)
    (a g d p : UE) (ans : Bool)
    (hok : ecrOKN pn pm ca cb m a (.mul g (.mul d (.inv p))) = true)
    (h : D (.mul g (.mul d (.inv p))) = some ans)
    (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K'] [dF : Differential F']
    [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (t y : F') (ρ : UE → F') (ht : t′ = t) (ht0 : t ≠ 0) (hy : P y pn = t * P y pm)
    (hR : UE.Realizes y ρ (.add (.mul g (.mul d (.inv p))) (zsum [.log a])))
    (hG : UE.Gen K' y ρ (.add (.mul g (.mul d (.inv p))) (zsum [.log a]))) :
    ans = true ↔ HasElementaryIntegral (UE.val y ρ g) := by
  classical
  simp only [ecrOKN, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hm, h1⟩, _⟩, hbz⟩, hz⟩ := hok
  have hm0 : (m : F') ≠ 0 := by
    have : m ≠ 0 := by simpa using hm
    exact_mod_cast this
  set e : UE := .mul g (.mul d (.inv p)) with he
  obtain ⟨pd, pp, hpd, hpp, hdz, hpz⟩ : ∃ pd pp, polyOf d = some pd ∧ polyOf p = some pp ∧
      isZero (CPoly.sub pd (CPoly.smul m (wronsk pn pm))) = true ∧
      isZero (CPoly.sub pp (CPoly.smul m (CPoly.mul pn pm))) = true := by
    revert h1
    rcases polyOf d with _ | pd <;> rcases polyOf p with _ | pp <;> simp
  -- `M(y) ≠ 0`, `N(y) ≠ 0`
  have hbez : P y ca * P y pn + P y cb * P y pm = 1 := by
    rw [← P_mul, ← P_mul, ← P_add, P_eq_of_isZero_sub y hbz, P_one]
  have hpm0 : P y pm ≠ 0 := by
    intro h0
    have hn : P y pn = 0 := by rw [hy, h0, mul_zero]
    rw [hn, h0] at hbez
    simp at hbez
  have hpn0 : P y pn ≠ 0 := by rw [hy]; exact mul_ne_zero ht0 hpm0
  -- `W(y) y′ = N(y) M(y)`
  have e1 : P y (CPoly.deriv pn) * y′ = t * P y pm + t * (P y (CPoly.deriv pm) * y′) := by
    have := congrArg (fun z : F' ↦ z′) hy
    rw [deriv_P_chain, Derivation.leibniz, deriv_P_chain, ht, smul_eq_mul, smul_eq_mul] at this
    rw [this]
    ring
  have hW : P y (wronsk pn pm) * y′ = P y pn * P y pm := by
    simp only [wronsk, P_sub, P_mul]
    linear_combination (P y pm) * e1 - (P y (CPoly.deriv pm) * y′ + P y pm) * hy
  have hW0 : P y (wronsk pn pm) ≠ 0 := fun h0 ↦
    mul_ne_zero hpn0 hpm0 (by rw [← hW, h0, zero_mul])
  set φ : F' := P y (wronsk pn pm) / (P y pn * P y pm) with hφ
  have hφ0 : φ ≠ 0 := div_ne_zero hW0 (mul_ne_zero hpn0 hpm0)
  have hφy : φ * y′ = 1 := by
    rw [hφ, div_mul_eq_mul_div, hW, div_self (mul_ne_zero hpn0 hpm0)]
  have hd : ∀ z : F', (rescale dF φ).deriv z = φ * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra K' F' _ _ _ _ (rescale dF φ) :=
    @DifferentialAlgebra.mk K' F' _ _ _ _ (rescale dF φ) (fun c ↦ by
      change φ * dF.deriv (algebraMap K' F' c) = algebraMap K' F' (c′)
      rw [show dF.deriv (algebraMap K' F' c) = algebraMap K' F' (c′) from deriv_algebraMap c,
        hC c, map_zero, mul_zero])
  have hconst' : ∀ z : F', (rescale dF φ).deriv z = 0 → z ∈ Set.range (algebraMap K' F') :=
    fun z hz ↦ hconst z ((mul_eq_zero.mp (by rw [← hd]; exact hz)).resolve_left hφ0)
  have hy1 : (rescale dF φ).deriv y = 1 := by rw [hd, hφy]
  have key := @zsum_spec e ans (hD e ans h) [.log a] hz K' F' _ _ _ _ (rescale dF φ) hDA _ _ hC
    hconst' y ρ hy1 (realizes_rescale φ y ρ _ hR) hG
  have hval : UE.val y ρ e = φ * UE.val y ρ g := by
    simp only [he, UE.val]
    rw [polyOf_val y ρ d pd hpd, polyOf_val y ρ p pp hpp, P_eq_of_isZero_sub y hdz,
      P_eq_of_isZero_sub y hpz, P_smul, P_smul, P_mul, hφ]
    field_simp
  rw [key, hval]
  exact hasElementaryIntegral_rescale_iff dF φ _ hφ0

/-- **The checks, a curve `N(y) = x M(y)`**: `e = g · (d/p)` with `d`, `p` polynomial
expressions of `m W`, `m M²` (`m ≠ 0`), and the Bézout certificate `α N + β M = 1`. -/
def xrOKN (pn pm ca cb : CPoly ℚ) (m : ℚ) (e : UE) : Bool :=
  decide (m ≠ 0) &&
  (match e with
    | .mul _ (.mul d (.inv p)) =>
      (match polyOf d, polyOf p with
        | some pd, some pp => isZero (CPoly.sub pd (CPoly.smul m (wronsk pn pm))) &&
            isZero (CPoly.sub pp (CPoly.smul m (CPoly.mul pm pm)))
        | _, _ => false)
    | _ => false) &&
  isZero (CPoly.sub (CPoly.add (CPoly.mul ca pn) (CPoly.mul cb pm)) [1])

set_option maxHeartbeats 1600000 in
-- the rescaled derivation and the value of the integrand
/-- **A curve `N(y) = x M(y)` (`x` a rational function of `y`) and an integrand with nodes**
(`eˣ`, `log x`, read as `exp(N(u)/M(u))`, `log(N(u)/M(u))`): `x = N(y)/M(y)`,
`dx = W(y)/M(y)² dy`; the answer of a correct decider on `g · W/M²` is the decision for the value
of `g` at `u = y` in every differential field generated over its constants by `y` and the values
of the nodes of `g`, for every realization `ρ` of these nodes for the derivation `d/dx` and every
root `y` of `N(y) = x M(y)`, `x′ = 1`. -/
theorem xrSpecN {D : UE → Option Bool} (hD : UOK D) (pn pm ca cb : CPoly ℚ) (m : ℚ)
    (g d p : UE) (ans : Bool)
    (hok : xrOKN pn pm ca cb m (.mul g (.mul d (.inv p))) = true)
    (h : D (.mul g (.mul d (.inv p))) = some ans)
    (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K'] [dF : Differential F']
    [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x y : F') (ρ : UE → F') (hx : x′ = 1) (hy : P y pn = x * P y pm)
    (hR : UE.Realizes y ρ (.mul g (.mul d (.inv p))))
    (hG : UE.Gen K' y ρ (.mul g (.mul d (.inv p)))) :
    ans = true ↔ HasElementaryIntegral (UE.val y ρ g) := by
  classical
  simp only [xrOKN, Bool.and_eq_true] at hok
  obtain ⟨⟨hm, h1⟩, hbz⟩ := hok
  have hm0 : (m : F') ≠ 0 := by
    have : m ≠ 0 := by simpa using hm
    exact_mod_cast this
  set e : UE := .mul g (.mul d (.inv p)) with he
  obtain ⟨pd, pp, hpd, hpp, hdz, hpz⟩ : ∃ pd pp, polyOf d = some pd ∧ polyOf p = some pp ∧
      isZero (CPoly.sub pd (CPoly.smul m (wronsk pn pm))) = true ∧
      isZero (CPoly.sub pp (CPoly.smul m (CPoly.mul pm pm))) = true := by
    revert h1
    rcases polyOf d with _ | pd <;> rcases polyOf p with _ | pp <;> simp
  -- `M(y) ≠ 0`
  have hbez : P y ca * P y pn + P y cb * P y pm = 1 := by
    rw [← P_mul, ← P_mul, ← P_add, P_eq_of_isZero_sub y hbz, P_one]
  have hpm0 : P y pm ≠ 0 := by
    intro h0
    have hn : P y pn = 0 := by rw [hy, h0, mul_zero]
    rw [hn, h0] at hbez
    simp at hbez
  -- `W(y) y′ = M(y)²`
  have e1 : P y (CPoly.deriv pn) * y′ = P y pm + x * (P y (CPoly.deriv pm) * y′) := by
    have := congrArg (fun z : F' ↦ z′) hy
    rw [deriv_P_chain, Derivation.leibniz, deriv_P_chain, hx, smul_eq_mul, smul_eq_mul] at this
    rw [this]
    ring
  have hW : P y (wronsk pn pm) * y′ = P y pm * P y pm := by
    simp only [wronsk, P_sub, P_mul]
    linear_combination (P y pm) * e1 - (P y (CPoly.deriv pm) * y′) * hy
  have hW0 : P y (wronsk pn pm) ≠ 0 := fun h0 ↦
    mul_ne_zero hpm0 hpm0 (by rw [← hW, h0, zero_mul])
  set φ : F' := P y (wronsk pn pm) / (P y pm * P y pm) with hφ
  have hφ0 : φ ≠ 0 := div_ne_zero hW0 (mul_ne_zero hpm0 hpm0)
  have hφy : φ * y′ = 1 := by
    rw [hφ, div_mul_eq_mul_div, hW, div_self (mul_ne_zero hpm0 hpm0)]
  have hd : ∀ z : F', (rescale dF φ).deriv z = φ * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra K' F' _ _ _ _ (rescale dF φ) :=
    @DifferentialAlgebra.mk K' F' _ _ _ _ (rescale dF φ) (fun c ↦ by
      change φ * dF.deriv (algebraMap K' F' c) = algebraMap K' F' (c′)
      rw [show dF.deriv (algebraMap K' F' c) = algebraMap K' F' (c′) from deriv_algebraMap c,
        hC c, map_zero, mul_zero])
  have hconst' : ∀ z : F', (rescale dF φ).deriv z = 0 → z ∈ Set.range (algebraMap K' F') :=
    fun z hz ↦ hconst z ((mul_eq_zero.mp (by rw [← hd]; exact hz)).resolve_left hφ0)
  have hy1 : (rescale dF φ).deriv y = 1 := by rw [hd, hφy]
  have key := @hD e ans h K' F' _ _ _ _ (rescale dF φ) hDA _ _ hC hconst' y ρ hy1
    (realizes_rescale φ y ρ _ hR) hG
  have hval : UE.val y ρ e = φ * UE.val y ρ g := by
    simp only [he, UE.val]
    rw [polyOf_val y ρ d pd hpd, polyOf_val y ρ p pp hpp, P_eq_of_isZero_sub y hdz,
      P_eq_of_isZero_sub y hpz, P_smul, P_smul, P_mul, hφ]
    field_simp
  rw [key, hval]
  exact hasElementaryIntegral_rescale_iff dF φ _ hφ0

end Nodes

end EC215


end Uni
