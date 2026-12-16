import RischTragerBronstein.Mixed.UnifiedTrigDep
import RischTragerBronstein.Mixed.UnifiedTwRead
import RischTragerBronstein.Mixed.StepExt
import RischTragerBronstein.Mixed.UnifiedHexpR

/-!
# Unbridged height-three hyperexponential tower shapes (`expArgHexp`, `expHexp`, `hexpPrim`)

Bridges the remaining height-three `Tower3Spec` shapes over `ℚ` and `ℚ(i) = NFC.NF [1, 0, 1]`,
including hyperexponentials `t₁ = exp(q · p(x) + R(x))` whose exponent mentions an inner rational
primitive `p(x) = atan(u(x))` or `log(u(x))` (`u ∈ ℚ(x)`) that does not appear outside `t₁`:

* `Tower.decide3_expArgHexp_code`: code bridge for `Tower3Spec.expArgHexp` (`t₁′ = (Hn/Hd) t₁`,
  `t₂ = exp v` with `v ∈ R(x)[t₁]`);
* `Uni.thm_subfield_hei`: subfield reduction via `Differential.hei_iff_steps` (`StepExt`), showing
  that an unused inner primitive `atan u₀` or `log u₀` (`u₀ ∈ ℚ(x)`) is an elementary step over the
  differential subfield `N = Kc(x, t₁, t₂, κ)` and does not change `HasElementaryIntegral`;
* `Uni.thmExpHexpQ`, `Uni.thmExpArgHexpQ` (over `ℚ`), `Uni.thmExpHexpK`, `Uni.thmExpArgHexpK`,
  `Uni.thmHexpPrimK` (over `ℚ(i)`):
  - `exp(atan(log x))` (via `uDecideLGw` → `exp u · exp(atan u)`, `expHexp` over `ℚ`),
  - `cos(x) exp(atan x)`, `sin(x) exp(atan x)`, `cos(x) exp(1/x)` (`expHexp` over `ℚ(i)`),
  - `exp(exp(atan x))`, `exp(exp(1/x))`, `cos(exp(atan x))`, `sin(exp(1/x))` (`expArgHexp`),
  - `log(x) cos(1/x)`, `atan(x) sin(1/x)` (`hexpPrim` over `ℚ(i)`);
* `Uni.uDecideHexpMore_ok : UOK uDecideHexpMore`,
  `Uni.tDecideHexpMoreG_spec` (`runTrigG`), `Uni.tDecideHexpMoreN_tok : TOK tDecideHexpMoreN`
  (`runTrigN`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Tower

open CPoly GenAnti

/-- `argCodeW` over `R(x)(t₁)` for a hyperexponential `t₁′ = (Hn/Hd) t₁`. -/
def argCodeH {R : Type*} [Field R] [DecidableEq R] [HasNatTest R] (Hn Hd : CPoly R)
    (cs : ℕ → R) (tA : ME) : Option (GPoly (GFrac R)) :=
  argCodeW (hexpW Hn Hd) cs tA

variable {R : Type} [Field R] [DecidableEq R] [CharZero R] [Differential R]
variable [HasNatTest R] [HasRatRoots R]
variable {L : Type} [Field L] [Differential L] [CharZero L]

/-- **`exp v`, `v ∈ R(x)[t₁]` given by a tree over a hyperexponential `t₁′ = (Hn/Hd) t₁`**:
the tree decision of the shape `expArgHexp`. -/
theorem decide3_expArgHexp_code (h0 : ∀ r : R, r′ = 0) (Hn Hd μ : CPoly R) (cs : ℕ → R) (tA : ME)
    (a : GPoly (GFrac R)) (ha : argCodeH Hn Hd cs tA = some a)
    (hc : (Tower3Spec.expArgHexp Hn Hd μ a).certs = true)
    (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (ht₁ : t₁′ = eval₂ ι x (toPoly Hn) / eval₂ ι x (toPoly Hd) * t₁) (h₁ : t₁ ≠ 0)
    (ht₂ : t₂′ = (tA.ev (envA ι x t₁ cs))′ * t₂) (h₂ : t₂ ≠ 0)
    (gen : ∀ z : L, z ∈ Subfield.closure (({x, t₁, t₂} : Set L) ∪ {c : L | c′ = 0}))
    (e : ME) :
    HasElementaryIntegral (e.ev (envEE ι x t₁ t₂ cs)) ↔
      decide3 (.expArgHexp Hn Hd μ a) cs e = true := by
  have ht₁' : ∀ inj₁,
      t₁′ = eval₂ (liftT ι x inj₁) t₁ (Tower3Spec.expArgHexp Hn Hd μ a).w₂ :=
    fun inj₁ ↦ by
      change _ = eval₂ _ _
        (C (algebraMap R[X] (RatFunc R) (toPoly Hn) / algebraMap R[X] (RatFunc R) (toPoly Hd)) * X)
      rw [eval₂_mul, eval₂_C, eval₂_X, map_div₀, liftT_algebraMap, liftT_algebraMap]
      exact ht₁
  refine decide3_spec h0 _ hc ι x t₁ t₂ hι hx h₁ h₂ ht₁' (fun inj₁ inj₂ ↦ ?_) gen cs e
  change t₂′ = eval₂ _ t₂
    (C (val₂ (RatFunc R) (RatFunc (RatFunc R)) (GPoly.derivT (ops₁g R) (hexpW Hn Hd) a,
      [(ops₁g R).one])) * X)
  rw [eval₂_mul, eval₂_C, eval₂_X]
  refine arg_w₃ h0 (hexpW Hn Hd) cs tA a ha ι x t₁ t₂ hι hx inj₁ inj₂ ?_ ht₂
  rw [hexpW, polyVal, polyVal, polyVal, val₁, val₁]
  simp only [eval₂_add, eval₂_C, eval₂_mul, eval₂_X, map_div₀, liftT_algebraMap, ht₁]
  have hz : toPoly (ops₁g R).zero.1 = 0 := by
    simp [ops₁g, COps.normalizeBy, COps.monomial, COps.ofDecidableField]
  simp [hz, mul_comm]

end Tower

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### Part 1: Differential subfield reduction with an optional inner rational primitive -/

section SubfieldPrim

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma thm_deriv_inv_mem (N : IntermediateField Kc E) {v : E} (hv : v ∈ N) (hv' : v′ ∈ N) :
    (v⁻¹)′ ∈ N := by
  by_cases h0 : v = 0
  · rw [h0, inv_zero, map_zero]; exact zero_mem N
  · have h1 : (v * v⁻¹)′ = 0 := by rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    have h2 : (v⁻¹)′ = -(v⁻¹ * v′) / v := by
      rw [eq_div_iff h0]; linear_combination h1
    rw [h2]
    exact div_mem (neg_mem (mul_mem (inv_mem hv) hv')) hv

lemma thm_rat_mem (N : IntermediateField Kc E) (q : ℚ) : (q : E) ∈ N := by
  rw [show (q : E) = algebraMap Kc E (q : Kc) by simp]
  exact N.algebraMap_mem _

lemma thm_me_ev_mem_deriv (N : IntermediateField Kc E) (env : ℕ → E)
    (henv : ∀ i, env i ∈ N ∧ (env i)′ ∈ N) :
    ∀ t : ME, t.ev env ∈ N ∧ (t.ev env)′ ∈ N
  | .cst q => ⟨thm_rat_mem N q,
      by rw [ME.ev, Differential.deriv_ratCast_L]; exact zero_mem N⟩
  | .atom i => henv i
  | .add a b => by
    obtain ⟨ha, ha'⟩ := thm_me_ev_mem_deriv N env henv a
    obtain ⟨hb, hb'⟩ := thm_me_ev_mem_deriv N env henv b
    exact ⟨add_mem ha hb, by rw [ME.ev, map_add]; exact add_mem ha' hb'⟩
  | .mul a b => by
    obtain ⟨ha, ha'⟩ := thm_me_ev_mem_deriv N env henv a
    obtain ⟨hb, hb'⟩ := thm_me_ev_mem_deriv N env henv b
    refine ⟨mul_mem ha hb, ?_⟩
    rw [ME.ev, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha hb') (mul_mem hb ha')
  | .neg a => by
    obtain ⟨ha, ha'⟩ := thm_me_ev_mem_deriv N env henv a
    exact ⟨neg_mem ha, by rw [ME.ev, map_neg]; exact neg_mem ha'⟩
  | .inv a => by
    obtain ⟨ha, ha'⟩ := thm_me_ev_mem_deriv N env henv a
    exact ⟨inv_mem ha, thm_deriv_inv_mem N ha ha'⟩

lemma thm_P_mem (N : IntermediateField Kc E) {x : E} (hx : x ∈ N) (p : CPoly ℚ) :
    P x p ∈ N := by
  unfold P
  rw [aeval_def, eval₂_eq_sum_range]
  exact sum_mem fun i _ ↦ mul_mem (by rw [eq_ratCast]; exact thm_rat_mem N _)
    (pow_mem hx i)

lemma thm_eval₂_mem {R : Type*} [Field R] (N : IntermediateField Kc E) (ι : R →+* E)
    (hι : ∀ r, ι r ∈ N) {x : E} (hx : x ∈ N) (p : R[X]) :
    eval₂ ι x p ∈ N := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ ↦ mul_mem (hι _) (pow_mem hx i)

set_option maxHeartbeats 3200000 in
/-- **Subfield decision for a height-three tower over `R ∈ {ℚ, ℚ(i)}` with an optional unused
inner rational primitive `pOpt`**: if `N = adjoin Kc {x, t₁, t₂, κ₀}` (`κ₀′ = 0`) is closed under
derivation (`t₁′, t₂′ ∈ N`) and every node of `e` either evaluates into `N` or equals
`primNode isA u₀` (`u₀ ∈ ℚ(x)`), then `N` is a differential tower generated by `x, t₁, t₂` and
its constants, and `HasElementaryIntegral` in `N` is equivalent to `HasElementaryIntegral` in `E`. -/
theorem thm_subfield_hei {R : Type} [Field R]
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1)
    (e : UE) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (ι : R →+* E) (hιc : ∀ r, (ι r)′ = 0)
    (t₁ t₂ κ₀ : E) (hκ₀ : κ₀′ = 0)
    (hιN : ∀ r, ι r ∈ adjoin Kc ({x, t₁, t₂, κ₀} : Set E))
    (ht₁N : t₁′ ∈ adjoin Kc ({x, t₁, t₂, κ₀} : Set E))
    (ht₂N : t₂′ ∈ adjoin Kc ({x, t₁, t₂, κ₀} : Set E))
    (hκ₀E : κ₀ ∈ adjoin Kc (insert x (ρ '' {s | s ∈ e.nodes})))
    (h1E : t₁ ∈ adjoin Kc (insert x (ρ '' {s | s ∈ e.nodes})))
    (h2E : t₂ ∈ adjoin Kc (insert x (ρ '' {s | s ∈ e.nodes})))
    (pOpt : Option (Bool × UE))
    (hpOpt : ∀ iu, pOpt = some iu → primNode iu.1 iu.2 ∈ e.nodes ∧ (ratOf iu.2).isSome = true)
    (hnodes : ∀ s ∈ e.nodes, ρ s ∈ adjoin Kc ({x, t₁, t₂, κ₀} : Set E) ∨
      ∃ iu, pOpt = some iu ∧ s = primNode iu.1 iu.2)
    (cs : ℕ → R) (t : ME) :
    ∃ (N : IntermediateField Kc E) (hNc : DerivClosed N),
      letI : Differential N := differentialOfDerivClosed hNc
      ∃ (ιN : R →+* N) (xN t₁N t₂N : N),
        (∀ r, ((ιN r : N) : E) = ι r) ∧
        (xN : E) = x ∧ (t₁N : E) = t₁ ∧ (t₂N : E) = t₂ ∧
        (∀ r, (ιN r)′ = 0) ∧ xN′ = 1 ∧
        (∀ z : N, z ∈ Subfield.closure (({xN, t₁N, t₂N} : Set N) ∪ {c : N | c′ = 0})) ∧
        (HasElementaryIntegral (t.ev (Tower.envEE ι x t₁ t₂ cs)) ↔
          HasElementaryIntegral (t.ev (Tower.envEE ιN xN t₁N t₂N cs))) := by
  classical
  set S : Set E := {x, t₁, t₂, κ₀} with hS
  set N : IntermediateField Kc E := adjoin Kc S with hN
  have hxN : x ∈ N := subset_adjoin Kc S (Or.inl rfl)
  have h1N : t₁ ∈ N := subset_adjoin Kc S (Or.inr (Or.inl rfl))
  have h2N : t₂ ∈ N := subset_adjoin Kc S (Or.inr (Or.inr (Or.inl rfl)))
  have hκN : κ₀ ∈ N := subset_adjoin Kc S (Or.inr (Or.inr (Or.inr rfl)))
  have hNc : DerivClosed N := by
    have h := (derivClosed_bot (F := Kc) (K := E)).adjoin_set S (by
      intro w hw
      refine (le_sup_right : adjoin Kc S ≤ ⊥ ⊔ adjoin Kc S) ?_
      rcases hw with rfl | rfl | rfl | rfl
      · rw [hx]; exact one_mem _
      · exact ht₁N
      · exact ht₂N
      · rw [hκ₀]; exact zero_mem _)
    rwa [bot_sup_eq] at h
  letI : Differential N := differentialOfDerivClosed hNc
  haveI : DifferentialAlgebra N E := differentialAlgebra_of_derivClosed hNc
  haveI : DifferentialAlgebra Kc N := ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := E) k)⟩
  haveI : CharZero N := charZero_of_injective_algebraMap (algebraMap Kc N).injective
  let ιN : R →+* N := ι.codRestrict N hιN
  let xN : N := ⟨x, hxN⟩
  let t₁N : N := ⟨t₁, h1N⟩
  let t₂N : N := ⟨t₂, h2N⟩
  let κN : N := ⟨κ₀, hκN⟩
  have hιNd : ∀ r, ((ιN r : N) : E) = ι r := fun _ ↦ rfl
  have hιNc : ∀ r, (ιN r)′ = 0 := fun r ↦ Subtype.ext (by show ((ιN r : N) : E)′ = 0; exact hιc r)
  have hxN' : xN′ = 1 := Subtype.ext (by show ((xN : N) : E)′ = 1; exact hx)
  have hκN' : κN′ = 0 := Subtype.ext (by show ((κN : N) : E)′ = 0; exact hκ₀)
  have hgenN : ∀ z : N, z ∈ Subfield.closure (({xN, t₁N, t₂N} : Set N) ∪ {c : N | c′ = 0}) := by
    intro z
    have himg : N.val '' ({xN, t₁N, t₂N, κN} : Set N) = S := by
      rw [hS, Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
      rfl
    have hz : (z : E) ∈ (adjoin Kc ({xN, t₁N, t₂N, κN} : Set N)).map N.val := by
      rw [adjoin_map, himg, ← hN]; exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    obtain rfl : w = z := Subtype.ext hwz
    have hw' : w ∈ Subfield.closure
        (Set.range (algebraMap Kc N) ∪ ({xN, t₁N, t₂N, κN} : Set N)) := hw
    refine Subfield.closure_le.mpr ?_ hw'
    rintro y (⟨k, rfl⟩ | rfl | rfl | rfl | rfl)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc N k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
    · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inr rfl)))
    · exact Subfield.subset_closure (Or.inr hκN')
  set fN : N := t.ev (Tower.envEE ιN xN t₁N t₂N cs)
  have hval : (fN : E) = t.ev (Tower.envEE ι x t₁ t₂ cs) := by
    have h := ME.map_ev (algebraMap N E) (Tower.envEE ιN xN t₁N t₂N cs) t
    have henv : (fun i ↦ algebraMap N E (Tower.envEE ιN xN t₁N t₂N cs i)) =
        Tower.envEE ι x t₁ t₂ cs := by
      funext i
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | n + 3 => rfl
    rw [henv] at h
    exact h
  refine ⟨N, hNc, ιN, xN, t₁N, t₂N, hιNd, rfl, rfl, rfl, hιNc, hxN', hgenN, ?_⟩
  rw [← hval]
  cases hp : pOpt with
  | none =>
    have htop : ∀ z : E, z ∈ Differential.stepTop (⊥ : IntermediateField N E) [] := by
      intro z
      have hle : adjoin Kc (insert x (ρ '' {s | s ∈ e.nodes})) ≤ N := by
        rw [adjoin_le_iff]
        rintro w (rfl | ⟨s, hs, rfl⟩)
        · exact hxN
        · rcases hnodes s hs with hsN | ⟨iu, hiu, -⟩
          · exact hsN
          · rw [hp] at hiu; cases hiu
      exact (⊥ : IntermediateField N E).algebraMap_mem ⟨z, hle (hG z)⟩
    exact Differential.hei_iff_steps N hNc [] trivial htop fN
  | some iu =>
    obtain ⟨hm₀, hrat⟩ := hpOpt iu hp
    obtain ⟨ND₀, hND₀⟩ := Option.isSome_iff_exists.mp hrat
    have hPne : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦ P_ne_zero hC x hx q hq
    have hv₀ : UE.val x ρ iu.2 = P x ND₀.1 / P x ND₀.2 := ratOf_val x ρ hPne iu.2 ND₀ hND₀
    have hA₀N : UE.val x ρ iu.2 ∈ N := by
      rw [hv₀]; exact div_mem (thm_P_mem N hxN ND₀.1) (thm_P_mem N hxN ND₀.2)
    have hA₀bot : UE.val x ρ iu.2 ∈ (⊥ : IntermediateField N E) :=
      (⊥ : IntermediateField N E).algebraMap_mem ⟨_, hA₀N⟩
    set g : E := ρ (primNode iu.1 iu.2)
    have hstep : Differential.GStep (⊥ : IntermediateField N E) g 0 := by
      cases hisA : iu.1 with
      | false =>
        have hL := hR.2.2.1 iu.2 (by simpa [primNode, hisA] using hm₀)
        exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨UE.val x ρ iu.2, hA₀bot,
          by simpa [g, primNode, hisA] using hL.1, hL.2⟩)⟩
      | true =>
        have hA := hR.2.2.2.1 iu.2 (by simpa [primNode, hisA] using hm₀)
        exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨UE.val x ρ iu.2, hA₀bot,
          by simpa [g, primNode, hisA] using hA.1, hA.2⟩))⟩
    have htop : ∀ z : E, z ∈ Differential.stepTop (⊥ : IntermediateField N E) [(g, 0)] := by
      intro z
      set Top : IntermediateField N E :=
        (⊥ : IntermediateField N E) ⊔ IntermediateField.adjoin N {g, (0 : E)}
      have hNTop : ∀ w ∈ N, w ∈ Top := fun w hw ↦
        (le_sup_left : (⊥ : IntermediateField N E) ≤ Top)
          ((⊥ : IntermediateField N E).algebraMap_mem ⟨w, hw⟩)
      have hgTop : g ∈ Top :=
        (le_sup_right : IntermediateField.adjoin N {g, (0 : E)} ≤ Top)
          (subset_adjoin N {g, (0 : E)} (Set.mem_insert g _))
      have hle : adjoin Kc (insert x (ρ '' {s | s ∈ e.nodes})) ≤ Top.restrictScalars Kc := by
        rw [adjoin_le_iff]
        rintro w (hwx | ⟨s, hs, rfl⟩)
        · rw [hwx]; exact hNTop x hxN
        · rcases hnodes s hs with hsN | ⟨iu', hiu', rfl⟩
          · exact hNTop _ hsN
          · rw [hp] at hiu'
            obtain rfl := Option.some.inj hiu'
            exact hgTop
      exact hle (hG z)
    exact Differential.hei_iff_steps N hNc [(g, 0)] ⟨hstep, trivial⟩ htop fN

end SubfieldPrim

/-! ### Part 2: Hyperexponential exponents over `ℚ` and `ℚ(i)` -/

/-- Check that every node of `e` is in `allowed`. -/
def thmNodesSub (e : UE) (allowed : List UE) : Bool :=
  e.nodes.all (fun s ↦ decide (s ∈ allowed))

/-- Check that every node in `req` appears in `e.nodes`. -/
def thmNodesHas (e : UE) (req : List UE) : Bool :=
  req.all (fun s ↦ decide (s ∈ e.nodes))

/-- Rational expression in `x` over `ℚ(i) = NFC.NF f`, with nonzero denominator. -/
def thmRatK (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ : UE) :
    UE → Option (CPoly (NFC.NF f) × CPoly (NFC.NF f))
  | .x => some ([0, 1], [1])
  | .cst q => some ([((q : ℚ) : NFC.NF f)], [1])
  | .add a b =>
    (thmRatK f rκ a).bind fun p ↦ (thmRatK f rκ b).map fun q ↦
      (CPoly.add (CPoly.mul p.1 q.2) (CPoly.mul q.1 p.2), CPoly.mul p.2 q.2)
  | .mul a b =>
    (thmRatK f rκ a).bind fun p ↦ (thmRatK f rκ b).map fun q ↦
      (CPoly.mul p.1 q.1, CPoly.mul p.2 q.2)
  | .neg a => (thmRatK f rκ a).map fun p ↦ (CPoly.neg p.1, p.2)
  | .inv a =>
    (thmRatK f rκ a).bind fun p ↦
      if CPoly.isZero p.1 then none else some (p.2, p.1)
  | .root n a => if UE.root n a = rκ then some ([NFC.mk f [0, 1]], [1]) else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

private lemma thm_isZero_one {R : Type*} [Field R] [DecidableEq R] :
    CPoly.isZero ([1] : CPoly R) = false := by
  rw [Bool.eq_false_iff]; intro hz
  have h1 : toPoly ([1] : CPoly R) = 0 := (CPoly.isZero_iff _).mp hz
  simp [CPoly.toPoly] at h1

private lemma thm_isZero_mul_false {R : Type*} [Field R] [DecidableEq R] {p q : CPoly R}
    (hp : CPoly.isZero p = false) (hq : CPoly.isZero q = false) :
    CPoly.isZero (CPoly.mul p q) = false := by
  rw [Bool.eq_false_iff]; intro hz
  have h0 : toPoly (CPoly.mul p q) = 0 := (CPoly.isZero_iff _).mp hz
  rw [toPoly_mul, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · rw [(CPoly.isZero_iff _).mpr h0] at hp; cases hp
  · rw [(CPoly.isZero_iff _).mpr h0] at hq; cases hq

lemma thmRatK_den (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ : UE) :
    ∀ (u : UE) (p : CPoly (NFC.NF f) × CPoly (NFC.NF f)),
      thmRatK f rκ u = some p → CPoly.isZero p.2 = false
  | .x, p, h => by obtain rfl := Option.some.inj h; exact thm_isZero_one
  | .cst _, p, h => by obtain rfl := Option.some.inj h; exact thm_isZero_one
  | .add a b, p, h => by
    simp only [thmRatK] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    exact thm_isZero_mul_false (thmRatK_den f rκ a p₁ h₁) (thmRatK_den f rκ b p₂ h₂)
  | .mul a b, p, h => by
    simp only [thmRatK] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    exact thm_isZero_mul_false (thmRatK_den f rκ a p₁ h₁) (thmRatK_den f rκ b p₂ h₂)
  | .neg a, p, h => by
    simp only [thmRatK] at h
    obtain ⟨p₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    exact thmRatK_den f rκ a p₁ h₁
  | .inv a, p, h => by
    simp only [thmRatK] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h; simpa using hz
  | .root n a, p, h => by
    simp only [thmRatK] at h; split_ifs at h
    obtain rfl := Option.some.inj h; exact thm_isZero_one
  | .exp _, _, h => by cases h
  | .log _, _, h => by cases h
  | .atan _, _, h => by cases h

lemma thm_eval₂_ne_zero {R E : Type*} [Field R] [DecidableEq R] [CharZero R] [Differential R]
    [Field E] [Differential E] [CharZero E] (h0 : ∀ r : R, r′ = 0)
    (ι : R →+* E) (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1)
    {p : CPoly R} (hp : CPoly.isZero p = false) :
    eval₂ ι x (toPoly p) ≠ 0 := by
  intro hev
  have hp0 : toPoly p = 0 := Tower.transc_x h0 ι hι x hx (toPoly p) hev
  rw [(CPoly.isZero_iff p).mpr hp0] at hp; cases hp

lemma thmRatK_val {E : Type*} [Field E] [CharZero E] [Differential E] (f : CPoly ℚ)
    [Fact (Irreducible (toPoly f))] (rκ : UE) (ρ : UE → E) (ι : NFC.NF f →+* E)
    (hιg : ι (NFC.mk f [0, 1]) = ρ rκ) (hιc : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1) :
    ∀ (u : UE) (p : CPoly (NFC.NF f) × CPoly (NFC.NF f)),
      thmRatK f rκ u = some p →
      UE.val x ρ u = eval₂ ι x (toPoly p.1) / eval₂ ι x (toPoly p.2)
  | .x, p, h => by obtain rfl := Option.some.inj h; simp [UE.val, CPoly.toPoly]
  | .cst q, p, h => by obtain rfl := Option.some.inj h; simp [UE.val, CPoly.toPoly]
  | .add a b, p, h => by
    letI : Differential (NFC.NF f) := ⟨0⟩
    simp only [thmRatK] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    have hd₁ := thm_eval₂_ne_zero (fun _ ↦ rfl) ι hιc x hx (thmRatK_den f rκ a p₁ h₁)
    have hd₂ := thm_eval₂_ne_zero (fun _ ↦ rfl) ι hιc x hx (thmRatK_den f rκ b p₂ h₂)
    rw [UE.val, thmRatK_val f rκ ρ ι hιg hιc x hx a p₁ h₁,
      thmRatK_val f rκ ρ ι hιg hιc x hx b p₂ h₂, toPoly_add, toPoly_mul, toPoly_mul, toPoly_mul,
      eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul]
    field_simp
  | .mul a b, p, h => by
    simp only [thmRatK] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, thmRatK_val f rκ ρ ι hιg hιc x hx a p₁ h₁,
      thmRatK_val f rκ ρ ι hιg hιc x hx b p₂ h₂, toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul,
      mul_div_mul_comm]
  | .neg a, p, h => by
    simp only [thmRatK] at h
    obtain ⟨p₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, thmRatK_val f rκ ρ ι hιg hιc x hx a p₁ h₁, toPoly_neg, eval₂_neg, neg_div]
  | .inv a, p, h => by
    simp only [thmRatK] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    rw [UE.val, thmRatK_val f rκ ρ ι hιg hιc x hx a p₁ h₁, inv_div]
  | .root n a, p, h => by
    simp only [thmRatK] at h; split_ifs at h with heq
    obtain rfl := Option.some.inj h
    rw [UE.val, heq, ← hιg]; simp [CPoly.toPoly]
  | .exp _, _, h => by cases h
  | .log _, _, h => by cases h
  | .atan _, _, h => by cases h

/-- `a = q · n + N/D` over `ℚ(i) = NFC.NF f`, `q ∈ ℚ`. -/
def thmLinBaseK (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ n a : UE) :
    Option (ℚ × CPoly (NFC.NF f) × CPoly (NFC.NF f)) :=
  if a = n then some (1, [], [1])
  else match cstMul? n a with
    | some q => some (q, [], [1])
    | none => (thmRatK f rκ a).map fun ND ↦ (0, ND.1, ND.2)

def thmLinNodeK (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ n : UE) :
    UE → Option (ℚ × CPoly (NFC.NF f) × CPoly (NFC.NF f))
  | .add a b =>
    (thmLinNodeK f rκ n a).bind fun r₁ ↦ (thmLinNodeK f rκ n b).map fun r₂ ↦
      (r₁.1 + r₂.1, CPoly.add (CPoly.mul r₁.2.1 r₂.2.2) (CPoly.mul r₂.2.1 r₁.2.2),
        CPoly.mul r₁.2.2 r₂.2.2)
  | .x => thmLinBaseK f rκ n .x
  | .cst q => thmLinBaseK f rκ n (.cst q)
  | .mul a b => thmLinBaseK f rκ n (.mul a b)
  | .neg a => thmLinBaseK f rκ n (.neg a)
  | .inv a => thmLinBaseK f rκ n (.inv a)
  | .root k a => thmLinBaseK f rκ n (.root k a)
  | .exp a => thmLinBaseK f rκ n (.exp a)
  | .log a => thmLinBaseK f rκ n (.log a)
  | .atan a => thmLinBaseK f rκ n (.atan a)

lemma thmLinBaseK_val {E : Type*} [Field E] [CharZero E] [Differential E] (f : CPoly ℚ)
    [Fact (Irreducible (toPoly f))] (rκ n a : UE) (ρ : UE → E) (ι : NFC.NF f →+* E)
    (hιg : ι (NFC.mk f [0, 1]) = ρ rκ) (hιc : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1)
    (r : ℚ × CPoly (NFC.NF f) × CPoly (NFC.NF f)) (h : thmLinBaseK f rκ n a = some r) :
    CPoly.isZero r.2.2 = false ∧
      UE.val x ρ a = (r.1 : E) * UE.val x ρ n +
        eval₂ ι x (toPoly r.2.1) / eval₂ ι x (toPoly r.2.2) := by
  unfold thmLinBaseK at h
  split_ifs at h with h1
  · obtain rfl := Option.some.inj h
    exact ⟨thm_isZero_one, by rw [h1]; simp [CPoly.toPoly]⟩
  · rcases hq : cstMul? n a with _ | q
    · rw [hq] at h
      obtain ⟨ND, hND, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨thmRatK_den f rκ a ND hND,
        by rw [thmRatK_val f rκ ρ ι hιg hιc x hx a ND hND]; simp⟩
    · rw [hq] at h
      obtain rfl := Option.some.inj h
      exact ⟨thm_isZero_one, by rw [cstMul?_spec n a q hq]; simp [UE.val, CPoly.toPoly]⟩

lemma thmLinNodeK_val {E : Type*} [Field E] [CharZero E] [Differential E] (f : CPoly ℚ)
    [Fact (Irreducible (toPoly f))] (rκ n : UE) (ρ : UE → E) (ι : NFC.NF f →+* E)
    (hιg : ι (NFC.mk f [0, 1]) = ρ rκ) (hιc : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1) :
    ∀ (a : UE) (r : ℚ × CPoly (NFC.NF f) × CPoly (NFC.NF f)),
      thmLinNodeK f rκ n a = some r →
      CPoly.isZero r.2.2 = false ∧
        UE.val x ρ a = (r.1 : E) * UE.val x ρ n +
          eval₂ ι x (toPoly r.2.1) / eval₂ ι x (toPoly r.2.2)
  | .add a b, r, h => by
    letI : Differential (NFC.NF f) := ⟨0⟩
    simp only [thmLinNodeK] at h
    obtain ⟨r₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hz₁, hv₁⟩ := thmLinNodeK_val f rκ n ρ ι hιg hιc x hx a r₁ h₁
    obtain ⟨hz₂, hv₂⟩ := thmLinNodeK_val f rκ n ρ ι hιg hιc x hx b r₂ h₂
    have hd₁ := thm_eval₂_ne_zero (fun _ ↦ rfl) ι hιc x hx hz₁
    have hd₂ := thm_eval₂_ne_zero (fun _ ↦ rfl) ι hιc x hx hz₂
    refine ⟨thm_isZero_mul_false hz₁ hz₂, ?_⟩
    rw [UE.val, hv₁, hv₂, toPoly_add, toPoly_mul, toPoly_mul, toPoly_mul,
      eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul]
    push_cast; field_simp; ring
  | .x, r, h => thmLinBaseK_val f rκ n _ ρ ι hιg hιc x hx r h
  | .cst _, r, h => thmLinBaseK_val f rκ n _ ρ ι hιg hιc x hx r h
  | .mul _ _, r, h => thmLinBaseK_val f rκ n _ ρ ι hιg hιc x hx r h
  | .neg _, r, h => thmLinBaseK_val f rκ n _ ρ ι hιg hιc x hx r h
  | .inv _, r, h => thmLinBaseK_val f rκ n _ ρ ι hιg hιc x hx r h
  | .root _ _, r, h => thmLinBaseK_val f rκ n _ ρ ι hιg hιc x hx r h
  | .exp _, r, h => thmLinBaseK_val f rκ n _ ρ ι hιg hιc x hx r h
  | .log _, r, h => thmLinBaseK_val f rκ n _ ρ ι hιg hιc x hx r h
  | .atan _, r, h => thmLinBaseK_val f rκ n _ ρ ι hιg hιc x hx r h

/-- Reduce `(num, den)` by `gcd` over any decidable field `R`. -/
def thmRedFrac {R : Type*} [Field R] [DecidableEq R] (num den : CPoly R) :
    CPoly R × CPoly R :=
  let g := CPoly.trim (CPoly.egcd num den).1
  (CPoly.trim (CPoly.divMod num g).1, CPoly.trim (CPoly.divMod den g).1)

/-- `(N/D)′ D² = N′ D − N D′` over any field `R`. -/
def thmRatDerN {R : Type*} [Field R] [DecidableEq R] (N D : CPoly R) : CPoly R :=
  CPoly.sub (CPoly.mul (CPoly.deriv N) D) (CPoly.mul N (CPoly.deriv D))

/-- Cross-multiplication check `Hn/Hd = q En/Ed + (N/D)′` over any field `R`. -/
def thmHexpChk {R : Type*} [Field R] [DecidableEq R] [CharZero R]
    (q : ℚ) (N D En Ed Hn Hd : CPoly R) : Bool :=
  !CPoly.isZero Hd && CPoly.isZero (CPoly.sub
    (CPoly.mul (CPoly.mul Hn Ed) (CPoly.mul D D))
    (CPoly.mul (CPoly.add (CPoly.smul (q : R) (CPoly.mul En (CPoly.mul D D)))
      (CPoly.mul (thmRatDerN N D) Ed)) Hd))

lemma thmHexpChk_sound {R E : Type*} [Field R] [DecidableEq R] [CharZero R] [Differential R]
    [Field E] [CharZero E] [Differential E] (h0 : ∀ r : R, r′ = 0)
    (ι : R →+* E) (hιc : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1)
    (q : ℚ) (N D En Ed Hn Hd : CPoly R)
    (hD0 : CPoly.isZero D = false) (hEd0 : CPoly.isZero Ed = false)
    (hchk : thmHexpChk q N D En Ed Hn Hd = true)
    {v p : E} (hv : v = (q : E) * p + eval₂ ι x (toPoly N) / eval₂ ι x (toPoly D))
    (hp' : p′ = eval₂ ι x (toPoly En) / eval₂ ι x (toPoly Ed)) :
    v′ = eval₂ ι x (toPoly Hn) / eval₂ ι x (toPoly Hd) := by
  simp only [thmHexpChk, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨hHd0, hcross⟩ := hchk
  have hDE := thm_eval₂_ne_zero h0 ι hιc x hx hD0
  have hEdE := thm_eval₂_ne_zero h0 ι hιc x hx hEd0
  have hHdE := thm_eval₂_ne_zero h0 ι hιc x hx hHd0
  have hcrP := (CPoly.isZero_iff _).mp hcross
  have hcrE := congrArg (eval₂ ι x) hcrP
  simp only [thmRatDerN, toPoly_sub, toPoly_mul, toPoly_add, toPoly_smul, toPoly_deriv,
    eval₂_sub, eval₂_mul, eval₂_add, eval₂_C, map_ratCast, eval₂_zero] at hcrE
  have hcr0 := sub_eq_zero.mp hcrE
  rw [hv, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Differential.deriv_ratCast_L,
    mul_zero, add_zero, hp', Derivation.leibniz_div, deriv_eval₂_const ι hιc x hx,
    deriv_eval₂_const ι hιc x hx]
  simp only [smul_eq_mul]
  field_simp
  linear_combination -hcr0

/-- Extract hyperexponential data `(pOpt, Hn, Hd, μ)` over `ℚ` for `exp h`. -/
def thmHexpDataQ (h : UE) : Option (Option (Bool × UE) × CPoly ℚ × CPoly ℚ × CPoly ℚ) :=
  match primNodes h with
  | [] =>
    (ratOf h).bind fun ND ↦
      let num := CPoly.trim (thmRatDerN ND.1 ND.2)
      let den := CPoly.trim (CPoly.mul ND.2 ND.2)
      let GH := thmRedFrac num den
      let μ := CPoly.findMu (CPoly.simplePart GH.2) (CPoly.residuePolyW GH.1 GH.2)
      if thmHexpChk 0 ND.1 ND.2 [0] [1] GH.1 GH.2 then some (none, GH.1, GH.2, μ) else none
  | [(isA, u₀)] =>
    (primEtaR isA u₀).bind fun ED ↦
      if primChk isA u₀ ED.1 ED.2 && !isZero ED.1 && !isZero ED.2 && (ratOf u₀).isSome then
        (linNodeR (primNode isA u₀) h).bind fun r ↦
          let D2 := CPoly.mul r.2.2 r.2.2
          let num := CPoly.trim (CPoly.add (CPoly.smul r.1 (CPoly.mul ED.1 D2))
            (CPoly.mul (thmRatDerN r.2.1 r.2.2) ED.2))
          let den := CPoly.trim (CPoly.mul ED.2 D2)
          let GH := thmRedFrac num den
          let μ := CPoly.findMu (CPoly.simplePart GH.2) (CPoly.residuePolyW GH.1 GH.2)
          if thmHexpChk r.1 r.2.1 r.2.2 ED.1 ED.2 GH.1 GH.2 then
            some (some (isA, u₀), GH.1, GH.2, μ)
          else none
      else none
  | _ => none

/-- Extract hyperexponential data `(pOpt, Hn, Hd, μ)` over `ℚ(i)` for `exp h`. -/
def thmHexpDataK (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ h : UE) :
    Option (Option (Bool × UE) × CPoly (NFC.NF f) × CPoly (NFC.NF f) × CPoly (NFC.NF f)) :=
  match primNodes h with
  | [] =>
    (thmRatK f rκ h).bind fun ND ↦
      let num := CPoly.trim (thmRatDerN ND.1 ND.2)
      let den := CPoly.trim (CPoly.mul ND.2 ND.2)
      let GH := thmRedFrac num den
      let μ := CPoly.findMu (CPoly.simplePart GH.2) (CPoly.residuePolyW GH.1 GH.2)
      if thmHexpChk 0 ND.1 ND.2 [0] [1] GH.1 GH.2 then some (none, GH.1, GH.2, μ) else none
  | [(isA, u₀)] =>
    (primEtaR isA u₀).bind fun ED ↦
      if primChk isA u₀ ED.1 ED.2 && !isZero ED.1 && !isZero ED.2 && (ratOf u₀).isSome then
        let EnK := castNF f ED.1
        let EdK := castNF f ED.2
        (thmLinNodeK f rκ (primNode isA u₀) h).bind fun r ↦
          let D2 := CPoly.mul r.2.2 r.2.2
          let num := CPoly.trim (CPoly.add (CPoly.smul (r.1 : NFC.NF f) (CPoly.mul EnK D2))
            (CPoly.mul (thmRatDerN r.2.1 r.2.2) EdK))
          let den := CPoly.trim (CPoly.mul EdK D2)
          let GH := thmRedFrac num den
          let μ := CPoly.findMu (CPoly.simplePart GH.2) (CPoly.residuePolyW GH.1 GH.2)
          if !CPoly.isZero EdK && thmHexpChk r.1 r.2.1 r.2.2 EnK EdK GH.1 GH.2 then
            some (some (isA, u₀), GH.1, GH.2, μ)
          else none
      else none
  | _ => none

lemma thm_nodes_sub : ∀ (t n : UE), n ∈ t.nodes → ∀ s ∈ n.nodes, s ∈ t.nodes
  | .x, _, h => by simp [nodes] at h
  | .cst _, _, h => by simp [nodes] at h
  | .add a b, n, h => fun s hs ↦ by
    simp only [nodes, List.mem_append] at h ⊢
    exact h.imp (fun h1 ↦ thm_nodes_sub a n h1 s hs) (fun h2 ↦ thm_nodes_sub b n h2 s hs)
  | .mul a b, n, h => fun s hs ↦ by
    simp only [nodes, List.mem_append] at h ⊢
    exact h.imp (fun h1 ↦ thm_nodes_sub a n h1 s hs) (fun h2 ↦ thm_nodes_sub b n h2 s hs)
  | .neg a, n, h => thm_nodes_sub a n h
  | .inv a, n, h => thm_nodes_sub a n h
  | .root k a, n, h => fun s hs ↦ by
    rcases (by simpa [nodes] using h : n ∈ a.nodes ∨ n = .root k a) with h' | rfl
    · exact List.mem_append_left _ (thm_nodes_sub a n h' s hs)
    · exact hs
  | .exp a, n, h => fun s hs ↦ by
    rcases (by simpa [nodes] using h : n ∈ a.nodes ∨ n = .exp a) with h' | rfl
    · exact List.mem_append_left _ (thm_nodes_sub a n h' s hs)
    · exact hs
  | .log a, n, h => fun s hs ↦ by
    rcases (by simpa [nodes] using h : n ∈ a.nodes ∨ n = .log a) with h' | rfl
    · exact List.mem_append_left _ (thm_nodes_sub a n h' s hs)
    · exact hs
  | .atan a, n, h => fun s hs ↦ by
    rcases (by simpa [nodes] using h : n ∈ a.nodes ∨ n = .atan a) with h' | rfl
    · exact List.mem_append_left _ (thm_nodes_sub a n h' s hs)
    · exact hs

/-! ### Part 3: Certified `UOK` deciders for `expHexp`, `expArgHexp`, and `hexpPrim` -/

def thmAllowed (base : List UE) : Option (Bool × UE) → List UE
  | none => base
  | some (isA, u₀) => base ++ [primNode isA u₀]

def thmReq (base : List UE) : Option (Bool × UE) → List UE
  | none => base
  | some (isA, u₀) => base ++ [primNode isA u₀]

/-- `Tower3Spec.expHexp` over `ℚ` (with optional inner rational primitive in `h1`). -/
def thmExpHexpQ (h1 a2 e : UE) : Option Bool :=
  (thmHexpDataQ h1).bind fun ⟨pOpt, Hn, Hd, μ⟩ ↦
  (polyOf a2).bind fun p ↦
    if thmNodesSub e (thmAllowed [.exp h1, .exp a2] pOpt) &&
        thmNodesHas e (thmReq [.exp h1, .exp a2] pOpt) &&
        (Tower.Tower3Spec.expHexp Hn Hd μ p).certs then
      (toMEnn (.exp h1) (.exp a2) e).map fun t ↦
        Tower.decide3 (.expHexp Hn Hd μ p) (fun _ ↦ 0) t
    else none

/-- `Tower3Spec.expArgHexp` over `ℚ` (with optional inner rational primitive in `h1`). -/
def thmExpArgHexpQ (h1 v2 e : UE) : Option Bool :=
  (thmHexpDataQ h1).bind fun ⟨pOpt, Hn, Hd, μ⟩ ↦
  (toMEnn (.exp h1) (.exp h1) v2).bind fun tA ↦
  (Tower.argCodeH Hn Hd (fun _ ↦ (0 : ℚ)) tA).bind fun a ↦
    if thmNodesSub e (thmAllowed [.exp h1, .exp v2] pOpt) &&
        thmNodesHas e (thmReq [.exp h1, .exp v2] pOpt) &&
        (Tower.Tower3Spec.expArgHexp Hn Hd μ a).certs then
      (toMEnn (.exp h1) (.exp v2) e).map fun t ↦
        Tower.decide3 (.expArgHexp Hn Hd μ a) (fun _ ↦ 0) t
    else none

/-- `Tower3Spec.expHexp` over `ℚ(i)` (with optional inner rational primitive in `h1`). -/
def thmExpHexpK (h1 a2 e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    (thmHexpDataK fIae UT.kap h1).bind fun ⟨pOpt, Hn, Hd, μ⟩ ↦
    (polyK fIae UT.kap a2).bind fun p ↦
      if thmNodesSub e (thmAllowed [UT.kap, .exp h1, .exp a2] pOpt) &&
          thmNodesHas e (thmReq [UT.kap, .exp h1, .exp a2] pOpt) &&
          (Tower.Tower3Spec.expHexp Hn Hd μ p).certs then
        (toMEkp UT.kap (.exp h1) (.exp a2) e).map fun t ↦
          Tower.decide3 (.expHexp Hn Hd μ p) (fun _ ↦ NFC.mk fIae [0, 1]) t
      else none
  else none

/-- `Tower3Spec.expArgHexp` over `ℚ(i)` (with optional inner rational primitive in `h1`). -/
def thmExpArgHexpK (h1 v2 e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    (thmHexpDataK fIae UT.kap h1).bind fun ⟨pOpt, Hn, Hd, μ⟩ ↦
    (toMEkp UT.kap (.exp h1) (.exp h1) v2).bind fun tA ↦
    (Tower.argCodeH Hn Hd (fun _ ↦ NFC.mk fIae [0, 1]) tA).bind fun a ↦
      if thmNodesSub e (thmAllowed [UT.kap, .exp h1, .exp v2] pOpt) &&
          thmNodesHas e (thmReq [UT.kap, .exp h1, .exp v2] pOpt) &&
          (Tower.Tower3Spec.expArgHexp Hn Hd μ a).certs then
        (toMEkp UT.kap (.exp h1) (.exp v2) e).map fun t ↦
          Tower.decide3 (.expArgHexp Hn Hd μ a) (fun _ ↦ NFC.mk fIae [0, 1]) t
      else none
  else none

/-- `Tower3Spec.hexpPrim` over `ℚ(i)`: `t₁ = primNode isA u1` (`u1 ∈ ℚ(x)`),
`t₂ = exp h2` (`h2 = q t₁ + R(x)`, `R ∈ ℚ(i)(x)`). -/
def thmHexpPrimK (isA : Bool) (u1 h2 e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, primNode isA u1, .exp h2] then
      (primEtaR isA u1).bind fun ED ↦
        if primChk isA u1 ED.1 ED.2 && !isZero ED.1 && !isZero ED.2 then
          let EnK := castNF fIae ED.1
          let EdK := castNF fIae ED.2
          (thmLinNodeK fIae UT.kap (primNode isA u1) h2).bind fun r ↦
            let D2 := CPoly.mul r.2.2 r.2.2
            let num := CPoly.trim (CPoly.add (CPoly.smul (r.1 : NFC.NF fIae) (CPoly.mul EnK D2))
              (CPoly.mul (thmRatDerN r.2.1 r.2.2) EdK))
            let den := CPoly.trim (CPoly.mul EdK D2)
            let GH := thmRedFrac num den
            let μ := CPoly.findMu (CPoly.simplePart GH.2) (CPoly.residuePolyW GH.1 GH.2)
            let Iη₁ := CPoly.integrateRational EnK EdK
            if !CPoly.isZero EdK && thmHexpChk r.1 r.2.1 r.2.2 EnK EdK GH.1 GH.2 &&
                (Tower.Tower3Spec.hexpPrim EnK EdK Iη₁ GH.1 GH.2 μ).certs then
              (toMEkp UT.kap (primNode isA u1) (.exp h2) e).map fun t ↦
                Tower.decide3 (.hexpPrim EnK EdK Iη₁ GH.1 GH.2 μ) (fun _ ↦ NFC.mk fIae [0, 1]) t
            else none
        else none
    else none
  else none

section Proofs

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma thmHexpDataQ_spec (h1 e : UE)
    (pOpt : Option (Bool × UE)) (Hn Hd μ : CPoly ℚ)
    (hd : thmHexpDataQ h1 = some (pOpt, Hn, Hd, μ))
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hh1 : UE.exp h1 ∈ e.nodes)
    (hpMem : ∀ iu, pOpt = some iu → primNode iu.1 iu.2 ∈ e.nodes) :
    (∀ iu, pOpt = some iu → primNode iu.1 iu.2 ∈ e.nodes ∧ (ratOf iu.2).isSome = true) ∧
    (ρ (.exp h1))′ = eval₂ (algebraMap ℚ E) x (toPoly Hn) /
      eval₂ (algebraMap ℚ E) x (toPoly Hd) * ρ (.exp h1) ∧
    ρ (.exp h1) ≠ 0 := by
  letI : Differential ℚ := ⟨0⟩
  have hτ := hR.2.1 h1 hh1
  have hPne : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦ P_ne_zero hC x hx q hq
  have hιc : ∀ r : ℚ, (algebraMap ℚ E r)′ = 0 := fun r ↦ by
    rw [eq_ratCast]; exact Differential.deriv_ratCast_L r
  unfold thmHexpDataQ at hd
  split at hd
  · obtain ⟨ND, hND, hd⟩ := Option.bind_eq_some_iff.mp hd
    dsimp at hd
    split_ifs at hd with hchk
    obtain ⟨hpEq, h12⟩ := Prod.mk.inj (Option.some.inj hd)
    obtain ⟨rfl, h23⟩ := Prod.mk.inj h12
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
    obtain rfl := hpEq.symm
    refine ⟨fun _ h0 ↦ (nomatch h0), ?_, hτ.2⟩
    have hv : UE.val x ρ h1 = (0 : ℚ) * (0 : E) +
        eval₂ (algebraMap ℚ E) x (toPoly ND.1) / eval₂ (algebraMap ℚ E) x (toPoly ND.2) := by
      rw [ratOf_val x ρ hPne h1 ND hND]; simp [P, aeval_def]
    have hp0 : (0 : E)′ = eval₂ (algebraMap ℚ E) x (toPoly ([0] : CPoly ℚ)) /
        eval₂ (algebraMap ℚ E) x (toPoly ([1] : CPoly ℚ)) := by simp [CPoly.toPoly]
    have hder := thmHexpChk_sound (fun _ ↦ rfl) (algebraMap ℚ E) hιc x hx 0 ND.1 ND.2 [0] [1]
      _ _ (ratOf_den h1 ND hND) thm_isZero_one hchk hv hp0
    rw [hτ.1, hder]
  · rename_i isA u₀ _
    obtain ⟨ED, -, hd⟩ := Option.bind_eq_some_iff.mp hd
    split_ifs at hd with hpc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpc
    obtain ⟨⟨⟨hpc1, hEn⟩, hEd⟩, hrat⟩ := hpc
    obtain ⟨r, hr, hd⟩ := Option.bind_eq_some_iff.mp hd
    dsimp at hd
    split_ifs at hd with hchk
    obtain ⟨hpEq, h12⟩ := Prod.mk.inj (Option.some.inj hd)
    obtain ⟨rfl, h23⟩ := Prod.mk.inj h12
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
    subst hpEq
    have hm₀ := hpMem (isA, u₀) rfl
    refine ⟨fun iu hiu ↦ by obtain rfl := Option.some.inj hiu; exact ⟨hm₀, hrat⟩, ?_, hτ.2⟩
    have hpd := prim_deriv isA u₀ ED.1 ED.2 hpc1 hC x ρ hx e hR hm₀
    obtain ⟨_, hval⟩ := linNodeR_val x ρ hPne (primNode isA u₀) h1 r hr
    have hn : UE.val x ρ (primNode isA u₀) = ρ (primNode isA u₀) := by cases isA <;> rfl
    rw [hn] at hval
    have hv' : UE.val x ρ h1 = (r.1 : E) * ρ (primNode isA u₀) +
        eval₂ (algebraMap ℚ E) x (toPoly r.2.1) / eval₂ (algebraMap ℚ E) x (toPoly r.2.2) := by
      simpa [P, aeval_def] using hval
    have hp' : (ρ (primNode isA u₀))′ =
        eval₂ (algebraMap ℚ E) x (toPoly ED.1) / eval₂ (algebraMap ℚ E) x (toPoly ED.2) := by
      simpa [P, aeval_def] using hpd
    have hrD : CPoly.isZero r.2.2 = false := by
      rw [Bool.eq_false_iff]; intro hz
      have h0 := (CPoly.isZero_iff _).mp hz
      have : P x r.2.2 = 0 := by unfold P; rw [h0, map_zero]
      exact (linNodeR_val x ρ hPne (primNode isA u₀) h1 r hr).1 this
    have hder := thmHexpChk_sound (fun _ ↦ rfl) (algebraMap ℚ E) hιc x hx r.1 r.2.1 r.2.2
      ED.1 ED.2 _ _ hrD hEd hchk hv' hp'
    rw [hτ.1, hder]
  · cases hd

lemma thmHexpDataK_spec [Fact (Irreducible (toPoly fIae))] (h1 e : UE)
    (pOpt : Option (Bool × UE)) (Hn Hd μ : CPoly (NFC.NF fIae))
    (hd : thmHexpDataK fIae UT.kap h1 = some (pOpt, Hn, Hd, μ))
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (ι : NFC.NF fIae →+* E) (hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap) (hιc : ∀ r, (ι r)′ = 0)
    (hh1 : UE.exp h1 ∈ e.nodes)
    (hpMem : ∀ iu, pOpt = some iu → primNode iu.1 iu.2 ∈ e.nodes) :
    (∀ iu, pOpt = some iu → primNode iu.1 iu.2 ∈ e.nodes ∧ (ratOf iu.2).isSome = true) ∧
    (ρ (.exp h1))′ = eval₂ ι x (toPoly Hn) / eval₂ ι x (toPoly Hd) * ρ (.exp h1) ∧
    ρ (.exp h1) ≠ 0 := by
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  have hτ := hR.2.1 h1 hh1
  unfold thmHexpDataK at hd
  split at hd
  · obtain ⟨ND, hND, hd⟩ := Option.bind_eq_some_iff.mp hd
    dsimp at hd
    split_ifs at hd with hchk
    obtain ⟨hpEq, h12⟩ := Prod.mk.inj (Option.some.inj hd)
    obtain ⟨rfl, h23⟩ := Prod.mk.inj h12
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
    obtain rfl := hpEq.symm
    refine ⟨fun _ h0 ↦ (nomatch h0), ?_, hτ.2⟩
    have hv : UE.val x ρ h1 = ((0 : ℚ) : E) * (0 : E) +
        eval₂ ι x (toPoly ND.1) / eval₂ ι x (toPoly ND.2) := by
      rw [thmRatK_val fIae UT.kap ρ ι hιg hιc x hx h1 ND hND]; simp
    have hp0 : (0 : E)′ = eval₂ ι x (toPoly ([0] : CPoly (NFC.NF fIae))) /
        eval₂ ι x (toPoly ([1] : CPoly (NFC.NF fIae))) := by simp [CPoly.toPoly]
    have hder := thmHexpChk_sound (fun _ ↦ rfl) ι hιc x hx 0 ND.1 ND.2 [0] [1]
      _ _ (thmRatK_den fIae UT.kap h1 ND hND) thm_isZero_one hchk hv hp0
    rw [hτ.1, hder]
  · rename_i isA u₀ _
    obtain ⟨ED, -, hd⟩ := Option.bind_eq_some_iff.mp hd
    split_ifs at hd with hpc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpc
    obtain ⟨⟨⟨hpc1, _⟩, _⟩, hrat⟩ := hpc
    dsimp at hd
    obtain ⟨r, hr, hd⟩ := Option.bind_eq_some_iff.mp hd
    split_ifs at hd with hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨hEdK, hchk⟩ := hchk
    obtain ⟨hpEq, h12⟩ := Prod.mk.inj (Option.some.inj hd)
    obtain ⟨rfl, h23⟩ := Prod.mk.inj h12
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
    subst hpEq
    have hm₀ := hpMem (isA, u₀) rfl
    refine ⟨fun iu hiu ↦ by obtain rfl := Option.some.inj hiu; exact ⟨hm₀, hrat⟩, ?_, hτ.2⟩
    have hpd := prim_deriv isA u₀ ED.1 ED.2 hpc1 hC x ρ hx e hR hm₀
    have hp' : (ρ (primNode isA u₀))′ =
        eval₂ ι x (toPoly (castNF fIae ED.1)) / eval₂ ι x (toPoly (castNF fIae ED.2)) := by
      rw [eval₂_castNF, eval₂_castNF]; exact hpd
    obtain ⟨hrD, hval⟩ := thmLinNodeK_val fIae UT.kap (primNode isA u₀) ρ ι hιg hιc x hx h1 r hr
    have hn : UE.val x ρ (primNode isA u₀) = ρ (primNode isA u₀) := by cases isA <;> rfl
    rw [hn] at hval
    have hder := thmHexpChk_sound (fun _ ↦ rfl) ι hιc x hx r.1 r.2.1 r.2.2
      (castNF fIae ED.1) (castNF fIae ED.2) _ _ hrD hEdK hchk hval hp'
    rw [hτ.1, hder]
  · cases hd

private lemma thm_nodes_allowed_Q (x t₁ t₂ : E) (ρ : UE → E) (n₁ n₂ : UE)
    (ht₁ : ρ n₁ = t₁) (ht₂ : ρ n₂ = t₂) (pOpt : Option (Bool × UE)) {s : UE}
    (hs : s ∈ thmAllowed [n₁, n₂] pOpt) :
    ρ s ∈ adjoin Kc ({x, t₁, t₂, (0 : E)} : Set E) ∨
      ∃ iu, pOpt = some iu ∧ s = primNode iu.1 iu.2 := by
  cases pOpt with
  | none =>
    simp only [thmAllowed, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rw [ht₁]; exact Or.inl (subset_adjoin Kc _ (Or.inr (Or.inl rfl)))
    · rw [ht₂]; exact Or.inl (subset_adjoin Kc _ (Or.inr (Or.inr (Or.inl rfl))))
  | some iu =>
    simp only [thmAllowed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with (rfl | rfl) | rfl
    · rw [ht₁]; exact Or.inl (subset_adjoin Kc _ (Or.inr (Or.inl rfl)))
    · rw [ht₂]; exact Or.inl (subset_adjoin Kc _ (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr ⟨iu, rfl, rfl⟩

private lemma thm_nodes_allowed_K (x t₁ t₂ : E) (ρ : UE → E) (n₁ n₂ : UE)
    (ht₁ : ρ n₁ = t₁) (ht₂ : ρ n₂ = t₂) (pOpt : Option (Bool × UE)) {s : UE}
    (hs : s ∈ thmAllowed [UT.kap, n₁, n₂] pOpt) :
    ρ s ∈ adjoin Kc ({x, t₁, t₂, ρ UT.kap} : Set E) ∨
      ∃ iu, pOpt = some iu ∧ s = primNode iu.1 iu.2 := by
  cases pOpt with
  | none =>
    simp only [thmAllowed, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact Or.inl (subset_adjoin Kc _ (Or.inr (Or.inr (Or.inr rfl))))
    · rw [ht₁]; exact Or.inl (subset_adjoin Kc _ (Or.inr (Or.inl rfl)))
    · rw [ht₂]; exact Or.inl (subset_adjoin Kc _ (Or.inr (Or.inr (Or.inl rfl))))
  | some iu =>
    simp only [thmAllowed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with (rfl | rfl | rfl) | rfl
    · exact Or.inl (subset_adjoin Kc _ (Or.inr (Or.inr (Or.inr rfl))))
    · rw [ht₁]; exact Or.inl (subset_adjoin Kc _ (Or.inr (Or.inl rfl)))
    · rw [ht₂]; exact Or.inl (subset_adjoin Kc _ (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr ⟨iu, rfl, rfl⟩

set_option maxHeartbeats 3200000 in
theorem thmExpHexpQ_ok : UOK (fun e ↦ (expNodes e).findSome? fun n₁ ↦
    (expNodes e).findSome? fun n₂ ↦
      match n₁, n₂ with
      | .exp h1, .exp a2 => if h1 = a2 then none else thmExpHexpQ h1 a2 e
      | _, _ => none) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  obtain ⟨n₁, -, hn₁⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨n₂, -, hn₂⟩ := List.exists_of_findSome?_eq_some hn₁
  cases n₁ <;> try cases hn₂
  cases n₂ <;> try cases hn₂
  rename_i h1 a2
  dsimp only at hn₂
  split_ifs at hn₂ with hneq
  unfold thmExpHexpQ at hn₂
  obtain ⟨⟨pOpt, Hn, Hd, μ⟩, hd, hn₂⟩ := Option.bind_eq_some_iff.mp hn₂
  obtain ⟨p, hp, hn₂⟩ := Option.bind_eq_some_iff.mp hn₂
  split_ifs at hn₂ with hchk
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn₂
  simp only [thmNodesSub, thmNodesHas, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    at hchk
  obtain ⟨⟨hsub, hhas⟩, hcert⟩ := hchk
  have hh1 : UE.exp h1 ∈ e.nodes := hhas _ (by cases pOpt <;> simp [thmReq])
  have ha2 : UE.exp a2 ∈ e.nodes := hhas _ (by cases pOpt <;> simp [thmReq])
  have hpMem : ∀ iu, pOpt = some iu → primNode iu.1 iu.2 ∈ e.nodes := fun iu hiu ↦ by
    subst hiu; exact hhas _ (by simp [thmReq])
  letI : Differential ℚ := ⟨0⟩
  obtain ⟨hpOpt, ht₁, h₁0⟩ := thmHexpDataQ_spec h1 e pOpt Hn Hd μ hd hC x ρ hx hR hh1 hpMem
  have hτ₂ := hR.2.1 a2 ha2
  have hιc : ∀ r : ℚ, (algebraMap ℚ E r)′ = 0 := fun r ↦ by
    rw [eq_ratCast]; exact Differential.deriv_ratCast_L r
  have ht₂ : (ρ (.exp a2))′ =
      eval₂ (algebraMap ℚ E) x (derivative (toPoly p)) * ρ (.exp a2) := by
    rw [hτ₂.1, polyOf_val x ρ a2 p hp]
    unfold P
    rw [aeval_def, deriv_eval₂_const (algebraMap ℚ E) hιc x hx]
  set S : Set E := {x, ρ (.exp h1), ρ (.exp a2), (0 : E)}
  have hxN : x ∈ adjoin Kc S := subset_adjoin Kc S (Or.inl rfl)
  have h1N : ρ (.exp h1) ∈ adjoin Kc S := subset_adjoin Kc S (Or.inr (Or.inl rfl))
  have h2N : ρ (.exp a2) ∈ adjoin Kc S := subset_adjoin Kc S (Or.inr (Or.inr (Or.inl rfl)))
  have hιN : ∀ r : ℚ, algebraMap ℚ E r ∈ adjoin Kc S := fun r ↦ by
    rw [eq_ratCast]; exact thm_rat_mem (adjoin Kc S) r
  have ht₁N : (ρ (.exp h1))′ ∈ adjoin Kc S := by
    rw [ht₁]
    exact mul_mem (div_mem (thm_eval₂_mem _ _ hιN hxN _) (thm_eval₂_mem _ _ hιN hxN _)) h1N
  have ht₂N : (ρ (.exp a2))′ ∈ adjoin Kc S := by
    rw [ht₂]; exact mul_mem (thm_eval₂_mem _ _ hιN hxN _) h2N
  obtain ⟨N, hNc, ιN, xN, t₁N, t₂N, hιNd, hxNd, h1Nd, h2Nd, hιNc, hxN', hgenN, hhei⟩ :=
    thm_subfield_hei hC x ρ hx e hR hG (algebraMap ℚ E) hιc (ρ (.exp h1)) (ρ (.exp a2)) 0
      (map_zero _) hιN ht₁N ht₂N (zero_mem _)
      (subset_adjoin Kc _ (Or.inr ⟨_, hh1, rfl⟩))
      (subset_adjoin Kc _ (Or.inr ⟨_, ha2, rfl⟩))
      pOpt hpOpt (fun s hs ↦ thm_nodes_allowed_Q x _ _ ρ _ _ rfl rfl pOpt (hsub s hs))
      (fun _ ↦ (0 : ℚ)) t
  letI : Differential N := differentialOfDerivClosed hNc
  have hev : ∀ P : ℚ[X], ((eval₂ ιN xN P : N) : E) = eval₂ (algebraMap ℚ E) x P := fun P ↦ by
    have h := Polynomial.hom_eval₂ P ιN (algebraMap N E) xN
    have hcomp : (algebraMap N E).comp ιN = algebraMap ℚ E := RingHom.ext hιNd
    rw [hcomp] at h; rw [← hxNd]; exact h
  have key := Tower.decide3_expHexp_nat (R := ℚ) (L := N) (fun _ ↦ rfl) Hn Hd μ p hcert
    ιN xN t₁N t₂N hιNc hxN'
    (Subtype.ext (by
      show ((t₁N : N) : E)′ = ((eval₂ ιN xN (toPoly Hn) : N) : E) /
        ((eval₂ ιN xN (toPoly Hd) : N) : E) * ((t₁N : N) : E)
      rw [hev, hev, h1Nd]; exact ht₁))
    (Subtype.ext (by
      show ((t₂N : N) : E)′ = ((eval₂ ιN xN (derivative (toPoly p)) : N) : E) * ((t₂N : N) : E)
      rw [hev, h2Nd]; exact ht₂))
    (fun h0 ↦ h₁0 (by rw [← h1Nd, h0]; rfl))
    (fun h0 ↦ hτ₂.2 (by rw [← h2Nd, h0]; rfl))
    hgenN (fun _ ↦ 0) t
  have hv : t.ev (Tower.envEE (algebraMap ℚ E) x (ρ (.exp h1)) (ρ (.exp a2)) fun _ ↦ 0) =
      UE.val x ρ e := toMEnn_val x ρ _ _ _ rfl rfl rfl e t ht
  rw [hv] at hhei
  exact (hhei.trans key).symm

set_option maxHeartbeats 3200000 in
theorem thmExpArgHexpQ_ok : UOK (fun e ↦ (expNodes e).findSome? fun n₁ ↦
    (expNodes e).findSome? fun n₂ ↦
      match n₁, n₂ with
      | .exp h1, .exp v2 => if h1 = v2 then none else thmExpArgHexpQ h1 v2 e
      | _, _ => none) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  obtain ⟨n₁, -, hn₁⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨n₂, -, hn₂⟩ := List.exists_of_findSome?_eq_some hn₁
  cases n₁ <;> try cases hn₂
  cases n₂ <;> try cases hn₂
  rename_i h1 v2
  dsimp only at hn₂
  split_ifs at hn₂ with hneq
  unfold thmExpArgHexpQ at hn₂
  obtain ⟨⟨pOpt, Hn, Hd, μ⟩, hd, hn₂⟩ := Option.bind_eq_some_iff.mp hn₂
  obtain ⟨tA, htA, hn₂⟩ := Option.bind_eq_some_iff.mp hn₂
  obtain ⟨a, ha, hn₂⟩ := Option.bind_eq_some_iff.mp hn₂
  split_ifs at hn₂ with hchk
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn₂
  simp only [thmNodesSub, thmNodesHas, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    at hchk
  obtain ⟨⟨hsub, hhas⟩, hcert⟩ := hchk
  have hh1 : UE.exp h1 ∈ e.nodes := hhas _ (by cases pOpt <;> simp [thmReq])
  have hv2 : UE.exp v2 ∈ e.nodes := hhas _ (by cases pOpt <;> simp [thmReq])
  have hpMem : ∀ iu, pOpt = some iu → primNode iu.1 iu.2 ∈ e.nodes := fun iu hiu ↦ by
    subst hiu; exact hhas _ (by simp [thmReq])
  letI : Differential ℚ := ⟨0⟩
  obtain ⟨hpOpt, ht₁, h₁0⟩ := thmHexpDataQ_spec h1 e pOpt Hn Hd μ hd hC x ρ hx hR hh1 hpMem
  have hτ₂ := hR.2.1 v2 hv2
  have hιc : ∀ r : ℚ, (algebraMap ℚ E r)′ = 0 := fun r ↦ by
    rw [eq_ratCast]; exact Differential.deriv_ratCast_L r
  have hvv : tA.ev (Tower.envA (algebraMap ℚ E) x (ρ (.exp h1)) fun _ ↦ 0) = UE.val x ρ v2 :=
    toMEnn_val x ρ _ _ _ rfl rfl rfl v2 tA htA
  have ht₂ : (ρ (.exp v2))′ =
      (tA.ev (Tower.envA (algebraMap ℚ E) x (ρ (.exp h1)) fun _ ↦ 0))′ * ρ (.exp v2) := by
    rw [hvv]; exact hτ₂.1
  set S : Set E := {x, ρ (.exp h1), ρ (.exp v2), (0 : E)}
  have hxN : x ∈ adjoin Kc S := subset_adjoin Kc S (Or.inl rfl)
  have h1N : ρ (.exp h1) ∈ adjoin Kc S := subset_adjoin Kc S (Or.inr (Or.inl rfl))
  have h2N : ρ (.exp v2) ∈ adjoin Kc S := subset_adjoin Kc S (Or.inr (Or.inr (Or.inl rfl)))
  have hιN : ∀ r : ℚ, algebraMap ℚ E r ∈ adjoin Kc S := fun r ↦ by
    rw [eq_ratCast]; exact thm_rat_mem (adjoin Kc S) r
  have ht₁N : (ρ (.exp h1))′ ∈ adjoin Kc S := by
    rw [ht₁]
    exact mul_mem (div_mem (thm_eval₂_mem _ _ hιN hxN _) (thm_eval₂_mem _ _ hιN hxN _)) h1N
  have henvA : ∀ i, Tower.envA (algebraMap ℚ E) x (ρ (.exp h1)) (fun _ ↦ 0) i ∈ adjoin Kc S ∧
      (Tower.envA (algebraMap ℚ E) x (ρ (.exp h1)) (fun _ ↦ 0) i)′ ∈ adjoin Kc S := by
    intro i
    match i with
    | 0 => exact ⟨hxN, by rw [Tower.envA, hx]; exact one_mem _⟩
    | 1 => exact ⟨h1N, ht₁N⟩
    | 2 => exact ⟨h1N, ht₁N⟩
    | _ + 3 => exact ⟨by simp [Tower.envA], by simp [Tower.envA]⟩
  have ht₂N : (ρ (.exp v2))′ ∈ adjoin Kc S := by
    rw [ht₂]; exact mul_mem (thm_me_ev_mem_deriv _ _ henvA tA).2 h2N
  obtain ⟨N, hNc, ιN, xN, t₁N, t₂N, hιNd, hxNd, h1Nd, h2Nd, hιNc, hxN', hgenN, hhei⟩ :=
    thm_subfield_hei hC x ρ hx e hR hG (algebraMap ℚ E) hιc (ρ (.exp h1)) (ρ (.exp v2)) 0
      (map_zero _) hιN ht₁N ht₂N (zero_mem _)
      (subset_adjoin Kc _ (Or.inr ⟨_, hh1, rfl⟩))
      (subset_adjoin Kc _ (Or.inr ⟨_, hv2, rfl⟩))
      pOpt hpOpt (fun s hs ↦ thm_nodes_allowed_Q x _ _ ρ _ _ rfl rfl pOpt (hsub s hs))
      (fun _ ↦ (0 : ℚ)) t
  letI : Differential N := differentialOfDerivClosed hNc
  have hev : ∀ P : ℚ[X], ((eval₂ ιN xN P : N) : E) = eval₂ (algebraMap ℚ E) x P := fun P ↦ by
    have h := Polynomial.hom_eval₂ P ιN (algebraMap N E) xN
    have hcomp : (algebraMap N E).comp ιN = algebraMap ℚ E := RingHom.ext hιNd
    rw [hcomp] at h; rw [← hxNd]; exact h
  have hevA : ((tA.ev (Tower.envA ιN xN t₁N fun _ ↦ 0) : N) : E) =
      tA.ev (Tower.envA (algebraMap ℚ E) x (ρ (.exp h1)) fun _ ↦ 0) := by
    have h := ME.map_ev (algebraMap N E) (Tower.envA ιN xN t₁N fun _ ↦ 0) tA
    have henv : (fun i ↦ algebraMap N E (Tower.envA ιN xN t₁N (fun _ ↦ 0) i)) =
        Tower.envA (algebraMap ℚ E) x (ρ (.exp h1)) (fun _ ↦ 0) := by
      funext i
      match i with
      | 0 => exact hxNd
      | 1 => exact h1Nd
      | 2 => exact h1Nd
      | n + 3 => exact hιNd _
    rw [henv] at h; exact h
  have key := Tower.decide3_expArgHexp_code (R := ℚ) (L := N) (fun _ ↦ rfl) Hn Hd μ _ tA a ha hcert
    ιN xN t₁N t₂N hιNc hxN'
    (Subtype.ext (by
      show ((t₁N : N) : E)′ = ((eval₂ ιN xN (toPoly Hn) : N) : E) /
        ((eval₂ ιN xN (toPoly Hd) : N) : E) * ((t₁N : N) : E)
      rw [hev, hev, h1Nd]; exact ht₁))
    (fun h0 ↦ h₁0 (by rw [← h1Nd, h0]; rfl))
    (Subtype.ext (by
      show ((t₂N : N) : E)′ =
        (((tA.ev (Tower.envA ιN xN t₁N fun _ ↦ 0) : N) : E))′ * ((t₂N : N) : E)
      rw [hevA, h2Nd]; exact ht₂))
    (fun h0 ↦ hτ₂.2 (by rw [← h2Nd, h0]; rfl))
    hgenN t
  have hv : t.ev (Tower.envEE (algebraMap ℚ E) x (ρ (.exp h1)) (ρ (.exp v2)) fun _ ↦ 0) =
      UE.val x ρ e := toMEnn_val x ρ _ _ _ rfl rfl rfl e t ht
  rw [hv] at hhei
  exact (hhei.trans key).symm

set_option maxHeartbeats 3200000 in
theorem thmExpHexpK_ok : UOK (fun e ↦ (expNodes e).findSome? fun n₁ ↦
    (expNodes e).findSome? fun n₂ ↦
      match n₁, n₂ with
      | .exp h1, .exp a2 => if h1 = a2 then none else thmExpHexpK h1 a2 e
      | _, _ => none) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  obtain ⟨n₁, -, hn₁⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨n₂, -, hn₂⟩ := List.exists_of_findSome?_eq_some hn₁
  cases n₁ <;> try cases hn₂
  cases n₂ <;> try cases hn₂
  rename_i h1 a2
  dsimp only at hn₂
  split_ifs at hn₂ with hneq
  unfold thmExpHexpK at hn₂
  split_ifs at hn₂ with hf
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨⟨pOpt, Hn, Hd, μ⟩, hd, hn₂⟩ := Option.bind_eq_some_iff.mp hn₂
  obtain ⟨p, hp, hn₂⟩ := Option.bind_eq_some_iff.mp hn₂
  split_ifs at hn₂ with hchk
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn₂
  simp only [thmNodesSub, thmNodesHas, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    at hchk
  obtain ⟨⟨hsub, hhas⟩, hcert⟩ := hchk
  have hkap : UT.kap ∈ e.nodes := hhas _ (by cases pOpt <;> simp [thmReq])
  have hh1 : UE.exp h1 ∈ e.nodes := hhas _ (by cases pOpt <;> simp [thmReq])
  have ha2 : UE.exp a2 ∈ e.nodes := hhas _ (by cases pOpt <;> simp [thmReq])
  have hpMem : ∀ iu, pOpt = some iu → primNode iu.1 iu.2 ∈ e.nodes := fun iu hiu ↦ by
    subst hiu; exact hhas _ (by simp [thmReq])
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hkap
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]; push_cast at hκn; linear_combination hκn
  set ι : NFC.NF fIae →+* E := nfHom fIae (ρ UT.kap) hroot
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := nfHom_deriv fIae _ hroot hκ'
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  obtain ⟨hpOpt, ht₁, h₁0⟩ :=
    thmHexpDataK_spec h1 e pOpt Hn Hd μ hd hC x ρ hx hR ι hιg hιc hh1 hpMem
  have hτ₂ := hR.2.1 a2 ha2
  have ht₂ : (ρ (.exp a2))′ = eval₂ ι x (derivative (toPoly p)) * ρ (.exp a2) := by
    rw [hτ₂.1, polyK_val x ρ fIae UT.kap ι hιg a2 p hp, deriv_eval₂_const ι hιc x hx]
  set S : Set E := {x, ρ (.exp h1), ρ (.exp a2), ρ UT.kap}
  have hxN : x ∈ adjoin Kc S := subset_adjoin Kc S (Or.inl rfl)
  have h1N : ρ (.exp h1) ∈ adjoin Kc S := subset_adjoin Kc S (Or.inr (Or.inl rfl))
  have h2N : ρ (.exp a2) ∈ adjoin Kc S := subset_adjoin Kc S (Or.inr (Or.inr (Or.inl rfl)))
  have hιN : ∀ r, ι r ∈ adjoin Kc S := fun r ↦ by
    obtain ⟨k, hk⟩ := hconst _ (hιc r)
    rw [← hk]; exact (adjoin Kc S).algebraMap_mem k
  have ht₁N : (ρ (.exp h1))′ ∈ adjoin Kc S := by
    rw [ht₁]
    exact mul_mem (div_mem (thm_eval₂_mem _ _ hιN hxN _) (thm_eval₂_mem _ _ hιN hxN _)) h1N
  have ht₂N : (ρ (.exp a2))′ ∈ adjoin Kc S := by
    rw [ht₂]; exact mul_mem (thm_eval₂_mem _ _ hιN hxN _) h2N
  obtain ⟨N, hNc, ιN, xN, t₁N, t₂N, hιNd, hxNd, h1Nd, h2Nd, hιNc, hxN', hgenN, hhei⟩ :=
    thm_subfield_hei hC x ρ hx e hR hG ι hιc (ρ (.exp h1)) (ρ (.exp a2)) (ρ UT.kap) hκ'
      hιN ht₁N ht₂N
      (subset_adjoin Kc _ (Or.inr ⟨_, hkap, rfl⟩))
      (subset_adjoin Kc _ (Or.inr ⟨_, hh1, rfl⟩))
      (subset_adjoin Kc _ (Or.inr ⟨_, ha2, rfl⟩))
      pOpt hpOpt (fun s hs ↦ thm_nodes_allowed_K x _ _ ρ _ _ rfl rfl pOpt (hsub s hs))
      (fun _ ↦ NFC.mk fIae [0, 1]) t
  letI : Differential N := differentialOfDerivClosed hNc
  have hev : ∀ P : (NFC.NF fIae)[X], ((eval₂ ιN xN P : N) : E) = eval₂ ι x P := fun P ↦ by
    have h := Polynomial.hom_eval₂ P ιN (algebraMap N E) xN
    have hcomp : (algebraMap N E).comp ιN = ι := RingHom.ext hιNd
    rw [hcomp] at h; rw [← hxNd]; exact h
  have key := Tower.decide3_expHexp_nat (R := NFC.NF fIae) (L := N) (fun _ ↦ rfl) Hn Hd μ p hcert
    ιN xN t₁N t₂N hιNc hxN'
    (Subtype.ext (by
      show ((t₁N : N) : E)′ = ((eval₂ ιN xN (toPoly Hn) : N) : E) /
        ((eval₂ ιN xN (toPoly Hd) : N) : E) * ((t₁N : N) : E)
      rw [hev, hev, h1Nd]; exact ht₁))
    (Subtype.ext (by
      show ((t₂N : N) : E)′ = ((eval₂ ιN xN (derivative (toPoly p)) : N) : E) * ((t₂N : N) : E)
      rw [hev, h2Nd]; exact ht₂))
    (fun h0 ↦ h₁0 (by rw [← h1Nd, h0]; rfl))
    (fun h0 ↦ hτ₂.2 (by rw [← h2Nd, h0]; rfl))
    hgenN (fun _ ↦ NFC.mk fIae [0, 1]) t
  have hv : t.ev (Tower.envEE ι x (ρ (.exp h1)) (ρ (.exp a2)) fun _ ↦ NFC.mk fIae [0, 1]) =
      UE.val x ρ e := toMEkp_val x ρ UT.kap _ _ _ rfl rfl rfl hιg e t ht
  rw [hv] at hhei
  exact (hhei.trans key).symm

set_option maxHeartbeats 3200000 in
theorem thmExpArgHexpK_ok : UOK (fun e ↦ (expNodes e).findSome? fun n₁ ↦
    (expNodes e).findSome? fun n₂ ↦
      match n₁, n₂ with
      | .exp h1, .exp v2 => if h1 = v2 then none else thmExpArgHexpK h1 v2 e
      | _, _ => none) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  obtain ⟨n₁, -, hn₁⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨n₂, -, hn₂⟩ := List.exists_of_findSome?_eq_some hn₁
  cases n₁ <;> try cases hn₂
  cases n₂ <;> try cases hn₂
  rename_i h1 v2
  dsimp only at hn₂
  split_ifs at hn₂ with hneq
  unfold thmExpArgHexpK at hn₂
  split_ifs at hn₂ with hf
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨⟨pOpt, Hn, Hd, μ⟩, hd, hn₂⟩ := Option.bind_eq_some_iff.mp hn₂
  obtain ⟨tA, htA, hn₂⟩ := Option.bind_eq_some_iff.mp hn₂
  obtain ⟨a, ha, hn₂⟩ := Option.bind_eq_some_iff.mp hn₂
  split_ifs at hn₂ with hchk
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn₂
  simp only [thmNodesSub, thmNodesHas, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    at hchk
  obtain ⟨⟨hsub, hhas⟩, hcert⟩ := hchk
  have hkap : UT.kap ∈ e.nodes := hhas _ (by cases pOpt <;> simp [thmReq])
  have hh1 : UE.exp h1 ∈ e.nodes := hhas _ (by cases pOpt <;> simp [thmReq])
  have hv2 : UE.exp v2 ∈ e.nodes := hhas _ (by cases pOpt <;> simp [thmReq])
  have hpMem : ∀ iu, pOpt = some iu → primNode iu.1 iu.2 ∈ e.nodes := fun iu hiu ↦ by
    subst hiu; exact hhas _ (by simp [thmReq])
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hkap
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]; push_cast at hκn; linear_combination hκn
  set ι : NFC.NF fIae →+* E := nfHom fIae (ρ UT.kap) hroot
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := nfHom_deriv fIae _ hroot hκ'
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  obtain ⟨hpOpt, ht₁, h₁0⟩ :=
    thmHexpDataK_spec h1 e pOpt Hn Hd μ hd hC x ρ hx hR ι hιg hιc hh1 hpMem
  have hτ₂ := hR.2.1 v2 hv2
  have hvv : tA.ev (Tower.envA ι x (ρ (.exp h1)) fun _ ↦ NFC.mk fIae [0, 1]) = UE.val x ρ v2 :=
    toMEkp_val x ρ UT.kap (.exp h1) (.exp h1) _ rfl rfl rfl hιg v2 tA htA
  have ht₂ : (ρ (.exp v2))′ =
      (tA.ev (Tower.envA ι x (ρ (.exp h1)) fun _ ↦ NFC.mk fIae [0, 1]))′ * ρ (.exp v2) := by
    rw [hvv]; exact hτ₂.1
  set S : Set E := {x, ρ (.exp h1), ρ (.exp v2), ρ UT.kap}
  have hxN : x ∈ adjoin Kc S := subset_adjoin Kc S (Or.inl rfl)
  have h1N : ρ (.exp h1) ∈ adjoin Kc S := subset_adjoin Kc S (Or.inr (Or.inl rfl))
  have h2N : ρ (.exp v2) ∈ adjoin Kc S := subset_adjoin Kc S (Or.inr (Or.inr (Or.inl rfl)))
  have hιN : ∀ r, ι r ∈ adjoin Kc S := fun r ↦ by
    obtain ⟨k, hk⟩ := hconst _ (hιc r)
    rw [← hk]; exact (adjoin Kc S).algebraMap_mem k
  have ht₁N : (ρ (.exp h1))′ ∈ adjoin Kc S := by
    rw [ht₁]
    exact mul_mem (div_mem (thm_eval₂_mem _ _ hιN hxN _) (thm_eval₂_mem _ _ hιN hxN _)) h1N
  have henvA : ∀ i, Tower.envA ι x (ρ (.exp h1)) (fun _ ↦ NFC.mk fIae [0, 1]) i ∈ adjoin Kc S ∧
      (Tower.envA ι x (ρ (.exp h1)) (fun _ ↦ NFC.mk fIae [0, 1]) i)′ ∈ adjoin Kc S := by
    intro i
    match i with
    | 0 => exact ⟨hxN, by rw [Tower.envA, hx]; exact one_mem _⟩
    | 1 => exact ⟨h1N, ht₁N⟩
    | 2 => exact ⟨h1N, ht₁N⟩
    | _ + 3 => exact ⟨hιN _, by rw [Tower.envA, hιc]; exact zero_mem _⟩
  have ht₂N : (ρ (.exp v2))′ ∈ adjoin Kc S := by
    rw [ht₂]; exact mul_mem (thm_me_ev_mem_deriv _ _ henvA tA).2 h2N
  obtain ⟨N, hNc, ιN, xN, t₁N, t₂N, hιNd, hxNd, h1Nd, h2Nd, hιNc, hxN', hgenN, hhei⟩ :=
    thm_subfield_hei hC x ρ hx e hR hG ι hιc (ρ (.exp h1)) (ρ (.exp v2)) (ρ UT.kap) hκ'
      hιN ht₁N ht₂N
      (subset_adjoin Kc _ (Or.inr ⟨_, hkap, rfl⟩))
      (subset_adjoin Kc _ (Or.inr ⟨_, hh1, rfl⟩))
      (subset_adjoin Kc _ (Or.inr ⟨_, hv2, rfl⟩))
      pOpt hpOpt (fun s hs ↦ thm_nodes_allowed_K x _ _ ρ _ _ rfl rfl pOpt (hsub s hs))
      (fun _ ↦ NFC.mk fIae [0, 1]) t
  letI : Differential N := differentialOfDerivClosed hNc
  have hev : ∀ P : (NFC.NF fIae)[X], ((eval₂ ιN xN P : N) : E) = eval₂ ι x P := fun P ↦ by
    have h := Polynomial.hom_eval₂ P ιN (algebraMap N E) xN
    have hcomp : (algebraMap N E).comp ιN = ι := RingHom.ext hιNd
    rw [hcomp] at h; rw [← hxNd]; exact h
  have hevA : ((tA.ev (Tower.envA ιN xN t₁N fun _ ↦ NFC.mk fIae [0, 1]) : N) : E) =
      tA.ev (Tower.envA ι x (ρ (.exp h1)) fun _ ↦ NFC.mk fIae [0, 1]) := by
    have h := ME.map_ev (algebraMap N E) (Tower.envA ιN xN t₁N fun _ ↦ NFC.mk fIae [0, 1]) tA
    have henv : (fun i ↦ algebraMap N E (Tower.envA ιN xN t₁N (fun _ ↦ NFC.mk fIae [0, 1]) i)) =
        Tower.envA ι x (ρ (.exp h1)) (fun _ ↦ NFC.mk fIae [0, 1]) := by
      funext i
      match i with
      | 0 => exact hxNd
      | 1 => exact h1Nd
      | 2 => exact h1Nd
      | n + 3 => exact hιNd _
    rw [henv] at h; exact h
  have key := Tower.decide3_expArgHexp_code (R := NFC.NF fIae) (L := N) (fun _ ↦ rfl) Hn Hd μ _
    tA a ha hcert ιN xN t₁N t₂N hιNc hxN'
    (Subtype.ext (by
      show ((t₁N : N) : E)′ = ((eval₂ ιN xN (toPoly Hn) : N) : E) /
        ((eval₂ ιN xN (toPoly Hd) : N) : E) * ((t₁N : N) : E)
      rw [hev, hev, h1Nd]; exact ht₁))
    (fun h0 ↦ h₁0 (by rw [← h1Nd, h0]; rfl))
    (Subtype.ext (by
      show ((t₂N : N) : E)′ =
        (((tA.ev (Tower.envA ιN xN t₁N fun _ ↦ NFC.mk fIae [0, 1]) : N) : E))′ * ((t₂N : N) : E)
      rw [hevA, h2Nd]; exact ht₂))
    (fun h0 ↦ hτ₂.2 (by rw [← h2Nd, h0]; rfl))
    hgenN t
  have hv : t.ev (Tower.envEE ι x (ρ (.exp h1)) (ρ (.exp v2)) fun _ ↦ NFC.mk fIae [0, 1]) =
      UE.val x ρ e := toMEkp_val x ρ UT.kap _ _ _ rfl rfl rfl hιg e t ht
  rw [hv] at hhei
  exact (hhei.trans key).symm

set_option maxHeartbeats 3200000 in
theorem thmHexpPrimK_ok : UOK (fun e ↦ (primNodes e).findSome? fun ⟨isA, u1⟩ ↦
    (expNodes e).findSome? fun n₂ ↦
      match n₂ with
      | .exp h2 => thmHexpPrimK isA u1 h2 e
      | _ => none) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  obtain ⟨⟨isA, u1⟩, -, hu1⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨n₂, -, hn₂⟩ := List.exists_of_findSome?_eq_some hu1
  cases n₂ <;> try cases hn₂
  rename_i h2
  dsimp only at hn₂
  unfold thmHexpPrimK at hn₂
  split_ifs at hn₂ with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨ED, -, hn₂⟩ := Option.bind_eq_some_iff.mp hn₂
  split_ifs at hn₂ with hpc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpc
  obtain ⟨⟨hpc1, hEn⟩, hEd⟩ := hpc
  dsimp at hn₂
  obtain ⟨r, hr, hn₂⟩ := Option.bind_eq_some_iff.mp hn₂
  split_ifs at hn₂ with hchk
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn₂
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨hEdK, hcross⟩, hcert⟩ := hchk
  have hkap : UT.kap ∈ e.nodes := hmem UT.kap List.mem_cons_self
  have hm₁ : primNode isA u1 ∈ e.nodes := hmem _ (by simp)
  have hm₂ : UE.exp h2 ∈ e.nodes := hmem _ (by simp)
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hkap
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]; push_cast at hκn; linear_combination hκn
  set ι : NFC.NF fIae →+* E := nfHom fIae (ρ UT.kap) hroot
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := nfHom_deriv fIae _ hroot hκ'
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  have hpd := prim_deriv isA u1 ED.1 ED.2 hpc1 hC x ρ hx e hR hm₁
  have ht₁ : (ρ (primNode isA u1))′ =
      eval₂ ι x (toPoly (castNF fIae ED.1)) / eval₂ ι x (toPoly (castNF fIae ED.2)) := by
    rw [eval₂_castNF, eval₂_castNF]; exact hpd
  have h₁ne : ρ (primNode isA u1) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hpd
    exact (div_ne_zero (P_ne_zero hC x hx _ hEn) (P_ne_zero hC x hx _ hEd)) hpd.symm
  obtain ⟨hrD, hval⟩ := thmLinNodeK_val fIae UT.kap (primNode isA u1) ρ ι hιg hιc x hx h2 r hr
  have hn : UE.val x ρ (primNode isA u1) = ρ (primNode isA u1) := by cases isA <;> rfl
  rw [hn] at hval
  have hτ₂ := hR.2.1 h2 hm₂
  have hder := thmHexpChk_sound (fun _ ↦ rfl) ι hιc x hx r.1 r.2.1 r.2.2
    (castNF fIae ED.1) (castNF fIae ED.2) _ _ hrD hEdK hcross hval ht₁
  have ht₂ := hτ₂.1.trans (congrArg (· * ρ (.exp h2)) hder)
  have gen : ∀ z : E, z ∈ Subfield.closure
      (({x, ρ (primNode isA u1), ρ (.exp h2)} : Set E) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | hwx | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      change (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · rw [hwx]; exact Subfield.subset_closure (Or.inl (Set.mem_insert _ _))
    · rcases List.mem_cons.mp (hsub s hs) with rfl | h2'
      · exact Subfield.subset_closure (Or.inr hκ')
      · rcases List.mem_cons.mp h2' with rfl | h3'
        · exact Subfield.subset_closure (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        · rw [List.mem_singleton.mp h3']
          exact Subfield.subset_closure
            (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  have key := Tower.decide3_hexpPrim_spec (R := NFC.NF fIae) (L := E) (fun _ ↦ rfl)
    (castNF fIae ED.1) (castNF fIae ED.2) _ _ _ _ hcert ι x (ρ (primNode isA u1)) (ρ (.exp h2))
    hιc hx ht₁ ht₂ h₁ne hτ₂.2 gen (fun _ ↦ NFC.mk fIae [0, 1]) t
  rw [toMEkp_val x ρ UT.kap _ _ _ rfl rfl rfl hιg e t ht] at key
  exact key.symm

end Proofs

/-- Direct height-three hyperexponential tower dispatch (`expHexp`, `expArgHexp`, `hexpPrim`)
over `ℚ` and `ℚ(i)`. -/
def thmBaseDecide (e : UE) : Option Bool :=
  let d1 := (expNodes e).findSome? fun n₁ ↦ (expNodes e).findSome? fun n₂ ↦
    match n₁, n₂ with
    | .exp h1, .exp a2 => if h1 = a2 then none else thmExpHexpQ h1 a2 e
    | _, _ => none
  let d2 := (expNodes e).findSome? fun n₁ ↦ (expNodes e).findSome? fun n₂ ↦
    match n₁, n₂ with
    | .exp h1, .exp v2 => if h1 = v2 then none else thmExpArgHexpQ h1 v2 e
    | _, _ => none
  let d3 := (expNodes e).findSome? fun n₁ ↦ (expNodes e).findSome? fun n₂ ↦
    match n₁, n₂ with
    | .exp h1, .exp a2 => if h1 = a2 then none else thmExpHexpK h1 a2 e
    | _, _ => none
  let d4 := (expNodes e).findSome? fun n₁ ↦ (expNodes e).findSome? fun n₂ ↦
    match n₁, n₂ with
    | .exp h1, .exp v2 => if h1 = v2 then none else thmExpArgHexpK h1 v2 e
    | _, _ => none
  let d5 := (primNodes e).findSome? fun ⟨isA, u1⟩ ↦ (expNodes e).findSome? fun n₂ ↦
    match n₂ with
    | .exp h2 => thmHexpPrimK isA u1 h2 e
    | _ => none
  (((d1.orElse fun _ ↦ d2).orElse fun _ ↦ d3).orElse fun _ ↦ d4).orElse fun _ ↦ d5

theorem thmBaseDecide_ok : UOK thmBaseDecide :=
  (((thmExpHexpQ_ok.orElse thmExpArgHexpQ_ok).orElse thmExpHexpK_ok).orElse
    thmExpArgHexpK_ok).orElse thmHexpPrimK_ok

/-- **Combined `UOK` decider for unbridged `Tower3Spec` hyperexponential shapes**, directly and
after `u = log x` (`exp(atan(log x))`), `v = exp x`, or affine shifts (`twrRead`). -/
def uDecideHexpMore (e : UE) : Option Bool :=
  (thmBaseDecide e).orElse fun _ ↦ twrRead thmBaseDecide e

theorem uDecideHexpMore_ok : UOK uDecideHexpMore :=
  thmBaseDecide_ok.orElse (twrRead_ok _ thmBaseDecide_ok)

/-- **Single-argument trigonometric reading (`runTrigG`)** over `uDecideHexpMore` (`cos x exp(atan x)`,
`cos(exp(atan x))`, `log x cos(1/x)`, `atan x sin(1/x)`). -/
def tDecideHexpMoreG (b : UE) (e : UT) : Option Bool :=
  runTrigG uDecideHexpMore b e

theorem tDecideHexpMoreG_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (b : UE) (e : UT) (ans : Bool) (h : tDecideHexpMoreG b e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigG_spec uDecideHexpMore uDecideHexpMore_ok b e ans h hC x ρ S C hx hR hS hCd hSC hG

/-- **Multi-argument trigonometric reading (`runTrigN`)** over `uDecideHexpMore` (`TOK`). -/
def tDecideHexpMoreN (bs : List UE) (e : UTN) : Option Bool :=
  runTrigN uDecideHexpMore bs e

theorem tDecideHexpMoreN_tok : TOK tDecideHexpMoreN :=
  fun bs e ans h _Kc _E _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    runTrigN_spec uDecideHexpMore uDecideHexpMore_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

/-- `tDecideHexpMoreN` after dependent-node normalization (`RealizesF`). -/
def tDecideHexpMoreND (bs : List UE) (e : UTN) : Option Bool :=
  trigDep tDecideHexpMoreN bs e

theorem tDecideHexpMoreND_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (bs : List UE) (e : UTN) (ans : Bool) (h : tDecideHexpMoreND bs e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hRF : RealizesF x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  trigDep_spec _ tDecideHexpMoreN_tok bs e ans h hC x ρ S C hx hRF hS hCd hSC hG

end Uni
