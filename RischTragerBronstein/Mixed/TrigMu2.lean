import RischTragerBronstein.Mixed.TrigNestMu
import RischTragerBronstein.Mixed.RatFuncCFast

/-!
# Two independent transcendental constants `μ₁ = exp(i h₁)`, `μ₂ = exp(i h₂)` (a144)

`exp(sin(x + 1)) cos(x + √2)`, `tan(x + 1) tan(x + √2)`, `sin(x + 1) cos(x + √2)/(2 + cos x)`: the
offsets `1`, `√2` of the linear arguments are linearly independent over `ℚ`, so the arguments are
`k β x + n₁ h₁ + n₂ h₂` with integers `k`, `n₁`, `n₂`, read with
`exp(i(k β x + n₁ h₁ + n₂ h₂)) = μ₁^{n₁} μ₂^{n₂} τᵏ`, `τ = exp(i β x)`, `μⱼ = exp(i hⱼ)` (the
constant nodes `US.mu 1`, `US.mu 2`; `Realizes` asks of them only `μⱼ′ = 0`, `μⱼ ≠ 0`). When
`μ₁` is transcendental over `ℚ` and `μ₂` over `ℚ(μ₁)` (`MuIndep`: `μ₁`, `μ₂` algebraically
independent; for `hⱼ` algebraic and linearly independent over `ℚ` this is the theorem of
Lindemann–Weierstrass, a hypothesis here and not an axiom), `ℚ(i)(μ₁)(μ₂)` embeds in the constants
(`sh_embed2`) and a136's deciders run over the computable field
`RFC.RatFuncC (RFC.RatFuncC (NFC.NF (k² + 1)))`:

* `sh2E` (`sh2E_spec`): one exponential, `Tower.decideExp` over `ℚ(i)(μ₁, μ₂)`;
* `tm2For1`, `tm2For2` (`tm2For1_spec`, `tm2For2_spec`): the nested readings of `TrigNestMu`;
* **`tm2Decide_ok : UOKS2 η₁ η₂ (tm2Decide η₁ η₂)`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- `ℚ(i)(μ₁)(μ₂)`. -/
abbrev R2 [Fact (Irreducible (toPoly fI))] : Type :=
  RFC.RatFuncC (RFC.RatFuncC (NFC.NF fI))

/-- **The named hypothesis**: `μ₁` transcendental over `ℚ`, `μ₂` transcendental over `ℚ(μ₁)` —
`μ₁`, `μ₂` algebraically independent over `ℚ` (true of `exp(i h₁)`, `exp(i h₂)` for algebraic
`h₁`, `h₂` linearly independent over `ℚ`, by the Lindemann–Weierstrass theorem). -/
def MuIndep {F : Type*} [Field F] [CharZero F] (μ₁ μ₂ : F) : Prop :=
  Transcendental ℚ μ₁ ∧ Transcendental ℚ⟮μ₁⟯ μ₂

/-- A decision function correct on every realization in which `μ₁ = exp(i η₁)`,
`μ₂ = exp(i η₂)` are algebraically independent over `ℚ` (`MuIndep`). -/
def UOKS2 (η₁ η₂ : ℚ) (D : UE → Option Bool) : Prop :=
  ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
    ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
    [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
    (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
    ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
    MuIndep (ρ (US.mu η₁)) (ρ (US.mu η₂)) →
    (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀))

/-- The constants: `i`, `μ₁` (the inner variable), `μ₂` (the outer one). -/
def lookKM2 [Fact (Irreducible (toPoly fI))] (η₁ η₂ : ℚ) (s : UE) : Option R2 :=
  if s = UT.kap then some (algebraMap (RFC.RatFuncC (NFC.NF fI)) R2 (csKL fI 0))
  else if s = US.mu η₁ then some (algebraMap (RFC.RatFuncC (NFC.NF fI)) R2 RFC.tvar)
  else if s = US.mu η₂ then some RFC.tvar else none

/-- The constants of the trees: `i`, `μ₁`, `μ₂`. -/
def csKL2 [Fact (Irreducible (toPoly fI))] : ℕ → R2
  | 0 => algebraMap (RFC.RatFuncC (NFC.NF fI)) R2 (csKL fI 0)
  | 1 => algebraMap (RFC.RatFuncC (NFC.NF fI)) R2 RFC.tvar
  | _ => RFC.tvar

/-! ### The embedding of `ℚ(i)(μ₁)(μ₂)` -/

section Embed

variable {E : Type} [Field E] [CharZero E]

lemma eval₂_mem_of {K : Type*} [CommSemiring K] {S : Subfield E} (φ : K →+* E) (z : E)
    (hφ : ∀ c, φ c ∈ S) (hz : z ∈ S) (P : K[X]) : P.eval₂ φ z ∈ S := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | monomial n c => rw [eval₂_monomial]; exact mul_mem (hφ c) (pow_mem hz n)

/-- **`μ₂` transcendental over `ℚ(μ₁)` is transcendental over `ℚ(i)(μ₁)`** (the evaluation
`ι₁` of `ℚ(i)(λ)` at `μ₁`). -/
lemma transc_mu2 [Fact (Irreducible (toPoly fI))] (κ : E) (hκ : aeval κ (toPoly fI) = 0)
    (μ₁ μ₂ : E) (h : MuIndep μ₁ μ₂) (hz : RFC.Transc (nfHom fI κ hκ) μ₁) :
    RFC.Transc (RFC.evalHom hz) μ₂ := by
  intro P hP h0
  have hf0 : toPoly fI ≠ 0 := (Fact.out : Irreducible (toPoly fI)).ne_zero
  have hint : IsIntegral ℚ κ := IsAlgebraic.isIntegral ⟨toPoly fI, hf0, hκ⟩
  have hintF : IsIntegral ℚ⟮μ₁⟯ κ := hint.tower_top
  haveI : Algebra.IsAlgebraic ℚ⟮μ₁⟯ ℚ⟮μ₁⟯⟮κ⟯ := IntermediateField.isAlgebraic_adjoin_simple hintF
  let S : Subfield E := (ℚ⟮μ₁⟯⟮κ⟯).toSubfield
  have hκS : κ ∈ S := mem_adjoin_simple_self ℚ⟮μ₁⟯ κ
  have hμS : μ₁ ∈ S := (ℚ⟮μ₁⟯⟮κ⟯).algebraMap_mem ⟨μ₁, mem_adjoin_simple_self ℚ μ₁⟩
  have hqS : ∀ q : ℚ, algebraMap ℚ E q ∈ S := fun q ↦ by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem S q
  have hφS : ∀ c : NFC.NF fI, nfHom fI κ hκ c ∈ S := fun c ↦ by
    rw [nfHom_apply, aeval_def]
    exact eval₂_mem_of _ κ hqS hκS _
  have hmem : ∀ r, RFC.evalHom hz r ∈ ℚ⟮μ₁⟯⟮κ⟯ := fun r ↦ by
    obtain ⟨a, rfl, -⟩ := RFC.exists_mk r
    rw [RFC.evalHom_quot]
    exact div_mem (eval₂_mem_of _ μ₁ hφS hμS _) (eval₂_mem_of _ μ₁ hφS hμS _)
  let ψ : RFC.RatFuncC (NFC.NF fI) →+* ℚ⟮μ₁⟯⟮κ⟯ := (RFC.evalHom hz).codRestrict ℚ⟮μ₁⟯⟮κ⟯ hmem
  have hcomp : (algebraMap ℚ⟮μ₁⟯⟮κ⟯ E).comp ψ = RFC.evalHom hz := RingHom.ext fun _ ↦ rfl
  have halg : IsAlgebraic ℚ⟮μ₁⟯⟮κ⟯ μ₂ := by
    refine ⟨P.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).mpr hP, ?_⟩
    rw [aeval_def, eval₂_map, hcomp]
    exact h0
  exact h.2 (halg.restrictScalars ℚ⟮μ₁⟯)

variable {Kc : Type} [Field Kc] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc]

lemma mu_deriv (η : ℚ) (e : UE) (hκm : UT.kap ∈ e.nodes) (hμm : US.mu η ∈ e.nodes)
    (x : E) (ρ : UE → E) (hR : Realizes x ρ e) : (ρ (US.mu η))′ = 0 := by
  have hκ2 : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκ2
  have hμe := hR.2.1 (.mul UT.kap (.cst η)) hμm
  have h1 : (UE.val x ρ (.mul UT.kap (.cst η)))′ = 0 := by
    change (ρ UT.kap * ((η : ℚ) : E))′ = 0
    rw [Derivation.leibniz, hκ', Differential.deriv_ratCast_L]
    simp
  have h2 := hμe.1
  rw [h1, zero_mul] at h2
  exact h2

/-- **The common part**: `i`, `μ₁`, `μ₂` in the field and the embedding of `ℚ(i)(μ₁)(μ₂)`. -/
lemma sh_embed2 (η₁ η₂ : ℚ) (e : UE) (hκm : UT.kap ∈ e.nodes) (hμ₁m : US.mu η₁ ∈ e.nodes)
    (hμ₂m : US.mu η₂ ∈ e.nodes)
    (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hμ : MuIndep (ρ (US.mu η₁)) (ρ (US.mu η₂)))
    [Fact (Irreducible (toPoly fI))] :
    ∃ ι : R2 →+* E, (∀ r, (ι r)′ = 0) ∧
      (∀ s r, lookKM2 η₁ η₂ s = some r → ι r = ρ s) ∧ ι (csKL2 0) = ρ UT.kap ∧
      ι (csKL2 1) = ρ (US.mu η₁) ∧ ι (csKL2 2) = ρ (US.mu η₂) ∧ (ρ UT.kap)′ = 0 ∧
      (ρ (US.mu η₁))′ = 0 ∧ (ρ (US.mu η₂))′ = 0 := by
  have hκ2 : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hroot : aeval (ρ UT.kap) (toPoly fI) = 0 := aeval_fI _ hκ2
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκ2
  have hμ₁' := mu_deriv η₁ e hκm hμ₁m x ρ hR
  have hμ₂' := mu_deriv η₂ e hκm hμ₂m x ρ hR
  have hz := transc_of_transcendental hμ.1
  have hzK := transc_nf fI (ρ UT.kap) hroot _ hz
  have hz2 := transc_mu2 (ρ UT.kap) hroot _ _ hμ hzK
  have hc1 : ∀ r, (RFC.evalHom hzK r)′ = 0 :=
    fun r ↦ evalHomG_deriv _ (nfHom_deriv fI _ hroot hκ') _ hμ₁' hzK r
  have hgen : RFC.evalHom hzK (csKL fI 0) = ρ UT.kap := by
    rw [csKL, RFC.evalHom_cst]
    exact nfHom_gen fI _ hroot
  refine ⟨RFC.evalHom hz2, fun r ↦ evalHomG_deriv _ hc1 _ hμ₂' hz2 r, ?_, ?_, ?_, ?_, hκ', hμ₁',
    hμ₂'⟩
  · intro s r hs
    unfold lookKM2 at hs
    split_ifs at hs with h1 h2 h3
    · obtain rfl := Option.some.inj hs
      rw [h1, RFC.evalHom_cst, hgen]
    · obtain rfl := Option.some.inj hs
      rw [h2, RFC.evalHom_cst, RFC.evalHom_tvar hzK]
    · obtain rfl := Option.some.inj hs
      rw [h3]
      exact RFC.evalHom_tvar hz2
  · rw [csKL2, RFC.evalHom_cst, hgen]
  · rw [csKL2, RFC.evalHom_cst, RFC.evalHom_tvar hzK]
  · show RFC.evalHom hz2 RFC.tvar = _
    exact RFC.evalHom_tvar hz2

end Embed

/-! ### One exponential beside `i`, `μ₁`, `μ₂` -/

/-- **One exponential**: the nodes are `i`, `μ₁`, `μ₂`, `exp arg`; the decision in
`ℚ(i)(μ₁, μ₂)(x)(exp arg)`. -/
def sh2E (η₁ η₂ : ℚ) (arg : UE) (e : UE) : Option Bool :=
  if hf : Kron.irredQ fI = true then
    haveI : Fact (Irreducible (toPoly fI)) := ⟨Kron.irredQ_sound fI hf⟩
    if nodesIn e [UT.kap, US.mu η₁, US.mu η₂, .exp arg] then
      (polyG (lookKM2 η₁ η₂) arg).bind fun a ↦
        if trim (CPoly.deriv a) = [] then none
        else (toMEg (fun s ↦ if s = .exp arg then some 1 else if s = UT.kap then some 2
            else if s = US.mu η₁ then some 3 else if s = US.mu η₂ then some 4 else none) e).map
          fun t ↦ Tower.decideExp a csKL2 t
    else none
  else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the field `ℚ(i)(μ₁)(μ₂)` as a field of constants
/-- **`sh2E` is correct** when `μ₁`, `μ₂` are algebraically independent. -/
theorem sh2E_spec (η₁ η₂ : ℚ) (arg e : UE) (ans : Bool) (h : sh2E η₁ η₂ arg e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hμ : MuIndep (ρ (US.mu η₁)) (ρ (US.mu η₂))) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold sh2E at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fI)) := ⟨Kron.irredQ_sound fI hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hd1
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨ι, hιc, hl, hικ, hιμ₁, hιμ₂, hκ', hμ₁', hμ₂'⟩ := sh_embed2 η₁ η₂ e (hmem _ (by simp))
    (hmem _ (by simp)) (hmem _ (by simp)) x ρ hR hμ
  have hτ := hR.2.1 arg (hmem _ (by simp))
  have htd : (ρ (.exp arg))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg) := by
    rw [hτ.1, polyG_val x ρ _ ι hl arg a ha, deriv_eval₂_const ι hιc x hx]
  have gen : ∀ z : E, z ∈ Subfield.closure (({x, ρ (.exp arg)} : Set E) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      change (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · have hs' := hsub s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl | rfl
      · exact Subfield.subset_closure (Or.inr hκ')
      · exact Subfield.subset_closure (Or.inr hμ₁')
      · exact Subfield.subset_closure (Or.inr hμ₂')
      · exact Subfield.subset_closure (Or.inl (Or.inr rfl))
  letI : Differential R2 := ⟨0⟩
  have key := Tower.decideExp_spec (R := R2) (L := E) (fun _ ↦ rfl)
    a hd1 ι x (ρ (.exp arg)) hιc hx htd hτ.2 gen csKL2 t
  have hv : t.ev (Tower.envE ι x (ρ (.exp arg)) csKL2) = val x ρ e := by
    refine toMEg_val x ρ _ _ rfl ?_ e t ht
    intro s n hs
    split_ifs at hs with h1 h2 h3 h4
    · obtain rfl := Option.some.inj hs
      rw [h1]; rfl
    · obtain rfl := Option.some.inj hs
      rw [h2]; exact hικ
    · obtain rfl := Option.some.inj hs
      rw [h3]; exact hιμ₁
    · obtain rfl := Option.some.inj hs
      rw [h4]; exact hιμ₂
  rw [hv] at key
  exact key.symm

end Spec

/-- **`sh2E` on the expression's exponential**, correct when `μ₁`, `μ₂` are algebraically
independent. -/
def sh2D (η₁ η₂ : ℚ) (e : UE) : Option Bool :=
  match (expNodes e).filter (fun s ↦ !decide (s = US.mu η₁) && !decide (s = US.mu η₂)) with
  | [.exp a] => sh2E η₁ η₂ a e
  | _ => none

theorem sh2D_ok (η₁ η₂ : ℚ) : UOKS2 η₁ η₂ (sh2D η₁ η₂) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG hμ
  unfold sh2D at h
  split at h
  · exact sh2E_spec η₁ η₂ _ e ans h hC x ρ hx hR hG hμ
  · cases h

/-! ### The nested readings over `ℚ(i)(μ₁, μ₂)` -/

/-- The constant atoms: `i ↦ 3`, `μ₁ ↦ 4`, `μ₂ ↦ 5` (`csKL2`). -/
def lookAM2 (η₁ η₂ : ℚ) (s : UE) : Option ℕ :=
  if s = UT.kap then some 3 else if s = US.mu η₁ then some 4
  else if s = US.mu η₂ then some 5 else none

/-- `α` in `ℚ(i)(μ₁, μ₂)`. -/
def tmAlphaR2 [Fact (Irreducible (toPoly fI))] : Bool × ℚ → R2
  | (false, c) => ((c : ℚ) : R2)
  | (true, c) => ((c : ℚ) : R2) * csKL2 0

/-- **One more exponential, two transcendental constants**: `tmFor1` over `ℚ(i)(μ₁, μ₂)`. -/
def tm2For1 (η₁ η₂ : ℚ) (av b e : UE) : Option Bool :=
  if hf : Kron.irredQ fI = true then
    haveI : Fact (Irreducible (toPoly fI)) := ⟨Kron.irredQ_sound fI hf⟩
    if nodesIn e [UT.kap, US.mu η₁, US.mu η₂, .exp av, .exp b] then
      (tmAlphaOf av).bind fun ak ↦
      (polyG (lookKM2 η₁ η₂) av).bind fun pv ↦
      (UE.linXRG (lookKM2 η₁ η₂) (.exp av) b).bind fun r ↦
        match trim pv with
        | [_, α] =>
          let G := tmRed (tmEtaN α r.1 r.2.1 r.2.2) (tmEtaD α r.2.2)
          if decide (α = tmAlphaR2 ak) && tmEtaChk G.1 G.2 (tmEtaN α r.1 r.2.1 r.2.2)
              (tmEtaD α r.2.2) && (tmSp1 G).certs then
            (UE.toMEθG (lookAM2 η₁ η₂) (.exp av) (.exp b) (tqAT ak) e).map fun t ↦
              Tower.decide3 (tmSp1 G) (csKL2) (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t)
          else none
        | _ => none
    else none
  else none

/-- **Two more exponentials, two transcendental constants**: `tmFor2` over `ℚ(i)(μ₁, μ₂)`. -/
def tm2For2 (η₁ η₂ : ℚ) (av b₁ b₂ e : UE) : Option Bool :=
  if hf : Kron.irredQ fI = true then
    haveI : Fact (Irreducible (toPoly fI)) := ⟨Kron.irredQ_sound fI hf⟩
    if nodesIn e [UT.kap, US.mu η₁, US.mu η₂, .exp av, .exp b₁, .exp b₂] then
      (tmAlphaOf av).bind fun ak ↦
      (polyG (lookKM2 η₁ η₂) av).bind fun pv ↦
      (UE.linXRG (lookKM2 η₁ η₂) (.exp av) b₁).bind fun r₁ ↦
      (UE.linXRG (lookKM2 η₁ η₂) (.exp av) b₂).bind fun r₂ ↦
        match trim pv with
        | [_, α] =>
          let G₁ := tmRed (tmEtaN α r₁.1 r₁.2.1 r₁.2.2) (tmEtaD α r₁.2.2)
          let G₂ := tmRed (tmEtaN α r₂.1 r₂.2.1 r₂.2.2) (tmEtaD α r₂.2.2)
          let sp : Tower.Tower3Spec R2 := .hexpHexp G₁.1 G₁.2
            (CPoly.findMu (CPoly.simplePart G₁.2) (CPoly.residuePolyW G₁.1 G₁.2)) G₂.1 G₂.2
            (CPoly.findMu (CPoly.simplePart G₂.2) (CPoly.residuePolyW G₂.1 G₂.2))
          if decide (α = tmAlphaR2 ak) &&
              tmEtaChk G₁.1 G₁.2 (tmEtaN α r₁.1 r₁.2.1 r₁.2.2) (tmEtaD α r₁.2.2) &&
              tmEtaChk G₂.1 G₂.2 (tmEtaN α r₂.1 r₂.2.1 r₂.2.2) (tmEtaD α r₂.2.2) &&
              sp.certs then
            (UE.toMEvG (lookAM2 η₁ η₂) (.exp av) (.exp b₁) (.exp b₂) e).map fun t ↦
              Tower.decide3 sp (csKL2) (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t)
          else none
        | _ => none
    else none
  else none

/-- The exponential nodes other than `μ₁`, `μ₂`. -/
def tm2Exps (η₁ η₂ : ℚ) (e : UE) : List UE :=
  (expNodes e).filter fun s ↦ !decide (s = US.mu η₁) && !decide (s = US.mu η₂)

/-- **The exponential nodes as the variable, in turn**, beside `i`, `μ₁`, `μ₂`. -/
def tm2Decide (η₁ η₂ : ℚ) (e : UE) : Option Bool :=
  match tm2Exps η₁ η₂ e with
  | [.exp a, .exp b] => firstAns [tm2For1 η₁ η₂ a b e, tm2For1 η₁ η₂ b a e]
  | [.exp a, .exp b, .exp c] =>
    firstAns [tm2For2 η₁ η₂ a b c e, tm2For2 η₁ η₂ b a c e, tm2For2 η₁ η₂ c a b e]
  | _ => none


section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The common part of the two proofs: `ℚ(i)(μ₁, μ₂)` in the constants, `α`, the variable. -/
lemma tm2_common [Fact (Irreducible (toPoly fI))] (η₁ η₂ : ℚ) (e av : UE) (ak : Bool × ℚ)
    (hak : tmAlphaOf av = some ak) (pv : CPoly R2)
    (hpv : polyG (lookKM2 η₁ η₂) av = some pv) (β α : R2)
    (htrimv : trim pv = [β, α]) (hαe : α = tmAlphaR2 ak)
    (hκm : UT.kap ∈ e.nodes) (hμm : US.mu η₁ ∈ e.nodes) (hμ₂m : US.mu η₂ ∈ e.nodes)
    (hvm : UE.exp av ∈ e.nodes)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hμ : MuIndep (ρ (US.mu η₁)) (ρ (US.mu η₂))) :
    ∃ ι : R2 →+* E, (∀ r, (ι r)′ = 0) ∧
      (∀ s r, lookKM2 η₁ η₂ s = some r → ι r = ρ s) ∧ ι (csKL2 0) = ρ UT.kap ∧
      ι (csKL2 1) = ρ (US.mu η₁) ∧ ι (csKL2 2) = ρ (US.mu η₂) ∧ (ρ UT.kap)′ = 0 ∧
      (ρ (US.mu η₁))′ = 0 ∧ (ρ (US.mu η₂))′ = 0 ∧
      ι α ≠ 0 ∧ (∀ g : ℕ → E, g 3 = ρ UT.kap → (tqAT ak).ev g = ι α) ∧
      (ρ (.exp av))′ = ι α * ρ (.exp av) ∧ ρ (.exp av) ≠ 0 ∧
      (∀ q : CPoly R2, isZero q = false →
        eval₂ ι (ρ (.exp av)) (toPoly q) ≠ 0) := by
  obtain ⟨ι, hιc, hl, hικ, hιμ, hιμ₂, hκ', hμ', hμ₂'⟩ :=
    sh_embed2 η₁ η₂ e hκm hμm hμ₂m x ρ hR hμ
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ0 : ρ UT.kap ≠ 0 := by
    intro h0
    rw [h0] at hκn
    norm_num at hκn
  obtain ⟨k, c⟩ := ak
  have hc0 := tmAlphaOf_ne av k c hak
  have haT : ∀ g : ℕ → E, g 3 = ρ UT.kap → (tqAT (k, c)).ev g = ι α := by
    intro g hg3
    rw [hαe]
    cases k
    · rw [tmAlphaR2, map_ratCast]
      rfl
    · rw [tmAlphaR2, map_mul, map_ratCast, hικ]
      show ((c : ℚ) : E) * g 3 = _
      rw [hg3]
  have ha0 : ι α ≠ 0 := by
    rw [hαe]
    cases k
    · rw [tmAlphaR2, map_ratCast]
      exact Rat.cast_ne_zero.mpr hc0
    · rw [tmAlphaR2, map_mul, map_ratCast, hικ]
      exact mul_ne_zero (Rat.cast_ne_zero.mpr hc0) hκ0
  have hV := hR.2.1 av hvm
  have hvd : (UE.val x ρ av)′ = ι α := by
    rw [polyG_val x ρ _ ι hl av pv hpv, deriv_eval₂_const ι hιc x hx,
      ← toPoly_trim pv, htrimv]
    simp [CPoly.toPoly]
  have hV1 : (ρ (.exp av))′ = ι α * ρ (.exp av) := by rw [hV.1, hvd]
  have hVd0 : (ρ (.exp av))′ ≠ 0 := by rw [hV1]; exact mul_ne_zero ha0 hV.2
  exact ⟨ι, hιc, hl, hικ, hιμ, hιμ₂, hκ', hμ', hμ₂', ha0, haT, hV1, hV.2,
    fun q hq ↦ rf_eval_ne_zero hC hconst ι hιc _ hVd0 q hq⟩

/-- The constant atoms of the trees. -/
lemma lookAM2_env [Fact (Irreducible (toPoly fI))] (η₁ η₂ : ℚ) (ρ : UE → E)
    (ι : R2 →+* E) (hικ : ι (csKL2 0) = ρ UT.kap)
    (hιμ : ι (csKL2 1) = ρ (US.mu η₁)) (hιμ₂ : ι (csKL2 2) = ρ (US.mu η₂)) (g : ℕ → E)
    (h3 : g 3 = ι (csKL2 0)) (h4 : g 4 = ι (csKL2 1)) (h5 : g 5 = ι (csKL2 2)) :
    ∀ s n, lookAM2 η₁ η₂ s = some n → g n = ρ s := by
  intro s n hs
  unfold lookAM2 at hs
  split_ifs at hs with h1 h2 h3'
  · obtain rfl := Option.some.inj hs
    rw [h3, hικ, h1]
  · obtain rfl := Option.some.inj hs
    rw [h4, hιμ, h2]
  · obtain rfl := Option.some.inj hs
    rw [h5, hιμ₂, h3']

set_option maxHeartbeats 6400000 in
-- the rescaled derivation, `ℚ(i)(μ)` as a field of constants
theorem tm2For1_spec (η₁ η₂ : ℚ) (av b e : UE) (ans : Bool) (h : tm2For1 η₁ η₂ av b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hμ : MuIndep (ρ (US.mu η₁)) (ρ (US.mu η₂))) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold tm2For1 at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fI)) := ⟨Kron.irredQ_sound fI hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨ak, hak, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pv, hpv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i β α htrimv
    dsimp only at h
    split_ifs at h with hchk
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hαe, hη⟩, hcert⟩ := hchk
    set G := tmRed (tmEtaN α r.1 r.2.1 r.2.2) (tmEtaD α r.2.2) with hGdef
    obtain ⟨ι, hιc, hl, hικ, hιμ, hιμ₂, hκ', hμ', hμ₂', ha0, haT, hV1, hV0, hP⟩ :=
      tm2_common η₁ η₂ e av ak hak pv hpv β α htrimv hαe (hmem _ (by simp)) (hmem _ (by simp))
        (hmem _ (by simp)) (hmem _ (by simp)) hC hconst x ρ hx hR hμ
    obtain ⟨a, hadef⟩ : ∃ a : E, a = ι α := ⟨_, rfl⟩
    rw [← hadef] at ha0 haT hV1
    have hT := hR.2.1 b (hmem _ (by simp))
    obtain ⟨V, hVdef⟩ : ∃ V : E, V = ρ (.exp av) := ⟨_, rfl⟩
    rw [← hVdef] at hV1 hV0 hP
    obtain ⟨hD0, hbv⟩ := UE.linXRG_val x ρ (lookKM2 η₁ η₂) (.exp av) ι hl
      (by rw [← hVdef]; exact hP) b r hr
    rw [← hVdef] at hbv
    obtain ⟨φ, hφdef⟩ : ∃ φ : E, φ = (a * V)⁻¹ := ⟨_, rfl⟩
    have hφ0 : φ ≠ 0 := by rw [hφdef]; exact inv_ne_zero (mul_ne_zero ha0 hV0)
    have hd : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun z ↦ rfl
    have hu : (rescale dE φ).deriv V = 1 := by
      rw [hd, hV1, hφdef, inv_mul_cancel₀ (mul_ne_zero ha0 hV0)]
    have hιc' : ∀ r, (rescale dE φ).deriv (ι r) = 0 := fun r ↦ by
      rw [hd, hιc, mul_zero]
    obtain ⟨θ, hθdef⟩ : ∃ θ : E, θ = a * x := ⟨_, rfl⟩
    have ha' : a′ = 0 := by rw [hadef]; exact hιc α
    have hθ : (rescale dE φ).deriv θ = eval₂ ι V (toPoly ([1] : CPoly R2)) /
        eval₂ ι V (toPoly ([0, 1] : CPoly R2)) := by
      rw [hd, hθdef, Derivation.leibniz, ha', hx, hφdef]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
      simp [CPoly.toPoly]
      field_simp
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx
      exact zero_ne_one hx
    have hθ0 : θ ≠ 0 := by rw [hθdef]; exact mul_ne_zero ha0 hx0
    have hdP : ∀ P : R2[X], (rescale dE φ).deriv (eval₂ ι V P) =
        eval₂ ι V (derivative P) := fun P ↦
      @deriv_eval₂_const _ E _ _ (rescale dE φ) ι hιc' V hu P
    have hDb : (rescale dE φ).deriv (UE.val x ρ b) = eval₂ ι V (toPoly G.1) /
        eval₂ ι V (toPoly G.2) := by
      simp only [tmEtaChk, Bool.and_eq_true, Bool.not_eq_true'] at hη
      obtain ⟨hGd, hcross⟩ := hη
      have hGd' := hP _ hGd
      have hDd := hP _ hD0
      have h0 := (isZero_iff _).mp hcross
      have hc : eval₂ ι V (toPoly G.1) * eval₂ ι V (toPoly (tmEtaD α r.2.2)) =
          eval₂ ι V (toPoly G.2) * eval₂ ι V (toPoly (tmEtaN α r.1 r.2.1 r.2.2)) := by
        have := congrArg (eval₂ ι V) h0
        simp only [toPoly_sub, toPoly_mul, eval₂_sub, eval₂_mul, eval₂_zero] at this
        exact sub_eq_zero.mp this
      simp only [tmEtaD, tmEtaN, toPoly_mul, toPoly_add, toPoly_smul, toPoly_sub, toPoly_deriv,
        eval₂_mul, eval₂_add, eval₂_sub, eval₂_C, map_ratCast] at hc
      have hlin : eval₂ ι V (toPoly ([0, α] : CPoly R2)) = a * V := by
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
    have gen : ∀ z : E, z ∈ @Subfield.closure E _ (({V, θ, ρ (.exp b)} : Set E) ∪
        {c : E | (rescale dE φ).deriv c = 0}) := by
      intro z
      have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
          insert x (ρ '' {s | s ∈ e.nodes})) := hG z
      refine Subfield.closure_le.mpr ?_ hz
      have hcst : ∀ k : Kc, algebraMap Kc E k ∈ @Subfield.closure E _
          (({V, θ, ρ (.exp b)} : Set E) ∪ {c : E | (rescale dE φ).deriv c = 0}) :=
        fun k ↦ Subfield.subset_closure (Or.inr (by
          show (rescale dE φ).deriv (algebraMap Kc E k) = 0
          rw [hd, deriv_algebraMap, hC, map_zero, mul_zero]))
      rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
      · exact hcst k
      · have hxe : w = a⁻¹ * θ := by rw [hθdef]; field_simp
        rw [hxe]
        obtain ⟨k, hk⟩ := hconst _ (show (a⁻¹)′ = 0 by rw [Derivation.leibniz_inv, ha', smul_zero])
        rw [← hk]
        exact mul_mem (hcst k) (Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl))))
      · rcases List.mem_cons.mp (hsub s hs) with rfl | h2
        · obtain ⟨k, hk⟩ := hconst _ hκ'
          rw [← hk]
          exact hcst k
        · rcases List.mem_cons.mp h2 with rfl | h3
          · obtain ⟨k, hk⟩ := hconst _ hμ'
            rw [← hk]
            exact hcst k
          · rcases List.mem_cons.mp h3 with rfl | h3
            · obtain ⟨k, hk⟩ := hconst _ hμ₂'
              rw [← hk]
              exact hcst k
            rcases List.mem_cons.mp h3 with rfl | h4
            · rw [← hVdef]
              exact Subfield.subset_closure (Or.inl (Or.inl rfl))
            · rw [List.mem_singleton.mp h4]
              exact Subfield.subset_closure (Or.inl (Or.inr (Or.inr rfl)))
    letI : Differential R2 := ⟨0⟩
    have key := @Tower.decide3_hexpPrim_spec R2 _ _ _ _ _ _ E _
      (rescale dE φ) (fun _ ↦ rfl) [1] [0, 1] (CPoly.integrateRational [1] [0, 1]) G.1 G.2
      (CPoly.findMu (CPoly.simplePart G.2) (CPoly.residuePolyW G.1 G.2)) hcert ι V θ
      (ρ (.exp b)) hιc' hu hθ hT1 hθ0 hT.2 gen (csKL2)
      (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t)
    have hA := lookAM2_env η₁ η₂ ρ ι hικ hιμ hιμ₂ (Tower.envEE ι V θ (ρ (.exp b)) (csKL2)) rfl rfl rfl
    have htv := UE.toMEθG_val x ρ (lookAM2 η₁ η₂) (.exp av) (.exp b) (tqAT ak)
      (Tower.envEE ι V θ (ρ (.exp b)) (csKL2)) a
      (haT _ (by show ι (csKL2 0) = _; exact hικ)) hVdef hθdef rfl hA ha0 e t ht
    have hval : (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t).ev
        (Tower.envEE ι V θ (ρ (.exp b)) (csKL2)) = φ * UE.val x ρ e := by
      rw [ME.ev, ME.ev, ME.ev, htv, haT _ (by show ι (csKL2 0) = _; exact hικ), hφdef]
      rfl
    rw [hval] at key
    have hres := hasElementaryIntegral_rescale_iff dE φ (UE.val x ρ e) hφ0
    exact ⟨fun h1 ↦ hres.mp (key.mpr h1), fun h1 ↦ key.mp (hres.mpr h1)⟩
  · cases h

set_option maxHeartbeats 6400000 in
-- the rescaled derivation, `ℚ(i)(μ)` as a field of constants, the logarithm of the variable
theorem tm2For2_spec (η₁ η₂ : ℚ) (av b₁ b₂ e : UE) (ans : Bool) 
    (h : tm2For2 η₁ η₂ av b₁ b₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hμ : MuIndep (ρ (US.mu η₁)) (ρ (US.mu η₂))) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold tm2For2 at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fI)) := ⟨Kron.irredQ_sound fI hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨ak, hak, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pv, hpv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₁, hr₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₂, hr₂, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i β α htrimv
    dsimp only at h
    split_ifs at h with hchk
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hαe, hη₁⟩, hη₂⟩, hcert⟩ := hchk
    set G₁ := tmRed (tmEtaN α r₁.1 r₁.2.1 r₁.2.2) (tmEtaD α r₁.2.2) with hG₁def
    set G₂ := tmRed (tmEtaN α r₂.1 r₂.2.1 r₂.2.2) (tmEtaD α r₂.2.2) with hG₂def
    obtain ⟨ι, hιc, hl, hικ, hιμ, hιμ₂, hκ', hμ', hμ₂', ha0, haT, hV1, hV0, hP⟩ :=
      tm2_common η₁ η₂ e av ak hak pv hpv β α htrimv hαe (hmem _ (by simp)) (hmem _ (by simp))
        (hmem _ (by simp)) (hmem _ (by simp)) hC hconst x ρ hx hR hμ
    obtain ⟨a, hadef⟩ : ∃ a : E, a = ι α := ⟨_, rfl⟩
    rw [← hadef] at ha0 haT hV1
    have hT₁ := hR.2.1 b₁ (hmem _ (by simp))
    have hT₂ := hR.2.1 b₂ (hmem _ (by simp))
    obtain ⟨V, hVdef⟩ : ∃ V : E, V = ρ (.exp av) := ⟨_, rfl⟩
    rw [← hVdef] at hV1 hV0 hP
    obtain ⟨hD₁, hbv₁⟩ := UE.linXRG_val x ρ (lookKM2 η₁ η₂) (.exp av) ι hl
      (by rw [← hVdef]; exact hP) b₁ r₁ hr₁
    obtain ⟨hD₂, hbv₂⟩ := UE.linXRG_val x ρ (lookKM2 η₁ η₂) (.exp av) ι hl
      (by rw [← hVdef]; exact hP) b₂ r₂ hr₂
    rw [← hVdef] at hbv₁ hbv₂
    obtain ⟨φ, hφdef⟩ : ∃ φ : E, φ = (a * V)⁻¹ := ⟨_, rfl⟩
    have hφ0 : φ ≠ 0 := by rw [hφdef]; exact inv_ne_zero (mul_ne_zero ha0 hV0)
    have hd : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun z ↦ rfl
    have hDA' : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) :=
      @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE φ) (fun k ↦ by
        change φ * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
        rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
          hC k, map_zero, mul_zero])
    have hconst' : ∀ z : E, (rescale dE φ).deriv z = 0 →
        z ∈ Set.range (algebraMap Kc E) := fun z hz ↦ by
      rw [hd] at hz
      exact hconst z ((mul_eq_zero.mp hz).resolve_left hφ0)
    have hu : (rescale dE φ).deriv V = 1 := by
      rw [hd, hV1, hφdef, inv_mul_cancel₀ (mul_ne_zero ha0 hV0)]
    have hιc' : ∀ r, (rescale dE φ).deriv (ι r) = 0 := fun r ↦ by
      rw [hd, hιc, mul_zero]
    obtain ⟨θ, hθdef⟩ : ∃ θ : E, θ = a * x := ⟨_, rfl⟩
    have ha' : a′ = 0 := by rw [hadef]; exact hιc α
    have hθ : (rescale dE φ).deriv θ = V⁻¹ := by
      rw [hd, hθdef, Derivation.leibniz, ha', hx, hφdef]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
      field_simp
    have hdP : ∀ P : R2[X], (rescale dE φ).deriv (eval₂ ι V P) =
        eval₂ ι V (derivative P) := fun P ↦
      @deriv_eval₂_const _ E _ _ (rescale dE φ) ι hιc' V hu P
    have hDbG : ∀ (r : ℚ × CPoly R2 × CPoly R2)
        (w : E) (G : CPoly R2 × CPoly R2),
        isZero r.2.2 = false →
        w = (r.1 : E) * x + eval₂ ι V (toPoly r.2.1) / eval₂ ι V (toPoly r.2.2) →
        tmEtaChk G.1 G.2 (tmEtaN α r.1 r.2.1 r.2.2) (tmEtaD α r.2.2) = true →
        (rescale dE φ).deriv w = eval₂ ι V (toPoly G.1) / eval₂ ι V (toPoly G.2) := by
      intro r w G hD0 hbv hη
      simp only [tmEtaChk, Bool.and_eq_true, Bool.not_eq_true'] at hη
      obtain ⟨hGd, hcross⟩ := hη
      have hGd' := hP _ hGd
      have hDd := hP _ hD0
      have h0 := (isZero_iff _).mp hcross
      have hc : eval₂ ι V (toPoly G.1) * eval₂ ι V (toPoly (tmEtaD α r.2.2)) =
          eval₂ ι V (toPoly G.2) * eval₂ ι V (toPoly (tmEtaN α r.1 r.2.1 r.2.2)) := by
        have := congrArg (eval₂ ι V) h0
        simp only [toPoly_sub, toPoly_mul, eval₂_sub, eval₂_mul, eval₂_zero] at this
        exact sub_eq_zero.mp this
      simp only [tmEtaD, tmEtaN, toPoly_mul, toPoly_add, toPoly_smul, toPoly_sub, toPoly_deriv,
        eval₂_mul, eval₂_add, eval₂_sub, eval₂_C, map_ratCast] at hc
      have hlin : eval₂ ι V (toPoly ([0, α] : CPoly R2)) = a * V := by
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
    have hT1 : (rescale dE φ).deriv (ρ (.exp b₁)) =
        eval₂ ι V (toPoly G₁.1) / eval₂ ι V (toPoly G₁.2) * ρ (.exp b₁) := by
      rw [← hDbG r₁ _ G₁ hD₁ hbv₁ hη₁, hd, hd, hT₁.1]
      ring
    have hT2 : (rescale dE φ).deriv (ρ (.exp b₂)) =
        eval₂ ι V (toPoly G₂.1) / eval₂ ι V (toPoly G₂.2) * ρ (.exp b₂) := by
      rw [← hDbG r₂ _ G₂ hD₂ hbv₂ hη₂, hd, hd, hT₂.1]
      ring
    have gen : ∀ z : E, z ∈ adjoin Kc
        (insert θ ({V, ρ (.exp b₁), ρ (.exp b₂)} : Set E)) := fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      rintro w (rfl | ⟨s, hs, rfl⟩)
      · have hθm : θ ∈ adjoin Kc (insert θ ({V, ρ (.exp b₁), ρ (.exp b₂)} : Set E)) :=
          subset_adjoin Kc _ (Or.inl rfl)
        have hxe : w = a⁻¹ * θ := by rw [hθdef]; field_simp
        rw [hxe]
        obtain ⟨k, hk⟩ := hconst _ (show (a⁻¹)′ = 0 by rw [Derivation.leibniz_inv, ha', smul_zero])
        rw [← hk]
        exact mul_mem (IntermediateField.algebraMap_mem _ k) hθm
      · rcases List.mem_cons.mp (hsub s hs) with rfl | h2
        · obtain ⟨k, hk⟩ := hconst _ hκ'
          rw [← hk]
          exact IntermediateField.algebraMap_mem _ k
        · rcases List.mem_cons.mp h2 with rfl | h3
          · obtain ⟨k, hk⟩ := hconst _ hμ'
            rw [← hk]
            exact IntermediateField.algebraMap_mem _ k
          · rcases List.mem_cons.mp h3 with rfl | h3
            · obtain ⟨k, hk⟩ := hconst _ hμ₂'
              rw [← hk]
              exact IntermediateField.algebraMap_mem _ k
            rcases List.mem_cons.mp h3 with rfl | h4
            · rw [← hVdef]
              exact subset_adjoin Kc _ (Or.inr (Or.inl rfl))
            · rcases List.mem_cons.mp h4 with rfl | h5
              · exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inl rfl)))
              · rw [List.mem_singleton.mp h5]
                exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inr rfl)))
    letI : Differential R2 := ⟨0⟩
    have key := Tower.decide3_hexpHexp_log (R := R2) (Kc := Kc) (E := E)
      (dE := rescale dE φ) (hDA := hDA') (fun _ ↦ rfl) G₁.1 G₁.2
      (CPoly.findMu (CPoly.simplePart G₁.2) (CPoly.residuePolyW G₁.1 G₁.2)) G₂.1 G₂.2
      (CPoly.findMu (CPoly.simplePart G₂.2) (CPoly.residuePolyW G₂.1 G₂.2)) hcert
      hC hconst' ι V (ρ (.exp b₁)) (ρ (.exp b₂)) θ hιc' hu hT1 hT2 hT₁.2 hT₂.2 hθ gen
      (csKL2) (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t)
    have hA := lookAM2_env η₁ η₂ ρ ι hικ hιμ hιμ₂
      (Tower.envEE ι V (ρ (.exp b₁)) (ρ (.exp b₂)) (csKL2)) rfl rfl rfl
    have htv := UE.toMEvG_val x ρ (lookAM2 η₁ η₂) (.exp av) (.exp b₁) (.exp b₂)
      (Tower.envEE ι V (ρ (.exp b₁)) (ρ (.exp b₂)) (csKL2)) hVdef rfl rfl hA e t ht
    have hval : (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t).ev
        (Tower.envEE ι V (ρ (.exp b₁)) (ρ (.exp b₂)) (csKL2)) =
        φ * UE.val x ρ e := by
      rw [ME.ev, ME.ev, ME.ev, htv, haT _ (by show ι (csKL2 0) = _; exact hικ), hφdef]
      rfl
    rw [hval] at key
    have hres := hasElementaryIntegral_rescale_iff dE φ (UE.val x ρ e) hφ0
    exact ⟨fun h1 ↦ hres.mp (key.mpr h1), fun h1 ↦ key.mp (hres.mpr h1)⟩
  · cases h

end Spec

/-- **`tm2Decide` is correct** in every realization in which `μ₁ = exp(i η₁)`,
`μ₂ = exp(i η₂)` are algebraically independent over `ℚ` (`UOKS2`). -/
theorem tm2Decide_ok (η₁ η₂ : ℚ) : UOKS2 η₁ η₂ (tm2Decide η₁ η₂) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG hμ
  unfold tm2Decide at h
  split at h
  · have hm := firstAns_mem _ ans h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 <;> exact tm2For1_spec η₁ η₂ _ _ e ans h1.symm hC hconst x ρ hx hR hG hμ
  · have hm := firstAns_mem _ ans h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 <;>
      exact tm2For2_spec η₁ η₂ _ _ _ e ans h1.symm hC hconst x ρ hx hR hG hμ
  · cases h

/-- **`tm2Decide`, the statement**: in every differential field generated over its constants by
`x` and values realizing the nodes of `e`, `μ₁`, `μ₂` algebraically independent over `ℚ`. -/
theorem tm2Decide_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (η₁ η₂ : ℚ) (e : UE) (ans : Bool) (h : tm2Decide η₁ η₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (hμ : MuIndep (ρ (US.mu η₁)) (ρ (US.mu η₂))) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  tm2Decide_ok η₁ η₂ e ans h Kc E hC hconst x ρ hx hR hG hμ

end Uni
