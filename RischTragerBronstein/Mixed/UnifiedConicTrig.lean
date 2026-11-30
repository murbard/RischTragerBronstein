import RischTragerBronstein.Mixed.UnifiedConicSub
import RischTragerBronstein.Mixed.UnifiedHexpK
import RischTragerBronstein.Mixed.UnifiedTrigTT
import RischTragerBronstein.Mixed.UnifiedAsin
import RischTragerBronstein.Mixed.UnifiedConic

/-!
# Arcsines with exponentials, sines of sines: the conic as a line, the deciders in turn

* `chainK`: `hexpDecideR` (a primitive and the exponential of a combination of it and a rational
  function), `hexpKDecide` (an algebraic constant `κ` and `exp(κ R)`, `R` rational), `conDecide`
  (a primitive over the conic `y² = 1 − x²`), then `chainU` (`uDecideX`, `uDecide0`, `hexpDecide`,
  `epDecide`, `ldDecide`, `exDecide`); `chainC`: `chainK`, then `chainK` after the
  change of variable `u = √a₀/(x − r)` (`uDecideCon`). All correct in the shape of
  `uDecideS_spec` (`UOK`).
* `rootSgnQ`: two square roots of proportional radicands, `a = q² b` (`√(4 − x²)` and
  `√(1 − x²/4)`): `√a = ± q √b`, the decisions for the two signs when they agree
  (`rootSgnQ_spec`, `repl_core`).
* `asinCDecide`: `exp(x) acos(x)`, `exp(acos(2x))/(1 + x²)`, `x acos(x)`,
  `exp(asin(x/2))/√(4 − x²)`: `uDecideCon chainK`, the same after `rootSgnQ`, then the reading in
  `u = asin L` (`aDecideG`) with `chainC` in place of `uDecideX` (`asinC0`); then the same for
  `x g(x²)` in `w = x²` (`uDecideSqG`: `x³/acos(x²)`) (`asinCDecide_spec`).
* `ttDecideC`: `sin(sin x)`, `cos(cos 2x)`: the change of variable `u = sin b` (`ttRun`), then
  `chainC`: `sin(u)/√(1 − u²)` read in `v = √(1 − u²)/(1 + u)` is an expression in
  `exp(i (1 − v²)/(1 + v²))` and `i` (`hexpKDecide`) (`ttDecideC_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Biquad

/-- **The deciders in turn**: `hexpDecideR`, `hexpKDecide`, `conDecide` (no search, fast), then
`chainU`. -/
def chainK (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (((hexpDecideR e).orElse fun _ ↦ hexpKDecide e).orElse fun _ ↦ conDecide e).orElse
    fun _ ↦ chainU search cert e

lemma chainK_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (chainK search cert) := by
  have h2 : UOK hexpDecideR := fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    hexpDecideR_spec e ans h hC x ρ hx hR hG
  have h3 : UOK hexpKDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    hexpKDecide_spec e ans h hC x ρ hx hR hG
  have h4 : UOK conDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    conDecide_spec e ans h hC x ρ hx hR hG
  exact ((h2.orElse h3).orElse h4).orElse (chainU_ok search cert)

/-- **`chainK`, then `chainK` after the change of variable of a conic** (`uDecideCon`). -/
def chainC (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (chainK search cert e).orElse fun _ ↦ uDecideCon (chainK search cert) e

lemma chainC_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (chainC search cert) :=
  (chainK_ok search cert).orElse (uDecideCon_ok _ (chainK_ok search cert))

/-! ### Two square roots of proportional radicands -/

/-- A square root of a nonnegative rational, if rational. -/
def qSqrt? (t : ℚ) : Option ℚ :=
  if t < 0 then none
  else
    let n := t.num.natAbs.sqrt
    let d := t.den.sqrt
    if (n * n : ℕ) = t.num.natAbs ∧ d * d = t.den then some ((n : ℚ) / d) else none

/-- `r = √a`, `y = √b` with `a = q² b`, `a` and `b` polynomial expressions (with constant
denominators, `radPoly?`). -/
def sameSqQ (r y : UE) (q : ℚ) : Bool :=
  match r, y with
  | .root 2 a, .root 2 b =>
    match radPoly? a, radPoly? b with
    | some pa, some pb => decide (CPoly.trim pa = CPoly.trim (CPoly.smul (q * q) pb))
    | _, _ => false
  | _, _ => false

/-- **The decision with `r = ± q y`**: the decisions of `D` for the two signs, when they
agree. -/
def rootSgnQ (D : UE → Option Bool) (r y : UE) (q : ℚ) (e : UE) : Option Bool :=
  if sameSqQ r y q && decide (r ∈ e.nodes) && decide (y ∈ e.nodes) &&
      replOK r (.mul (.cst q) y) (sgnRepl r y q e) e &&
      replOK r (.mul (.cst (-q)) y) (sgnRepl r y (-q) e) e then
    (D (sgnRepl r y q e)).bind fun b₁ ↦ (D (sgnRepl r y (-q) e)).bind fun b₂ ↦
      if b₁ = b₂ then some b₁ else none
  else none

section Sgn

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma sameSqQ_val {r y : UE} {q : ℚ} (h : sameSqQ r y q = true) (x : E) (ρ : UE → E)
    (hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0) :
    ∃ a b, r = .root 2 a ∧ y = .root 2 b ∧ UE.val x ρ a = (q : E) ^ 2 * UE.val x ρ b := by
  unfold sameSqQ at h
  split at h
  · rename_i a b
    split at h
    · rename_i pa pb hpa hpb
      simp only [decide_eq_true_eq] at h
      refine ⟨a, b, rfl, rfl, ?_⟩
      rw [radPoly?_val x ρ hP a pa hpa, radPoly?_val x ρ hP b pb hpb]
      have h1 : Biquad.P x pa = Biquad.P x (CPoly.trim pa) := by simp [Biquad.P]
      have h2 : Biquad.P x (CPoly.smul (q * q) pb) =
          Biquad.P x (CPoly.trim (CPoly.smul (q * q) pb)) := by simp [Biquad.P]
      rw [h1, h, ← h2, P_smul]
      push_cast
      ring
    · cases h
  · cases h

/-- **`rootSgnQ` is correct** for a correct decision function `D`, in every realization
(whatever the sign of `r/(q y)` in it). -/
theorem rootSgnQ_spec (D : UE → Option Bool) (hD : UOK D)
    (r y : UE) (q : ℚ) (e : UE) (ans : Bool) (h : rootSgnQ D r y q e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold rootSgnQ at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hsq, hr⟩, hy⟩, hok₁⟩, hok₂⟩ := hok
  obtain ⟨b₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hb
  subst hb
  obtain rfl := Option.some.inj h
  obtain ⟨a, b, rfl, rfl, hab⟩ := sameSqQ_val hsq x ρ (fun q hq ↦ Curves.MT.Front.P_ne_zero hC x hx q hq)
  have hsq2 : ρ (.root 2 a) ^ 2 = ((q : E) * ρ (.root 2 b)) ^ 2 := by
    rw [hR.1 2 a hr, mul_pow, hR.1 2 b hy, hab]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hpos | hneg
  · obtain ⟨hR', hG', hval⟩ := repl_core _ _ _ e hok₁ x ρ hR hG (by
      simp [UE.val, hpos])
    have key := hD _ _ h₁ Kc E hC hconst x _ hx hR' hG'
    rw [hval] at key
    exact key
  · obtain ⟨hR', hG', hval⟩ := repl_core _ _ _ e hok₂ x ρ hR hG (by
      simp [UE.val, hneg])
    have key := hD _ _ h₂ Kc E hC hconst x _ hx hR' hG'
    rw [hval] at key
    exact key

end Sgn

/-- The factor `q` with `a = q² b` for two square roots of polynomials. -/
def sqFactor? (r y : UE) : Option ℚ :=
  match r, y with
  | .root 2 a, .root 2 b =>
    match radPoly? a, radPoly? b with
    | some pa, some pb =>
      let la := (CPoly.trim pa).getLastD 0
      let lb := (CPoly.trim pb).getLastD 0
      if lb = 0 then none else (qSqrt? (la / lb)).bind fun q ↦
        if q ≠ 0 ∧ sameSqQ r y q then some q else none
    | _, _ => none
  | _, _ => none

/-- **Two square roots of proportional radicands**: `D` after `√a = ± q √b`, for the first such
pair. -/
def sgnQDecide (D : UE → Option Bool) (e : UE) : Option Bool :=
  let ns := e.nodes.eraseDups
  ns.findSome? fun r ↦ ns.findSome? fun y ↦
    if r ≠ y then (sqFactor? r y).bind fun q ↦ rootSgnQ D r y q e else none

lemma sgnQDecide_ok (D : UE → Option Bool) (hD : UOK D) : UOK (sgnQDecide D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold sgnQDecide at h
  obtain ⟨r, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨y, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with hry
  obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact rootSgnQ_spec D hD r y q e ans h hC hc x ρ hx hR hG

/-! ### The arcsine route with the new deciders -/

/-- The decision of trigonometric expressions after the reading in `u = asin L`: without
`sin u`, `cos u` (`tNoTrig`), else in `u = tan(w/2)` (`hDecideG`), with `chainC`. -/
def aTrigC (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (t : TE) : Option Bool :=
  (tNoTrig (chainC search cert) t).orElse fun _ ↦ hDecideG (chainC search cert) t

/-- **Arcsines and arccosines with other functions**: the conic as a line (`uDecideCon`), the
same after `√a = ± q √b` (`sgnQDecide`), then the reading in `u = asin L` (`aDecideG`). -/
def asinC1 (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (uDecideCon (chainK search cert) e).orElse fun _ ↦ aDecideG (aTrigC search cert) e

/-- `asinC1`, then `asinC1` after `√a = ± q √b` (`sgnQDecide`). -/
def asinC0 (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (asinC1 search cert e).orElse fun _ ↦ sgnQDecide (asinC1 search cert) e

/-- **`asinC0`, then `x g(x²)` read as `g(w)/2` in `w = x²` and decided by `asinC0`**
(`x³/acos(x²)`, `x exp(asin(x²))`). -/
def asinCDecide (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (asinC0 search cert e).orElse fun _ ↦ uDecideSqG (asinC0 search cert) e

section Tool

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`aTrigC` is correct** (`tNoTrig_spec`, `hDecideG_spec`). -/
theorem aTrigC_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (t : TE)
    (ans : Bool) (h : aTrigC search cert t = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = C) (hCd : C′ = -S)
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ t) (hG : TE.Gen Kc x S C ρ t) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ t) := by
  unfold aTrigC at h
  rcases h1 : tNoTrig (chainC search cert) t with _ | b
  · rw [h1] at h
    exact hDecideG_spec (chainC search cert) (chainC_ok search cert) t ans h hC hconst x S C ρ
      hx hS hCd hSC hR hG
  · rw [h1] at h
    obtain rfl := Option.some.inj h
    exact tNoTrig_spec (chainC search cert) (chainC_ok search cert) t b h1 hC hconst x S C ρ hx
      hS hCd hSC hR hG

/-- **`asinC0` is correct.** -/
lemma asinC0_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (asinC0 search cert) := by
  have hK := uDecideCon_ok _ (chainK_ok search cert)
  have hA : UOK (aDecideG (aTrigC search cert)) := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx
      hR hG ↦
    aDecideG_spec (aTrigC search cert)
      (fun t ans h _ _ _ _ _ _ _ _ _ _ hC' hc' x' S' C' ρ' hx' hS' hC'' hSC' hR' hG' ↦
        aTrigC_spec search cert t ans h hC' hc' x' S' C' ρ' hx' hS' hC'' hSC' hR' hG')
      e ans h hC hc x ρ hx hR hG
  have h1 : UOK (asinC1 search cert) := hK.orElse hA
  exact h1.orElse (sgnQDecide_ok _ h1)

/-- **`asinCDecide` is correct**, for every search and every certificate function: in every
differential field generated over its constants by `x` (`x′ = 1`) and the values of the nodes
of `e`. -/
theorem asinCDecide_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : asinCDecide search cert e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  have h0 := asinC0_ok search cert
  have hS : UOK (uDecideSqG (asinC0 search cert)) := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ
      hx hR hG ↦ uDecideSqG_spec _ h0 e ans h hC hc x ρ hx hR hG
  exact (h0.orElse hS) e ans h Kc E hC hconst x ρ hx hR hG

end Tool

/-! ### A sine or a cosine of `sin b` or `cos b` with the new deciders -/

/-- **`sin(sin b)`, `cos(cos b)`, …**: the change of variable `u = sin b` or `u = cos b`
(`ttRun`), then `stripG` and `chainC`. -/
def ttDecideC (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (sg : Bool) (α : ℚ) (e : TT) :
    Option Bool :=
  ttRun (fun w ↦ (stripG (chainC search cert) w).orElse fun _ ↦ chainC search cert w) sg α e

/-- **`ttDecideC` is correct.** -/
theorem ttDecideC_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [CharZero Kc] [CharZero E]
    (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (sg : Bool) (α : ℚ) (e : TT)
    (ans : Bool) (h : ttDecideC search cert sg α e = some ans)
    [Differential E] [DifferentialAlgebra Kc E]
    (hC : ∀ c : Kc, c′ = 0) (x S₁ C₁ S₂ C₂ : E) (hx : x′ = 1)
    (hS₁ : S₁′ = (α : E) * C₁) (hC₁ : C₁′ = -((α : E) * S₁)) (hSC₁ : S₁ ^ 2 + C₁ ^ 2 = 1)
    (hS₂ : S₂′ = (if sg then S₁ else C₁)′ * C₂) (hC₂ : C₂′ = -((if sg then S₁ else C₁)′ * S₂))
    (hSC₂ : S₂ ^ 2 + C₂ ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc ({x, S₁, C₁, S₂, C₂} : Set E)) :
    ans = true ↔ HasElementaryIntegral (TT.val x S₁ C₁ S₂ C₂ e) :=
  ttRun_spec _ ((stripG_spec _ (chainC_ok search cert)).orElse (chainC_ok search cert)) sg α e
    ans h hC x S₁ C₁ S₂ C₂ hx hS₁ hC₁ hSC₁ hS₂ hC₂ hSC₂ hG

end Uni
