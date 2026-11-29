import RischTragerBronstein.Mixed.Complete0
import RischTragerBronstein.Mixed.UnifiedKK

/-!
# Several constants in the total decision: `ℚ(κ)(λ)` and `ℚ(κ₁, κ₂)`

`Mixed/Complete0.lean` proves the totality of `uDecide0` and `tDecide` on classes with **one**
constant beyond `ℚ` (an algebraic `κ = ⁿ√c` with `kⁿ − c` irreducible, or `λ = log c`). This
file adds two constant fields:

* `ℚ(κ)(λ)` (`Mixed/UnifiedLogK.lean`, `kLDecide`, `tDecideKL`): a root of a rational number,
  the logarithm of a rational number and two exponentials — `2ˣ sin x`, `3ˣ cos(x)/x²` read
  through `exp(i x)`. `klClass e`: the checks of `runExpExpKL` with **one** factor of `kⁿ − c`
  (irreducible), the decision left out; **`kLDecide_total`**, and `tClassKL`,
  **`tDecideKL_total`**.
* `ℚ(κ₁, κ₂)` (`Mixed/UnifiedKK.lean`, `kkDecide`, `tDecideKK`): two roots of rational numbers
  and one or two exponentials — `exp(√2 x)/(x + √3)`, `sin(x)/(x² + √2)`, `exp(√2 x) sin(x)/x`.
  `kkClass e`: the certificate of the primitive element found by `kkSearch` passes `kkCheck`
  and the other checks of the run; **`kkDecide_total`**, and `tClassKK`, **`tDecideKK_total`**.

Then **`Problem0.decideClassK_spec`**: on the class `Problem0.clsK` (the class `Problem0.cls`
of `Mixed/Complete0.lean`, or a unified expression in `klClass` or `kkClass`, or an expression
with the sines and cosines of `b` in `tClassKL` or `tClassKK`), the total decision
`Problem0.decideClassK` is `true` exactly when the value has an elementary integral, in every
model whose fields lie in `Type` (as `Problem0.decideClass_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### `ℚ(κ)(λ)`: a root, a logarithm and two exponentials -/

/-- The checks of `expExpKLFor`. -/
def expExpKLForOK (f : CPoly ℚ) (n : ℕ) (c d : ℚ) (arg₁ arg₂ : UE) (e : UE) : Bool :=
  if hf : Kron.irredQ f = true then
    haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
    match polyKL f (.root n (.cst c)) (.log (.cst d)) arg₁,
        polyKL f (.root n (.cst c)) (.log (.cst d)) arg₂ with
    | some a₁, some a =>
      if trim (CPoly.deriv a₁) = [] then false
      else if trim (CPoly.deriv a) = [] then false
      else if Tower.expIndZCheck (ratTestKL f) a₁ a then
        (toMEkl2 (.root n (.cst c)) (.log (.cst d)) (.exp arg₁) (.exp arg₂) e).isSome
      else false
    | _, _ => false
  else false

theorem expExpKLFor_isSome (f : CPoly ℚ) (n : ℕ) (c d : ℚ) (arg₁ arg₂ : UE) (e : UE)
    (h : expExpKLForOK f n c d arg₁ arg₂ e = true) :
    (expExpKLFor f n c d arg₁ arg₂ e).isSome = true := by
  unfold expExpKLForOK at h
  unfold expExpKLFor
  by_cases hf : Kron.irredQ f = true
  · rw [dif_pos hf] at h ⊢
    split at h
    · next a₁ a ha₁ ha =>
      rw [ha₁, Option.bind_some, ha, Option.bind_some]
      split_ifs at h ⊢
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
      rw [ht]
      rfl
    · cases h
  · rw [dif_neg hf] at h
    cases h

/-- The checks of `runExpExpKL`, with one factor of `kⁿ − c`. -/
def clsKL (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c d : ℚ) (arg₁ arg₂ : UE) (e : UE) : Bool :=
  (nodesIn e [.root n (.cst c), .log (.cst d), .exp arg₁, .exp arg₂] && decide (0 < n) &&
      decide (d ≠ 1) &&
      isZero (CPoly.sub (CPoly.smul s (fs.foldl CPoly.mul [1])) (powSubC n c))) &&
    match fs with
    | [f₀] => expExpKLForOK f₀ n c d arg₁ arg₂ e
    | _ => false

theorem runExpExpKL_isSome (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c d : ℚ) (arg₁ arg₂ : UE)
    (e : UE) (h : clsKL fs s n c d arg₁ arg₂ e = true) :
    (runExpExpKL fs s n c d arg₁ arg₂ e).isSome = true := by
  unfold clsKL at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, h⟩ := h
  unfold runExpExpKL
  rw [if_pos hc]
  match fs, h with
  | [f₀], h =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (expExpKLFor_isSome f₀ n c d arg₁ arg₂ e h)
    simp only
    rw [hb]
    rfl

/-- `kLDecide`, with the readings of the nodes named. -/
def kLDecide' (e : UE) : Option Bool :=
  match nsRoots e.nodes.eraseDups, nsLogs e.nodes.eraseDups, nsExps e.nodes.eraseDups with
  | [(n, c)], [d], [a₁, a₂] =>
    if e.nodes.eraseDups.length = 4 then
      (runExpExpKL (autoK n c).1 (autoK n c).2 n c d a₁ a₂ e).orElse fun _ ↦
        runExpExpKL (autoK n c).1 (autoK n c).2 n c d a₂ a₁ e
    else none
  | _, _, _ => none

lemma kLDecide_eq (e : UE) : kLDecide e = kLDecide' e := rfl

/-- **The class of `kLDecide`**: the checks of `runExpExpKL` (one irreducible factor of
`kⁿ − c`) for one of the two orders of the exponentials. -/
def klClass (e : UE) : Bool :=
  match nsRoots e.nodes.eraseDups, nsLogs e.nodes.eraseDups, nsExps e.nodes.eraseDups with
  | [(n, c)], [d], [a₁, a₂] =>
    if e.nodes.eraseDups.length = 4 then
      clsKL (autoK n c).1 (autoK n c).2 n c d a₁ a₂ e ||
        clsKL (autoK n c).1 (autoK n c).2 n c d a₂ a₁ e
    else false
  | _, _, _ => false

/-- **`kLDecide` is total on its class.** -/
theorem kLDecide_total (e : UE) (h : klClass e = true) : (kLDecide e).isSome = true := by
  rw [kLDecide_eq]
  unfold klClass at h
  unfold kLDecide'
  split at h
  · next n c d a₁ a₂ h1 h2 h3 =>
    split_ifs at h ⊢
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact isSome_orElse_left (runExpExpKL_isSome _ _ _ _ _ _ _ e h)
    · exact isSome_orElse_right (runExpExpKL_isSome _ _ _ _ _ _ _ e h)
  · cases h

/-- **The class of `tDecideKL`**: the checks of the reading, and the reading in `klClass`. -/
def tClassKL (b : UE) (e : UT) : Bool := trigChk b e && klClass (e.read b)

/-- **`tDecideKL` is total on its class.** -/
theorem tDecideKL_total (b : UE) (e : UT) (h : tClassKL b e = true) :
    (tDecideKL b e).isSome = true := by
  unfold tClassKL at h
  rw [Bool.and_eq_true] at h
  unfold tDecideKL
  rw [show runTrigG kLDecide b e = kLDecide (e.read b) from if_pos h.1]
  exact kLDecide_total _ h.2

/-! ### `ℚ(κ₁, κ₂)`: two roots and one or two exponentials -/

/-- The checks of `expKKFor`. -/
def expKKForOK (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (M : CPoly ℚ) (t : ℚ) (r₁ r₂ : CPoly ℚ)
    (arg : UE) (e : UE) : Bool :=
  if hf : Kron.irredQ (powSubC n₁ c₁) = true then
    if hM : Kron.irredQ M = true then
      haveI : Fact (Irreducible (toPoly (powSubC n₁ c₁))) := ⟨Kron.irredQ_sound _ hf⟩
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      if kkCheck (powSubC n₁ c₁) M n₂ c₂ t r₁ r₂ then
        match polyC (kkCst n₁ c₁ n₂ c₂ (NFC.mk M r₁) (NFC.mk M r₂)) arg with
        | some a =>
          if trim (CPoly.deriv a) = [] then false
          else (toMEc (atomK1 n₁ c₁ n₂ c₂ arg) e).isSome
        | none => false
      else false
    else false
  else false

theorem expKKFor_isSome (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (M : CPoly ℚ) (t : ℚ)
    (r₁ r₂ : CPoly ℚ) (arg : UE) (e : UE) (h : expKKForOK n₁ c₁ n₂ c₂ M t r₁ r₂ arg e = true) :
    (expKKFor n₁ c₁ n₂ c₂ M t r₁ r₂ arg e).isSome = true := by
  unfold expKKForOK at h
  unfold expKKFor
  by_cases hf : Kron.irredQ (powSubC n₁ c₁) = true
  · rw [dif_pos hf] at h ⊢
    by_cases hM : Kron.irredQ M = true
    · rw [dif_pos hM] at h ⊢
      split_ifs at h ⊢ with hk
      split at h
      · next a ha =>
        rw [ha, Option.bind_some]
        split_ifs at h ⊢
        obtain ⟨tr, htr⟩ := Option.isSome_iff_exists.mp h
        rw [htr]
        rfl
      · cases h
    · rw [dif_neg hM] at h
      cases h
  · rw [dif_neg hf] at h
    cases h

/-- The checks of `runExpKK`. -/
def clsExpKK (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (M : CPoly ℚ) (t : ℚ) (r₁ r₂ : CPoly ℚ)
    (arg : UE) (e : UE) : Bool :=
  (nodesIn e [.root n₁ (.cst c₁), .root n₂ (.cst c₂), .exp arg] && decide (0 < n₁) &&
      decide (0 < n₂)) && expKKForOK n₁ c₁ n₂ c₂ M t r₁ r₂ arg e

theorem runExpKK_isSome (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (M : CPoly ℚ) (t : ℚ)
    (r₁ r₂ : CPoly ℚ) (arg : UE) (e : UE) (h : clsExpKK n₁ c₁ n₂ c₂ M t r₁ r₂ arg e = true) :
    (runExpKK n₁ c₁ n₂ c₂ M t r₁ r₂ arg e).isSome = true := by
  unfold clsExpKK at h
  rw [Bool.and_eq_true] at h
  unfold runExpKK
  rw [if_pos h.1]
  exact expKKFor_isSome n₁ c₁ n₂ c₂ M t r₁ r₂ arg e h.2

/-- The checks of `expExpKKFor`. -/
def expExpKKForOK (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (M : CPoly ℚ) (t : ℚ) (r₁ r₂ : CPoly ℚ)
    (arg₁ arg₂ : UE) (e : UE) : Bool :=
  if hf : Kron.irredQ (powSubC n₁ c₁) = true then
    if hM : Kron.irredQ M = true then
      haveI : Fact (Irreducible (toPoly (powSubC n₁ c₁))) := ⟨Kron.irredQ_sound _ hf⟩
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      if kkCheck (powSubC n₁ c₁) M n₂ c₂ t r₁ r₂ then
        match polyC (kkCst n₁ c₁ n₂ c₂ (NFC.mk M r₁) (NFC.mk M r₂)) arg₁,
            polyC (kkCst n₁ c₁ n₂ c₂ (NFC.mk M r₁) (NFC.mk M r₂)) arg₂ with
        | some a₁, some a =>
          if trim (CPoly.deriv a₁) = [] then false
          else if trim (CPoly.deriv a) = [] then false
          else if Tower.expIndZCheck (NFC.ratTest M) a₁ a then
            (toMEc (atomK2 n₁ c₁ n₂ c₂ arg₁ arg₂) e).isSome
          else false
        | _, _ => false
      else false
    else false
  else false

theorem expExpKKFor_isSome (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (M : CPoly ℚ) (t : ℚ)
    (r₁ r₂ : CPoly ℚ) (arg₁ arg₂ : UE) (e : UE)
    (h : expExpKKForOK n₁ c₁ n₂ c₂ M t r₁ r₂ arg₁ arg₂ e = true) :
    (expExpKKFor n₁ c₁ n₂ c₂ M t r₁ r₂ arg₁ arg₂ e).isSome = true := by
  unfold expExpKKForOK at h
  unfold expExpKKFor
  by_cases hf : Kron.irredQ (powSubC n₁ c₁) = true
  · rw [dif_pos hf] at h ⊢
    by_cases hM : Kron.irredQ M = true
    · rw [dif_pos hM] at h ⊢
      split_ifs at h ⊢ with hk
      split at h
      · next a₁ a ha₁ ha =>
        rw [ha₁, Option.bind_some, ha, Option.bind_some]
        split_ifs at h ⊢
        obtain ⟨tr, htr⟩ := Option.isSome_iff_exists.mp h
        rw [htr]
        rfl
      · cases h
    · rw [dif_neg hM] at h
      cases h
  · rw [dif_neg hf] at h
    cases h

/-- The checks of `runExpExpKK`. -/
def clsExpExpKK (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (M : CPoly ℚ) (t : ℚ) (r₁ r₂ : CPoly ℚ)
    (arg₁ arg₂ : UE) (e : UE) : Bool :=
  (nodesIn e [.root n₁ (.cst c₁), .root n₂ (.cst c₂), .exp arg₁, .exp arg₂] &&
      decide (0 < n₁) && decide (0 < n₂)) && expExpKKForOK n₁ c₁ n₂ c₂ M t r₁ r₂ arg₁ arg₂ e

theorem runExpExpKK_isSome (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (M : CPoly ℚ) (t : ℚ)
    (r₁ r₂ : CPoly ℚ) (arg₁ arg₂ : UE) (e : UE)
    (h : clsExpExpKK n₁ c₁ n₂ c₂ M t r₁ r₂ arg₁ arg₂ e = true) :
    (runExpExpKK n₁ c₁ n₂ c₂ M t r₁ r₂ arg₁ arg₂ e).isSome = true := by
  unfold clsExpExpKK at h
  rw [Bool.and_eq_true] at h
  unfold runExpExpKK
  rw [if_pos h.1]
  exact expExpKKFor_isSome n₁ c₁ n₂ c₂ M t r₁ r₂ arg₁ arg₂ e h.2

/-- **The class of `kkDecide`**: the certificate of the primitive element of `ℚ(κ₁, κ₂)` found
by `kkSearch` (a computation on the two constants) passes the checks of the run, for one of
the two orders of the exponentials. -/
def kkClass (e : UE) : Bool :=
  match nsRoots e.nodes.eraseDups, nsExps e.nodes.eraseDups with
  | [(n₁, c₁), (n₂, c₂)], [arg] =>
    if e.nodes.eraseDups.length = 3 then
      match kkCert n₁ c₁ n₂ c₂ with
      | some ((m₁, d₁), (m₂, d₂), M, t, r₁, r₂) => clsExpKK m₁ d₁ m₂ d₂ M t r₁ r₂ arg e
      | none => false
    else false
  | [(n₁, c₁), (n₂, c₂)], [arg₁, arg₂] =>
    if e.nodes.eraseDups.length = 4 then
      match kkCert n₁ c₁ n₂ c₂ with
      | some ((m₁, d₁), (m₂, d₂), M, t, r₁, r₂) =>
        clsExpExpKK m₁ d₁ m₂ d₂ M t r₁ r₂ arg₁ arg₂ e ||
          clsExpExpKK m₁ d₁ m₂ d₂ M t r₁ r₂ arg₂ arg₁ e
      | none => false
    else false
  | _, _ => false

/-- **`kkDecide` is total on its class.** -/
theorem kkDecide_total (e : UE) (h : kkClass e = true) : (kkDecide e).isSome = true := by
  unfold kkClass at h
  unfold kkDecide
  split at h
  · next n₁ c₁ n₂ c₂ arg h1 h2 =>
    rw [h1, h2]
    dsimp only
    split_ifs at h ⊢
    split at h
    · next m₁ d₁ m₂ d₂ M t r₁ r₂ hc =>
      rw [hc, Option.bind_some]
      exact runExpKK_isSome m₁ d₁ m₂ d₂ M t r₁ r₂ arg e h
    · cases h
  · next n₁ c₁ n₂ c₂ arg₁ arg₂ h1 h2 =>
    rw [h1, h2]
    dsimp only
    split_ifs at h ⊢
    split at h
    · next m₁ d₁ m₂ d₂ M t r₁ r₂ hc =>
      rw [hc, Option.bind_some]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · exact isSome_orElse_left (runExpExpKK_isSome m₁ d₁ m₂ d₂ M t r₁ r₂ arg₁ arg₂ e h)
      · exact isSome_orElse_right (runExpExpKK_isSome m₁ d₁ m₂ d₂ M t r₁ r₂ arg₂ arg₁ e h)
    · cases h
  · cases h

/-- **The class of `tDecideKK`**: the checks of the reading, and the reading in `kkClass`. -/
def tClassKK (b : UE) (e : UT) : Bool := trigChk b e && kkClass (e.read b)

/-- **`tDecideKK` is total on its class.** -/
theorem tDecideKK_total (b : UE) (e : UT) (h : tClassKK b e = true) :
    (tDecideKK b e).isSome = true := by
  unfold tClassKK at h
  rw [Bool.and_eq_true] at h
  unfold tDecideKK
  rw [show runTrigG kkDecide b e = kkDecide (e.read b) from if_pos h.1]
  exact kkDecide_total _ h.2

/-! ### The extended class of `Problem0` -/

namespace Problem0

/-- The extra class: a unified expression in `klClass` or `kkClass`, an expression with the
sines and cosines of `b` in `tClassKL` or `tClassKK`. -/
def clsKX : Problem0 → Bool
  | .of (.uni e) => klClass e || kkClass e
  | .of _ => false
  | .trigB b e => tClassKL b e || tClassKK b e

/-- The extra decision. -/
def runKX : Problem0 → Option Bool
  | .of (.uni e) => (kLDecide e).orElse fun _ ↦ kkDecide e
  | .of _ => none
  | .trigB b e => (tDecideKL b e).orElse fun _ ↦ tDecideKK b e

/-- **The extended class** (a decidable check on the input): `Problem0.cls`, or the classes
over `ℚ(κ)(λ)` and `ℚ(κ₁, κ₂)`. -/
def clsK (p : Problem0) : Bool := p.cls || clsKX p

/-- The decision with `none` outside the class: the decision of `Problem0` first. -/
def runK (p : Problem0) : Option Bool := p.run.orElse fun _ ↦ runKX p

theorem runKX_total (p : Problem0) (h : clsKX p = true) : (runKX p).isSome = true := by
  match p, h with
  | .of (.uni e), h =>
    simp only [clsKX, Bool.or_eq_true] at h
    simp only [runKX]
    rcases h with h | h
    · exact isSome_orElse_left (kLDecide_total e h)
    · exact isSome_orElse_right (kkDecide_total e h)
  | .trigB b e, h =>
    simp only [clsKX, Bool.or_eq_true] at h
    simp only [runKX]
    rcases h with h | h
    · exact isSome_orElse_left (tDecideKL_total b e h)
    · exact isSome_orElse_right (tDecideKK_total b e h)

theorem runK_total (p : Problem0) (h : p.clsK = true) : p.runK.isSome = true := by
  simp only [clsK, Bool.or_eq_true] at h
  simp only [runK]
  rcases h with h | h
  · exact isSome_orElse_left (p.run_total h)
  · exact isSome_orElse_right (runKX_total p h)

/-- **The total decision on the extended class**: `elementary` (`true`) or `not elementary`
(`false`). No bound, no certificate argument, no `Option`. -/
def decideClassK (p : Problem0) (h : p.clsK = true) : Bool := p.runK.get (p.runK_total h)

/-- **Every answer of `Problem0.run` is the decision**, in every model in `Type` (the class is
not needed for correctness). -/
theorem run_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (p : Problem0) (ans : Bool) (hs : p.run = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    ans = true ↔ HasElementaryIntegral v := by
  cases p with
  | of p =>
    simp only [run] at hs
    rcases orElse_eq_some hs with hs | hs
    · exact Problem.run_spec p _ hs hC hconst v hv
    · cases p with
      | uni e =>
        obtain ⟨x, ρ, hx, hR, hG, rfl⟩ := hv
        exact uDecide0_spec e _ hs hC hconst x ρ hx hR hG
      | trig e => cases hs
      | curve F e => cases hs
  | trigB b e =>
    obtain ⟨x, S, C, ρ, hx, hR, hS, hCd, hSC, hG, rfl⟩ := hv
    exact tDecide_spec b e _ hs hC x ρ S C hx hR hS hCd hSC hG

/-- **Every answer of `runKX` is the decision**, in every model in `Type`. -/
theorem runKX_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (p : Problem0) (ans : Bool) (hs : runKX p = some ans) (hC : ∀ c : Kc, c′ = 0)
    (v : E) (hv : p.Model Kc E v) :
    ans = true ↔ HasElementaryIntegral v := by
  match p, hs, hv with
  | .of (.uni e), hs, hv =>
    obtain ⟨x, ρ, hx, hR, hG, rfl⟩ := hv
    simp only [runKX] at hs
    rcases orElse_eq_some hs with hs | hs
    · exact kLDecide_spec e _ hs hC x ρ hx hR hG
    · exact kkDecide_spec e _ hs hC x ρ hx hR hG
  | .trigB b e, hs, hv =>
    obtain ⟨x, S, C, ρ, hx, hR, hS, hCd, hSC, hG, rfl⟩ := hv
    simp only [runKX] at hs
    rcases orElse_eq_some hs with hs | hs
    · exact tDecideKL_spec b e _ hs hC x ρ S C hx hR hS hCd hSC hG
    · exact tDecideKK_spec b e _ hs hC x ρ S C hx hR hS hCd hSC hG

/-- **The completeness theorem on the extended class, in universe `Type`**: in every model
whose fields lie in `Type`, the total decision is `true` exactly when the value has an
elementary integral. -/
theorem decideClassK_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (p : Problem0) (h : p.clsK = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    p.decideClassK h = true ↔ HasElementaryIntegral v := by
  have hs : p.runK = some (p.decideClassK h) := (Option.some_get _).symm
  simp only [runK] at hs
  rcases orElse_eq_some hs with hs | hs
  · exact run_spec p _ hs hC hconst v hv
  · exact runKX_spec p _ hs hC v hv

/-- **On the class of `Problem0`** the new decision is the old one. -/
theorem decideClassK_eq (p : Problem0) (hp : p.cls = true) (h : p.clsK = true) :
    p.decideClassK h = p.decideClass hp := by
  have h1 : p.runK = some (p.decideClassK h) := (Option.some_get _).symm
  have h2 : p.run = some (p.decideClass hp) := (Option.some_get _).symm
  simp only [runK, h2] at h1
  exact (Option.some.inj h1).symm

/-- The extended class is decidable. -/
instance : DecidablePred fun p : Problem0 ↦ p.clsK = true := fun _ ↦ inferInstance

end Problem0

end Uni
