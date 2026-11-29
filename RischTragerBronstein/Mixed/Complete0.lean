import RischTragerBronstein.Mixed.Complete
import RischTragerBronstein.Mixed.UnifiedTrig

/-!
# Algebraic constants, arctangents and sines in the total decision

`Mixed/Complete.lean` assembles the total decision `Problem.decideClass` on the class
`Problem.cls`. This file adds the classes of `uDecide0` (algebraic constants `ⁿ√c` with
exponentials, primitives, `atan`) and of `tDecide` (sines and cosines of the multiples of one
argument `b`, read through `exp(i b)`, `i = root(−1, 2)`):

* `cls0 c e` — the conjunction of the checks of the run `uRun0 c e`, with the decisions
  themselves (`Tower.decideExp`, `decideExpExp`, `decidePrim`, `decide3`, all `Bool`-valued)
  left out: the class is a check on the expression and on the certificate, not a run of the
  integrator. For a root `κ = ⁿ√c` the certificate must be a factorisation of `kⁿ − c` with
  **one** factor (certified irreducible by `Kron.irredQ` inside the run): when `kⁿ − c` is
  reducible the answers on the factors may differ — the answer then depends on which root
  realizes the node — and `none` is the right answer there.
* **`uRun0_total`**: `cls0 c e = true → (uRun0 c e).isSome = true`.
* `uClass0 e` — the class of the certificate that `uAuto0` (or the constant-factor reduction
  `autoConstMul`) reads from `e`; **`uDecide0_total`**.
* `tClass0 b e` — the checks of `runTrigG` and `uClass0` on the reading; **`tDecide_total`**.
* `Problem0` — `Problem` plus the expressions with the sines and cosines of the multiples of
  one argument; **`Problem0.decideClass_spec`**: on `Problem0.cls`, the total decision is the
  decision in every model **whose fields lie in `Type`** (the universe of `uDecide0_spec` and
  `tDecide_spec`: `Tower.decideExp_spec` and the other decisions over a number field compare
  fields of one universe); **`Problem0.decideClass_spec_univ`**: on the old class `Problem.cls`
  the new decision is the old one, so the statement there holds in every universe.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### The checks of each run of `uRun0` -/

/-- The checks of `expKFor`. -/
def expKForOK (f : CPoly ℚ) (n : ℕ) (c : ℚ) (arg : UE) (e : UE) : Bool :=
  if hf : Kron.irredQ f = true then
    haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
    match polyK f (.root n (.cst c)) arg with
    | some a =>
      if trim (CPoly.deriv a) = [] then false
      else (toMEk (.root n (.cst c)) (.exp arg) e).isSome
    | none => false
  else false

theorem expKFor_isSome (f : CPoly ℚ) (n : ℕ) (c : ℚ) (arg : UE) (e : UE)
    (h : expKForOK f n c arg e = true) : (expKFor f n c arg e).isSome = true := by
  unfold expKForOK at h
  unfold expKFor
  by_cases hf : Kron.irredQ f = true
  · rw [dif_pos hf] at h ⊢
    split at h
    · next a ha =>
      rw [ha, Option.bind_some]
      split_ifs at h ⊢ with hda
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
      rw [ht]
      rfl
    · cases h
  · rw [dif_neg hf] at h
    cases h

/-- The checks of `expExpKFor`. -/
def expExpKForOK (f : CPoly ℚ) (n : ℕ) (c : ℚ) (arg₁ arg₂ : UE) (e : UE) : Bool :=
  if hf : Kron.irredQ f = true then
    haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
    match polyK f (.root n (.cst c)) arg₁, polyK f (.root n (.cst c)) arg₂ with
    | some a₁, some a =>
      if trim (CPoly.deriv a₁) = [] then false
      else if trim (CPoly.deriv a) = [] then false
      else if Tower.expIndZNF f a₁ a then
        (toMEk2 (.root n (.cst c)) (.exp arg₁) (.exp arg₂) e).isSome
      else false
    | _, _ => false
  else false

theorem expExpKFor_isSome (f : CPoly ℚ) (n : ℕ) (c : ℚ) (arg₁ arg₂ : UE) (e : UE)
    (h : expExpKForOK f n c arg₁ arg₂ e = true) :
    (expExpKFor f n c arg₁ arg₂ e).isSome = true := by
  unfold expExpKForOK at h
  unfold expExpKFor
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

/-- The checks of `expPrimKFor`. -/
def expPrimKForOK (f : CPoly ℚ) (n : ℕ) (c : ℚ) (isA : Bool) (u : UE) (En Ed : CPoly ℚ)
    (arg : UE) (e : UE) : Bool :=
  if hf : Kron.irredQ f = true then
    haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
    match polyK f (.root n (.cst c)) arg with
    | some a =>
      (Tower.Tower3Spec.expPrim (castNF f En) (castNF f Ed)
          (CPoly.integrateRational (castNF f En) (castNF f Ed)) a).certs &&
        (toMEkp (.root n (.cst c)) (primNode isA u) (.exp arg) e).isSome
    | none => false
  else false

theorem expPrimKFor_isSome (f : CPoly ℚ) (n : ℕ) (c : ℚ) (isA : Bool) (u : UE)
    (En Ed : CPoly ℚ) (arg : UE) (e : UE) (h : expPrimKForOK f n c isA u En Ed arg e = true) :
    (expPrimKFor f n c isA u En Ed arg e).isSome = true := by
  unfold expPrimKForOK at h
  unfold expPrimKFor
  by_cases hf : Kron.irredQ f = true
  · rw [dif_pos hf] at h ⊢
    split at h
    · next a ha =>
      rw [ha, Option.bind_some]
      rw [Bool.and_eq_true] at h
      rw [if_pos h.1, Option.isSome_map]
      exact h.2
    · cases h
  · rw [dif_neg hf] at h
    cases h

/-- The checks of `logExpKFor`. -/
def logExpKForOK (f : CPoly ℚ) (n : ℕ) (c : ℚ) (arg : UE) (e : UE) : Bool :=
  if hf : Kron.irredQ f = true then
    haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
    match polyKu f (.root n (.cst c)) (.log .x) arg with
    | some a =>
      if trim (CPoly.deriv a) = [] then false
      else if Tower.expIndZNF f [0, 1] a then
        (toMEu (.root n (.cst c)) (.log .x) (.exp arg) e).isSome
      else false
    | none => false
  else false

theorem logExpKFor_isSome (f : CPoly ℚ) (n : ℕ) (c : ℚ) (arg : UE) (e : UE)
    (h : logExpKForOK f n c arg e = true) : (logExpKFor f n c arg e).isSome = true := by
  unfold logExpKForOK at h
  unfold logExpKFor
  by_cases hf : Kron.irredQ f = true
  · rw [dif_pos hf] at h ⊢
    split at h
    · next a ha =>
      rw [ha, Option.bind_some]
      split_ifs at h ⊢
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
      rw [ht]
      rfl
    · cases h
  · rw [dif_neg hf] at h
    cases h

/-- The factorisation `kⁿ − c = s ∏ fs` with the checks of the runs over number fields. -/
def factChk (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) : Bool :=
  decide (0 < n) && isZero (CPoly.sub (CPoly.smul s (fs.foldl CPoly.mul [1])) (powSubC n c))

/-- The checks of `runAtan`. -/
def atanOK (u : UE) (En Ed : CPoly ℚ) (e : UE) : Bool :=
  nodesIn e [.atan u] &&
    match ratOf u with
    | some ND =>
      (toMEat u e).isSome &&
        (CPoly.rationalCheck En Ed (CPoly.integrateRational En Ed) &&
          !isZero (CPoly.integrateRational En Ed).r && !isZero Ed &&
          isZero (CPoly.sub
            (CPoly.mul En (CPoly.add (CPoly.mul ND.1 ND.1) (CPoly.mul ND.2 ND.2)))
            (CPoly.mul Ed (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
              (CPoly.mul ND.1 (CPoly.deriv ND.2))))))
    | none => false

theorem runAtan_isSome (u : UE) (En Ed : CPoly ℚ) (e : UE) (h : atanOK u En Ed e = true) :
    (runAtan u En Ed e).isSome = true := by
  unfold atanOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hN, h⟩ := h
  unfold runAtan
  rw [if_pos hN]
  rcases hND : ratOf u with _ | ND
  · rw [hND] at h; cases h
  rw [hND] at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨ht, hc⟩ := h
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ht
  rw [Option.bind_some, ht, Option.bind_some, if_pos hc]
  rfl

/-- The checks of `runPrim2`. -/
def prim2OK (isA₁ : Bool) (u₁ : UE) (isA₂ : Bool) (u₂ : UE) (En₁ Ed₁ En₂ Ed₂ : CPoly ℚ)
    (e : UE) : Bool :=
  (nodesIn e [primNode isA₁ u₁, primNode isA₂ u₂] && primChk isA₁ u₁ En₁ Ed₁ &&
      primChk isA₂ u₂ En₂ Ed₂ &&
      (Tower.Tower3Spec.prim2 En₁ Ed₁ En₂ Ed₂ (CPoly.integrateRational En₁ Ed₁)
        (CPoly.integrateRational En₂ Ed₂)).certs) &&
    (toMEnn (primNode isA₁ u₁) (primNode isA₂ u₂) e).isSome

theorem runPrim2_isSome (isA₁ : Bool) (u₁ : UE) (isA₂ : Bool) (u₂ : UE)
    (En₁ Ed₁ En₂ Ed₂ : CPoly ℚ) (e : UE) (h : prim2OK isA₁ u₁ isA₂ u₂ En₁ Ed₁ En₂ Ed₂ e = true) :
    (runPrim2 isA₁ u₁ isA₂ u₂ En₁ Ed₁ En₂ Ed₂ e).isSome = true := by
  unfold prim2OK at h
  rw [Bool.and_eq_true] at h
  unfold runPrim2
  rw [if_pos h.1, Option.isSome_map]
  exact h.2

/-- The checks of `runExpPrim`. -/
def expPrimOK (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (a : UE) (e : UE) : Bool :=
  (nodesIn e [primNode isA u, .exp a] && primChk isA u En Ed) &&
    match polyOf a with
    | some ap =>
      (Tower.Tower3Spec.expPrim En Ed (CPoly.integrateRational En Ed) ap).certs &&
        (toMEnn (primNode isA u) (.exp a) e).isSome
    | none => false

theorem runExpPrim_isSome (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (a : UE) (e : UE)
    (h : expPrimOK isA u En Ed a e = true) : (runExpPrim isA u En Ed a e).isSome = true := by
  unfold expPrimOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hN, h⟩ := h
  unfold runExpPrim
  rw [if_pos hN]
  rcases hp : polyOf a with _ | ap
  · rw [hp] at h; cases h
  rw [hp] at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  rw [Option.bind_some, if_pos h.1, Option.isSome_map]
  exact h.2

/-- The checks of `runExpL`. -/
def expLOK (c : ℚ) (arg : UE) (e : UE) : Bool :=
  (nodesIn e [.log (.cst c), .exp arg] && decide (c ≠ 1)) &&
    match polyL (.log (.cst c)) arg with
    | some a =>
      if trim (CPoly.deriv a) = [] then false
      else (toMEnn (.exp arg) (.log (.cst c)) e).isSome
    | none => false

theorem runExpL_isSome (c : ℚ) (arg : UE) (e : UE) (h : expLOK c arg e = true) :
    (runExpL c arg e).isSome = true := by
  unfold expLOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hN, h⟩ := h
  unfold runExpL
  rw [if_pos hN]
  rcases hp : polyL (.log (.cst c)) arg with _ | a
  · rw [hp] at h; cases h
  rw [hp] at h
  dsimp only at h
  rw [Option.bind_some]
  split_ifs at h ⊢
  rw [Option.isSome_map]
  exact h

/-- The checks of `runConstMul`: a non-zero constant factor, and the class of the certificate
on the other factor. -/
def constMulOK (c : UCert) (e : UE) : Bool :=
  match e with
  | .mul a b =>
    if constE a && constNZ a then c.cls b
    else if constE b && constNZ b then c.cls a
    else false
  | _ => false

theorem runConstMul_isSome (c : UCert) (e : UE) (h : constMulOK c e = true) :
    (runConstMul c e).isSome = true := by
  cases e with
  | mul a b =>
    unfold constMulOK at h
    unfold runConstMul
    dsimp only at h ⊢
    split_ifs at h ⊢
    · exact uRun_total c b h
    · exact uRun_total c a h
  | x => cases h
  | cst q => cases h
  | add a b => cases h
  | neg a => cases h
  | inv a => cases h
  | root n a => cases h
  | exp a => cases h
  | log a => cases h
  | atan a => cases h

/-! ### The class of a certificate of `uRun0` and the totality -/

/-- **The class of a certificate of `uRun0`**: the checks of its run, the decisions left out.
For a root `ⁿ√c` the factorisation must have one factor. -/
def cls0 : UCert0 → UE → Bool
  | .base c, e => c.cls e
  | .ratK, e => ratKE e
  | .expK fs s n c arg, e =>
    (nodesIn e [.root n (.cst c), .exp arg] && factChk fs s n c) &&
      match fs with
      | [f₀] => expKForOK f₀ n c arg e
      | _ => false
  | .expExpK fs s n c arg₁ arg₂, e =>
    (nodesIn e [.root n (.cst c), .exp arg₁, .exp arg₂] && factChk fs s n c) &&
      match fs with
      | [f₀] => expExpKForOK f₀ n c arg₁ arg₂ e
      | _ => false
  | .atanPrim u En Ed, e => atanOK u En Ed e
  | .prim2 isA₁ u₁ isA₂ u₂ En₁ Ed₁ En₂ Ed₂, e => prim2OK isA₁ u₁ isA₂ u₂ En₁ Ed₁ En₂ Ed₂ e
  | .expPrim isA u En Ed a, e => expPrimOK isA u En Ed a e
  | .expL c arg, e => expLOK c arg e
  | .logExpK fs s n c arg, e =>
    (nodesIn e [.root n (.cst c), .log .x, .exp arg] && factChk fs s n c) &&
      match fs with
      | [f₀] => logExpKForOK f₀ n c arg e
      | _ => false
  | .constMul c, e => constMulOK c e
  | .expPrimK fs s n c isA u En Ed arg, e =>
    (nodesIn e [.root n (.cst c), primNode isA u, .exp arg] && decide (0 < n) &&
        primChk isA u En Ed &&
        isZero (CPoly.sub (CPoly.smul s (fs.foldl CPoly.mul [1])) (powSubC n c))) &&
      match fs with
      | [f₀] => expPrimKForOK f₀ n c isA u En Ed arg e
      | _ => false

/-- One factor: the answer of the run is the answer for that factor. -/
lemma bind_single {o : Option Bool} {p : Bool → CPoly ℚ → Bool} (h : o.isSome = true) :
    (o.bind fun b ↦ if ([] : List (CPoly ℚ)).all (p b) then some b else none).isSome = true := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  rw [hb]
  rfl

/-- **Totality of `uRun0`**: on the class of its certificate, the run answers — and the answer
is the decision (`uRun0_spec`). -/
theorem uRun0_total (c : UCert0) (e : UE) (h : cls0 c e = true) : (uRun0 c e).isSome = true := by
  cases c with
  | base c => exact uRun_total c e h
  | ratK =>
    change (runRatK e).isSome = true
    unfold runRatK
    rw [if_pos (show ratKE e = true from h)]
    rfl
  | expK fs s n c arg =>
    simp only [cls0, Bool.and_eq_true] at h
    obtain ⟨⟨hN, hf⟩, h⟩ := h
    simp only [factChk, Bool.and_eq_true] at hf
    change (runExpK fs s n c arg e).isSome = true
    unfold runExpK
    rw [if_pos (by simp only [Bool.and_eq_true]; exact ⟨⟨hN, hf.1⟩, hf.2⟩)]
    match fs, h with
    | [f₀], h => exact bind_single (expKFor_isSome f₀ n c arg e h)
  | expExpK fs s n c arg₁ arg₂ =>
    simp only [cls0, Bool.and_eq_true] at h
    obtain ⟨⟨hN, hf⟩, h⟩ := h
    simp only [factChk, Bool.and_eq_true] at hf
    change (runExpExpK fs s n c arg₁ arg₂ e).isSome = true
    unfold runExpExpK
    rw [if_pos (by simp only [Bool.and_eq_true]; exact ⟨⟨hN, hf.1⟩, hf.2⟩)]
    match fs, h with
    | [f₀], h => exact bind_single (expExpKFor_isSome f₀ n c arg₁ arg₂ e h)
  | atanPrim u En Ed => exact runAtan_isSome u En Ed e h
  | prim2 isA₁ u₁ isA₂ u₂ En₁ Ed₁ En₂ Ed₂ =>
    exact runPrim2_isSome isA₁ u₁ isA₂ u₂ En₁ Ed₁ En₂ Ed₂ e h
  | expPrim isA u En Ed a => exact runExpPrim_isSome isA u En Ed a e h
  | expL c arg => exact runExpL_isSome c arg e h
  | logExpK fs s n c arg =>
    simp only [cls0, Bool.and_eq_true] at h
    obtain ⟨⟨hN, hf⟩, h⟩ := h
    simp only [factChk, Bool.and_eq_true] at hf
    change (runLogExpK fs s n c arg e).isSome = true
    unfold runLogExpK
    rw [if_pos (by simp only [Bool.and_eq_true]; exact ⟨⟨hN, hf.1⟩, hf.2⟩)]
    match fs, h with
    | [f₀], h => exact bind_single (logExpKFor_isSome f₀ n c arg e h)
  | constMul c => exact runConstMul_isSome c e h
  | expPrimK fs s n c isA u En Ed arg =>
    simp only [cls0] at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, h⟩ := h
    change (runExpPrimK fs s n c isA u En Ed arg e).isSome = true
    unfold runExpPrimK
    rw [if_pos hc]
    match fs, h with
    | [f₀], h => exact bind_single (expPrimKFor_isSome f₀ n c isA u En Ed arg e h)

/-! ### The class of `uDecide0` -/

/-- **The class of `uDecide0`**: the class of the certificate that `uAuto0` reads from the
expression, or of the certificate of the constant-factor reduction. -/
def uClass0 (e : UE) : Bool :=
  (match uAuto0 e with
    | some c => cls0 c e
    | none => false) ||
  (match autoConstMul e with
    | some c => cls0 c e
    | none => false)

/-- **`uDecide0` is total on its class.** -/
theorem uDecide0_total (e : UE) (h : uClass0 e = true) : (uDecide0 e).isSome = true := by
  unfold uClass0 at h
  unfold uDecide0
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · refine isSome_orElse_left ?_
    rcases hc : uAuto0 e with _ | c
    · rw [hc] at h; cases h
    · rw [hc] at h
      rw [Option.bind_some]
      exact uRun0_total c e h
  · refine isSome_orElse_right ?_
    rcases hc : autoConstMul e with _ | c
    · rw [hc] at h; cases h
    · rw [hc] at h
      rw [Option.bind_some]
      exact uRun0_total c e h

/-! ### Sines and cosines of the multiples of one argument -/

/-- The checks of `runTrigG`: the nodes `i`, `exp(i b)` of the reading are new, and `exp(i b)`
occurs. -/
def trigChk (b : UE) (e : UT) : Bool :=
  decide (UT.kap ∉ (e.shadow b).nodes) && decide (UT.tau b ∉ (e.shadow b).nodes) &&
    decide (UT.tau b ∈ (e.read b).nodes)

/-- **The class of `tDecide`**: the checks of the reading, and the reading in `uClass0`. -/
def tClass0 (b : UE) (e : UT) : Bool := trigChk b e && uClass0 (e.read b)

lemma runTrig_eq (c : UCert0) (b : UE) (e : UT) (h : trigChk b e = true) :
    runTrig c b e = uRun0 c (e.read b) := by
  unfold runTrig runTrigG
  exact if_pos h

/-- **`tDecide` is total on its class.** -/
theorem tDecide_total (b : UE) (e : UT) (h : tClass0 b e = true) : (tDecide b e).isSome = true := by
  unfold tClass0 at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hchk, h⟩ := h
  unfold uClass0 at h
  unfold tDecide
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · refine isSome_orElse_left ?_
    rcases hc : uAuto0 (e.read b) with _ | c
    · rw [hc] at h; cases h
    · rw [hc] at h
      rw [Option.bind_some, runTrig_eq c b e hchk]
      exact uRun0_total c _ h
  · refine isSome_orElse_right ?_
    rcases hc : autoConstMul (e.read b) with _ | c
    · rw [hc] at h; cases h
    · rw [hc] at h
      rw [Option.bind_some, runTrig_eq c b e hchk]
      exact uRun0_total c _ h

/-! ### One input type, one class, one function, one theorem — with algebraic constants -/

/-- **Every answer of `Problem.run` is the decision**, in every model, in every universe
(the class is not needed for correctness). -/
theorem Problem.run_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (p : Problem) (ans : Bool) (hs : p.run = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    ans = true ↔ HasElementaryIntegral v := by
  cases p with
  | uni e =>
    obtain ⟨x, ρ, hx, hR, hG, rfl⟩ := hv
    exact uDecideC_spec e _ hs hC hconst x ρ hx hR hG
  | trig e =>
    obtain ⟨x, S, C, ρ, hx, hS, hCd, hSC, hR, hG, rfl⟩ := hv
    exact tDecideC_spec e _ hs hC hconst x S C ρ hx hS hCd hSC hR hG
  | curve F e =>
    obtain ⟨x, y, hx, hy, hgen, rfl⟩ := hv
    exact decideCurve_spec F e _ hs hC hconst x y hx hy hgen


/-- **An integration problem**: a problem of `Problem` (a unified expression, a trigonometric
expression in `x`, `sin x`, `cos x`, or a rational expression on a curve), or an expression
with the sines and the cosines of the multiples of one argument `b` (`UT`). -/
inductive Problem0
  | of (p : Problem)
  | trigB (b : UE) (e : UT)

namespace Problem0

/-- The extra class of a problem of `Problem`: a unified expression in `uClass0`. -/
def cls0X : Problem → Bool
  | .uni e => uClass0 e
  | _ => false

/-- The extra decision of a problem of `Problem`: `uDecide0` on a unified expression. -/
def run0X : Problem → Option Bool
  | .uni e => uDecide0 e
  | _ => none

/-- **The class decided totally** (a decidable check on the input): `Problem.cls`, a unified
expression in `uClass0`, or an expression with sines and cosines of `b` in `tClass0`. -/
def cls : Problem0 → Bool
  | .of p => p.cls || cls0X p
  | .trigB b e => tClass0 b e

/-- The decision with `none` outside the class: the decision of `Problem` first. -/
def run : Problem0 → Option Bool
  | .of p => p.run.orElse fun _ ↦ run0X p
  | .trigB b e => tDecide b e

theorem run_total (p : Problem0) (h : p.cls = true) : p.run.isSome = true := by
  cases p with
  | of p =>
    simp only [cls, Bool.or_eq_true] at h
    simp only [run]
    rcases h with h | h
    · exact isSome_orElse_left (p.run_total h)
    · refine isSome_orElse_right ?_
      cases p with
      | uni e => exact uDecide0_total e h
      | trig e => cases h
      | curve F e => cases h
  | trigB b e => exact tDecide_total b e h

/-- **The total decision**: on the class, `elementary` (`true`) or `not elementary` (`false`).
No bound, no certificate, no search, no `Option`. -/
def decideClass (p : Problem0) (h : p.cls = true) : Bool := p.run.get (p.run_total h)

/-- **The models of a problem**: those of `Problem.Model`; for an expression with the sine
`S` and the cosine `C` of `b`, `x′ = 1`, the nodes of `b` and of the parts realized,
`S′ = b′ C`, `C′ = −b′ S`, `S² + C² = 1`, and `E` generated over `Kc` by `x`, `S`, `C` and the
values of the nodes. -/
def Model (Kc E : Type u) [Field Kc] [Field E] [Algebra Kc E] [Differential E] [CharZero Kc]
    [CharZero E] : Problem0 → E → Prop
  | .of p, v => p.Model Kc E v
  | .trigB b e, v => ∃ (x S C : E) (ρ : UE → E), x′ = 1 ∧ UE.Realizes x ρ (e.shadow b) ∧
      S′ = (UE.val x ρ b)′ * C ∧ C′ = -((UE.val x ρ b)′ * S) ∧ S ^ 2 + C ^ 2 = 1 ∧
      (∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) ∧
      v = e.val x ρ S C

/-- **The completeness theorem on the class, in universe `Type`**: in every model whose fields
lie in `Type`, the total decision is `true` exactly when the value has an elementary integral.
(The universe is that of `uDecide0_spec` and `tDecide_spec`.) -/
theorem decideClass_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (p : Problem0) (h : p.cls = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    p.decideClass h = true ↔ HasElementaryIntegral v := by
  have hs : p.run = some (p.decideClass h) := (Option.some_get _).symm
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

/-- **On the class of `Problem`, in every universe**: there the decision of `Problem0` is that of
`Problem`, and it is the decision in every model whose fields lie in any universe. -/
theorem decideClass_spec_univ {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (p : Problem) (hp : p.cls = true) (h : (Problem0.of p).cls = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    (Problem0.of p).decideClass h = true ↔ HasElementaryIntegral v := by
  have hs : (Problem0.of p).run = some ((Problem0.of p).decideClass h) :=
    (Option.some_get _).symm
  simp only [run] at hs
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (p.run_total hp)
  rw [hd] at hs
  change some d = _ at hs
  rw [← Option.some.inj hs]
  exact Problem.run_spec p d hd hC hconst v hv

/-- The class is decidable: `Problem0.cls` is a Boolean function of the input. -/
instance : DecidablePred fun p : Problem0 ↦ p.cls = true := fun _ ↦ inferInstance

end Problem0

end Uni
