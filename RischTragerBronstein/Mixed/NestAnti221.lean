import RischTragerBronstein.Mixed.UnifiedNestEx

/-!
# (a221) The antiderivative of an exact derivative `f = q F′` of `nestXDecideN`

`Uni.nestXDecideN` answers "elementary" from a certificate `SX.ex F R c`: `f − R = q F′` for a
rational `q`, checked in a normal form (`exROK`, `idCheckA`). The theorems behind it
(`idCheckA_val`, `EX.prop3_val`, `propRA_val`) state `∃ q : ℚ`; their proofs construct `q` as
the ratio of two leading coefficients. Here the same statements with `q` explicit:

* `prop3_valQ`, `propRA_valQ`: the proofs of `EX.prop3_val`, `propRA_val` with their `q` stated;
* `idQ L f F` and **`idCheckA_valQ`**: `idCheckA L f F = true → val f = idQ L f F · val F`;
* `exQ f F` and **`exROK_anti`**: `exROK f F 0 = true → val f = (exQ f F · val F)′` in every
  differential field with `x′ = 1` realizing the nodes of `f`;
* **`nestX_anti`**: the same for the certificate of `nestXCertN`, found on `push f`.

So `q · F` is an antiderivative of `f` by the check that the decision already makes: nothing is
differentiated or compared again.

For the tool the check and its ratio in one evaluation (the normal forms are the cost of the
route): `idCheckQ`, `exROKQ` (= the checks `idCheckA`, `exROK f F 0` returning their ratio:
`idCheckQ_spec`, `exROKQ_spec`), the search `exFindQ` over the candidates `exCands` of
`nestXCertN` without a remainder, and

* **`nestQ_spec`**: `nestQCert f = some (F, q)` ⟹ `val f` has an elementary integral and
  `val f = (q · val F)′`.

`nestQCert` is the search of `nestXCertN 1` (depth 1: the exact derivatives without remainder
alone), which it replaces in the route `nestQ` of `CLI/Parse.lean`; the candidates with a
remainder, which depth 1 checked and then dropped, are no longer checked.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace NE

open LD

section Q

variable {E : Type} [Field E] [CharZero E]

/-- `EX.prop3_val` with its `q` explicit. -/
lemma prop3_valQ (g : ℕ → E) (rl : Rel) (hrl : RelOK g rl) (r s : EX.NF)
    (h : EX.prop3 rl r s = true)
    (hr : mev g r.2.1 ≠ 0) (hrq : pev g r.2.2 ≠ 0)
    (hs : mev g s.2.1 ≠ 0) (hsq : pev g s.2.2 ≠ 0) :
    pev g r.1 * (mev g r.2.1 * pev g r.2.2)⁻¹ =
      ((ratio rl (pmul r.1 (pmul [(s.2.1, 1)] s.2.2)) (pmul s.1 (pmul [(r.2.1, 1)] r.2.2)) : ℚ) :
        E) * (pev g s.1 * (mev g s.2.1 * pev g s.2.2)⁻¹) := by
  unfold EX.prop3 at h
  simp only [decide_eq_true_eq] at h
  set q := ratio rl (pmul r.1 (pmul [(s.2.1, 1)] s.2.2)) (pmul s.1 (pmul [(r.2.1, 1)] r.2.2))
  have h0 := pev_clean g rl hrl
    (pmul r.1 (pmul [(s.2.1, 1)] s.2.2) ++ pneg (pscale q (pmul s.1 (pmul [(r.2.1, 1)] r.2.2))))
  rw [h, pev_nil, pev_append, pev_pneg, pev_pscale, pev_pmul, pev_pmul, pev_pmul, pev_pmul,
    LD.pev_single, LD.pev_single] at h0
  push_cast at h0
  field_simp
  linear_combination -h0

variable [Differential E]

/-- `propRA_val` with its `q` explicit. -/
lemma propRA_valQ (g : ℕ → E) (rl : Rel) (hrl : RelOK g rl)
    (l : List (ℕ × ℕ × Pol × List ℕ))
    (hl : ∀ e ∈ l, g e.1 ^ e.2.1 * mev g e.2.2.2 = pev g e.2.2.1 ∧ mev g e.2.2.2 ≠ 0)
    (r s : EX.NF) (h : propRA rl l r s = true)
    (hr : mev g r.2.1 ≠ 0) (hrq : pev g r.2.2 ≠ 0)
    (hs : mev g s.2.1 ≠ 0) (hsq : pev g s.2.2 ≠ 0) :
    pev g r.1 * (mev g r.2.1 * pev g r.2.2)⁻¹ =
      ((ratio rl (radAll rl l (pmul r.1 (pmul [(s.2.1, 1)] s.2.2)))
        (radAll rl l (pmul s.1 (pmul [(r.2.1, 1)] r.2.2))) : ℚ) : E) *
        (pev g s.1 * (mev g s.2.1 * pev g s.2.2)⁻¹) := by
  unfold propRA at h
  simp only [decide_eq_true_eq] at h
  set q := ratio rl (radAll rl l (pmul r.1 (pmul [(s.2.1, 1)] s.2.2)))
    (radAll rl l (pmul s.1 (pmul [(r.2.1, 1)] r.2.2)))
  obtain ⟨c, hc, hK⟩ := radAll_val g rl hrl l hl
    (pmul r.1 (pmul [(s.2.1, 1)] s.2.2) ++
      pneg (pscale q (pmul s.1 (pmul [(r.2.1, 1)] r.2.2))))
  rw [h, pev_nil] at hK
  have h0 := (mul_eq_zero.mp hK.symm).resolve_right hc
  rw [pev_append, pev_pneg, pev_pscale, pev_pmul, pev_pmul, pev_pmul,
    pev_pmul, LD.pev_single, LD.pev_single] at h0
  simp only [Rat.cast_one, one_mul] at h0
  field_simp
  linear_combination h0

end Q

/-- **The ratio `q` of the identity check** `f = q F` (`idCheckA`): the ratio of `EX.prop3`
when it holds, else that of `propRA`. -/
def idQ (L : List NE) (f F : NE) : ℚ :=
  match EX.nf3 (atoms L) (flagsA L) (rlN L)
      (nzPA (atoms L) (flagsA L) (rlN L) (flTm L) (logN (atoms L) (flagsA L) (rlN L))
        (EX.atanN (atoms L) (flagsA L) (rlN L) (atoms L))) (enc f),
    EX.nf3 (atoms L) (flagsA L) (rlN L)
      (nzPA (atoms L) (flagsA L) (rlN L) (flTm L) (logN (atoms L) (flagsA L) (rlN L))
        (EX.atanN (atoms L) (flagsA L) (rlN L) (atoms L))) (enc F) with
  | some r, some s =>
    if EX.prop3 (rlN L) r s = true then
      ratio (rlN L) (pmul r.1 (pmul [(s.2.1, 1)] s.2.2)) (pmul s.1 (pmul [(r.2.1, 1)] r.2.2))
    else
      ratio (rlN L)
        (radAll (rlN L) (radL (atoms L) (flagsA L) (rlN L)) (pmul r.1 (pmul [(s.2.1, 1)] s.2.2)))
        (radAll (rlN L) (radL (atoms L) (flagsA L) (rlN L)) (pmul s.1 (pmul [(r.2.1, 1)] r.2.2)))
  | _, _ => 0

section SemQ

variable {E : Type} [Field E] [CharZero E] [Differential E]
variable {x : E} {ν : NE → E} {L : List NE}
variable (hR : Real x ν L) (hL : Closed L) (hok : ∀ n ∈ L, ok n = true) (hx : x′ = 1)
include hR hL hok hx

/-- **The identity check, with its ratio**: `f = idQ L f F · F`. -/
theorem idCheckA_valQ {f F : NE} (h : idCheckA L f F = true) :
    val x ν f = (idQ L f F : E) * val x ν F := by
  unfold idCheckA at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hokf, hokF⟩, h⟩ := h
  unfold idQ
  split at h
  · next r s hr hs =>
    have hf := flagsA_ok hR hL hok hx
    have hrl := rlN_ok hR hL hok hx
    have hX := nzPA_ok hR hL hok hx _ hf
    obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x (ρE ν) _ _ _ _ hf hrl hX _ r hr
    obtain ⟨n₂, q₂, v₂⟩ := EX.nf3_val x (ρE ν) _ _ _ _ hf hrl hX _ s hs
    simp only [Bool.or_eq_true] at h
    rw [hr, hs]
    simp only []
    rw [← enc_val x ν f hokf, ← enc_val x ν F hokF, v₁, v₂]
    by_cases hp : EX.prop3 (rlN L) r s = true
    · simp only [hp, ↓reduceIte]
      exact prop3_valQ _ _ hrl r s hp (mev_ne_zero _ _ _ hf n₁) q₁ (mev_ne_zero _ _ _ hf n₂) q₂
    · simp only [hp]
      have h' := h.resolve_left hp
      simp only [Bool.and_eq_true] at h'
      exact propRA_valQ _ _ hrl _ (radL_ok hR hL hok hx _ hf _ hrl) r s h'.2
        (mev_ne_zero _ _ _ hf n₁) q₁ (mev_ne_zero _ _ _ hf n₂) q₂
  · cases h

end SemQ

/-- **The rational factor of an exact derivative** `f = q F′` (`exROK f F 0`). -/
def exQ (f F : NE) : ℚ :=
  match dNE F with
  | some dF => idQ f.nodes.eraseDups (.add f (.neg (.cst 0))) dF
  | none => 0

/-- **The antiderivative of an exact derivative**: when `exROK f F 0` holds, `f = (q F)′` with
`q = exQ f F`, in every differential field with `x′ = 1` whose values `ν` realize the nodes of
`f`. -/
theorem exROK_anti {f F : NE} (h : exROK f F (.cst 0) = true)
    {E : Type} [Field E] [CharZero E] [Differential E] {x : E} {ν : NE → E} (hx : x′ = 1)
    (hR : Real x ν f.nodes) : val x ν f = ((exQ f F : E) * val x ν F)′ := by
  unfold exROK at h
  unfold exQ
  split at h
  · next dF hd =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hF, -⟩, hok⟩, hid⟩ := h
    have hcl := real_cl hR
    have hdF : val x ν dF = (val x ν F)′ :=
      dNE_val x ν hx F dF (fun s hs ↦ hcl s (hF s hs)) hd
    have hq := idCheckA_valQ (fun n hn ↦ hR n (List.mem_eraseDups.mp hn))
      (fun n hn s hs ↦ List.mem_eraseDups.mpr (closed_nodes f n (List.mem_eraseDups.mp hn) s hs))
      (fun n hn ↦ hok n (List.mem_eraseDups.mp hn)) hx hid
    simp only [val, Rat.cast_zero, neg_zero, add_zero] at hq
    rw [hdF] at hq
    rw [hd]
    simp only []
    rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul]
    exact hq
  · cases h

/-- **The antiderivative for a certificate of `nestXCertN`** (found on `push f`): `f = (q F)′`
with `q = exQ (push f) F`. -/
theorem nestX_anti {f F : NE} (h : exROK (push f) F (.cst 0) = true)
    {E : Type} [Field E] [CharZero E] [Differential E] {x : E} {ν : NE → E} (hx : x′ = 1)
    (hR : Real x ν f.nodes) : val x ν f = ((exQ (push f) F : E) * val x ν F)′ := by
  have := exROK_anti h hx (by rw [push_nodes]; exact hR)
  rwa [push_val] at this

/-- The identity check `idCheckA` returning its ratio (one evaluation of the normal forms). -/
def idCheckQ (L : List NE) (f F : NE) : Option ℚ :=
  if ok f && ok F then
    match EX.nf3 (atoms L) (flagsA L) (rlN L)
        (nzPA (atoms L) (flagsA L) (rlN L) (flTm L) (logN (atoms L) (flagsA L) (rlN L))
          (EX.atanN (atoms L) (flagsA L) (rlN L) (atoms L))) (enc f),
      EX.nf3 (atoms L) (flagsA L) (rlN L)
        (nzPA (atoms L) (flagsA L) (rlN L) (flTm L) (logN (atoms L) (flagsA L) (rlN L))
          (EX.atanN (atoms L) (flagsA L) (rlN L) (atoms L))) (enc F) with
    | some r, some s =>
      if EX.prop3 (rlN L) r s = true then
        some (ratio (rlN L) (pmul r.1 (pmul [(s.2.1, 1)] s.2.2))
          (pmul s.1 (pmul [(r.2.1, 1)] r.2.2)))
      else if (decide (r.1.length * (s.2.2.length + 1) + s.1.length * (r.2.2.length + 1) ≤ 120) &&
          propRA (rlN L) (radL (atoms L) (flagsA L) (rlN L)) r s) = true then
        some (ratio (rlN L)
          (radAll (rlN L) (radL (atoms L) (flagsA L) (rlN L))
            (pmul r.1 (pmul [(s.2.1, 1)] s.2.2)))
          (radAll (rlN L) (radL (atoms L) (flagsA L) (rlN L))
            (pmul s.1 (pmul [(r.2.1, 1)] r.2.2))))
      else none
    | _, _ => none
  else none

lemma idCheckQ_spec {L : List NE} {f F : NE} {q : ℚ} (h : idCheckQ L f F = some q) :
    idCheckA L f F = true ∧ idQ L f F = q := by
  unfold idCheckQ at h
  unfold idCheckA idQ
  split_ifs at h with h0
  simp only [h0, Bool.true_and]
  split at h
  · next r s hr hs =>
    rw [hr, hs]
    simp only []
    split_ifs at h with h1 h2
    · simp only [h1, Bool.true_or, ↓reduceIte, true_and]
      exact Option.some.inj h
    · simp only [h2, Bool.or_true, true_and]
      simp only [h1, ↓reduceIte]
      exact Option.some.inj h
  · cases h

/-- The check `exROK f F 0` returning the ratio `exQ f F`. -/
def exROKQ (f F : NE) : Option ℚ :=
  match dNE F with
  | some dF =>
    if ((F.nodes.all fun s ↦ decide (s ∈ cl f.nodes)) && (f.nodes.all ok)) = true then
      idCheckQ f.nodes.eraseDups (.add f (.neg (.cst 0))) dF
    else none
  | none => none

lemma exROKQ_spec {f F : NE} {q : ℚ} (h : exROKQ f F = some q) :
    exROK f F (.cst 0) = true ∧ exQ f F = q := by
  unfold exROKQ at h
  unfold exROK exQ
  split at h
  · next dF hd =>
    split_ifs at h with h0
    obtain ⟨h1, h2⟩ := idCheckQ_spec h
    simp only [Bool.and_eq_true] at h0
    rw [hd]
    simp only [nodes, List.all_nil, Bool.and_true, h0.1, h0.2, Bool.true_and]
    exact ⟨h1, h2⟩
  · cases h

/-- **The exact derivatives without remainder**: the first candidate `F` of `exCands f` with
`f = q F′`, and `q`. -/
def exFindQ (f : NE) : Option (NE × ℚ) :=
  (exCands f).findSome? fun FR ↦
    if FR.2 = .cst 0 then (exROKQ f FR.1).map fun q ↦ (FR.1, q) else none

/-- **The certificate of the route**: `exFindQ` on `f` with the inverses split (the search of
`nestXCertN 1`, with the rational factor). -/
def nestQCert (f : NE) : Option (NE × ℚ) := exFindQ (push f)

/-- **`nestQCert` is correct**: the value of `f` has an elementary integral, and it is the
derivative of `q F`, in every differential field (constants `Kc`) with `x′ = 1` and values of
the nodes realizing them. -/
theorem nestQ_spec {f F : NE} {q : ℚ} (h : nestQCert f = some (F, q))
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ν : NE → E) (hx : x′ = 1) (hR : Real x ν f.nodes) :
    HasElementaryIntegral (val x ν f) ∧ val x ν f = ((q : E) * val x ν F)′ := by
  unfold nestQCert exFindQ at h
  obtain ⟨FR, -, hFR⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hFR with h0
  obtain ⟨q', hq', he⟩ := Option.map_eq_some_iff.mp hFR
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  obtain ⟨h1, h2⟩ := exROKQ_spec hq'
  refine ⟨sok_push (sok_exR h1 sok_zero) Kc E hC hconst x ν hx hR, ?_⟩
  rw [← h2]
  exact nestX_anti h1 hx hR

end NE

end Uni
