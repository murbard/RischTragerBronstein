import RischTragerBronstein.Mixed.MumChain

/-!
# The Cantor chain checker (a111)

Over a computable field `k`: entries `(c, u, v)` (the class of `c Γ` is the Mumford pair
`(u, v)`), the zero entry `(0, 1, 0)` and the base `(1, U₀, V₀)`; a **step** `(i, j, u₃, v₃, V, A, B)`
appends `(cᵢ + cⱼ, u₃, v₃)` after checking, with `U = uᵢ uⱼ u₃`:
`(u₃, v₃)` valid (`u₃ ∣ v₃² − f`, `gcd(u₃, f) = 1`), `V ≡ vᵢ, vⱼ, −v₃` modulo `uᵢ, uⱼ, u₃`,
`U ∣ V² − f`, `U ∣ A + B V`, the pole bounds (`stepOK`). All polynomials have degree at most
`deg U₀ + 2g`; a chain for `m` has `O(log m)` steps.

* **`run_sound`**: every entry of a checked chain is valid and represents its multiple
  (`MC.Rep`), by `rep_step`;
* **`chain_pos`**: a last entry `(m, const, _)` gives `PrincipalMulN` of `m Γ`;
* **`chain_neg`**: a last entry `(t, u, v)` with `0 < deg u < deg f` forbids it for `t Γ`.
-/

open Polynomial CPoly

namespace Sup.MC

section Check

variable {k : Type*} [Field k] [DecidableEq k]

/-- An entry: the multiple `c` and the Mumford pair `(u, v)`. -/
abbrev Ent (k : Type*) := ℕ × CPoly k × CPoly k

/-- The zero entry. -/
def dflt : Ent k := (0, [1], [])

/-- A step: the two summands, the result `(u, v)`, the branch `V` and the function `(A, B)`. -/
structure Step (k : Type*) where
  i : ℕ
  j : ℕ
  u : CPoly k
  v : CPoly k
  d : CPoly k
  c : CPoly k
  W : CPoly k
  V : CPoly k
  A : CPoly k
  B : CPoly k

/-- `a ∣ b`. -/
def dvdC (a b : CPoly k) : Bool := isZero (divMod b a).2

/-- `gcd(a, b) = 1`. -/
def coprimeC (a b : CPoly k) : Bool := (trim (egcd a b).1).length == 1

/-- A valid Mumford pair: `u ≠ 0`, `u ∣ v² − f`, `gcd(u, f) = 1`. -/
def validC (f u v : CPoly k) : Bool := !isZero u && dvdC u (sub (mul v v) f) && coprimeC u f

/-- **The checks of one step**: `d` the cancelling part of `D₁ + D₂` (`d ∣ u₁, u₂, v₁ + v₂`),
`q₁ = u₁/d`, `q₂ = u₂/d`, `W` a branch modulo `q₁ q₂` (`W ≡ v₁, v₂` modulo `q₁, q₂`), `c` the common
part of `(q₁ q₂, W)` and `D₃` (`c ∣ q₁ q₂`, `c ∣ u₃`, `W ≡ v₃` modulo `c`), `q₁₂ = q₁ q₂/c`,
`q₃ = u₃/c`, `V` a branch modulo `U = q₁₂ q₃` (`V ≡ W` modulo `q₁₂`, `V ≡ −v₃` modulo `q₃`),
`U ∣ A + B V`, the pole bounds. -/
def stepOK (f : CPoly k) (e1 e2 : Ent k) (s : Step k) : Bool :=
  let q1 := (divMod e1.2.1 s.d).1
  let q2 := (divMod e2.2.1 s.d).1
  let u12 := mul q1 q2
  let q12 := (divMod u12 s.c).1
  let q3 := (divMod s.u s.c).1
  let U := mul q12 q3
  let T := (trim U).length - 1
  validC f s.u s.v && !isZero s.d && dvdC s.d e1.2.1 && dvdC s.d e2.2.1 &&
    dvdC s.d (add e1.2.2 e2.2.2) && !isZero s.c && dvdC s.c u12 && dvdC s.c s.u &&
    dvdC q1 (sub s.W e1.2.2) && dvdC q2 (sub s.W e2.2.2) && dvdC s.c (sub s.W s.v) &&
    dvdC q12 (sub s.V s.W) && dvdC q3 (add s.V s.v) && dvdC U (sub (mul s.V s.V) f) &&
    dvdC U (add s.A (mul s.B s.V)) &&
    (!isZero s.A || !isZero s.B) && (isZero s.A || decide (2 * (trim s.A).length ≤ T + 2)) &&
    (isZero s.B || decide (2 * (trim s.B).length + ((trim f).length - 1) ≤ T + 2))

/-- **A cancelling step**: `u₂ = u₁`, `u₁ ∣ v₁ + v₂`, the result `(u, v)` with `u` a non-zero
constant. -/
def cancelOK (e1 e2 : Ent k) (s : Step k) : Bool :=
  decide ((trim s.u).length = 1) && decide (trim e1.2.1 = trim e2.2.1) &&
    dvdC e1.2.1 (add e1.2.2 e2.2.2)

/-- **The chain**: the entries after the steps (`none` at the first failed step). -/
def run (f : CPoly k) : List (Ent k) → List (Step k) → Option (List (Ent k))
  | es, [] => some es
  | es, s :: rest =>
    let e1 := es.getD s.i dflt
    let e2 := es.getD s.j dflt
    if stepOK f e1 e2 s || cancelOK e1 e2 s then run f (es ++ [(e1.1 + e2.1, s.u, s.v)]) rest
    else none

/-- The base entries: zero and `(1, U₀, V₀)`. -/
def base (U0 V0 : CPoly k) : List (Ent k) := [dflt, (1, U0, V0)]

/-- The last entry of the chain from the base. -/
def chainEnd (f U0 V0 : CPoly k) (steps : List (Step k)) : Option (Ent k) :=
  (run f (base U0 V0) steps).bind List.getLast?

/-- The positive end: `m ≥ 1` and `u` constant. -/
def endPos (e : Ent k) : Bool := decide (1 ≤ e.1) && (trim e.2.1).length == 1

/-- The negative end: the multiple `t`, `0 < deg u < deg f`. -/
def endNeg (f : CPoly k) (t : ℕ) (e : Ent k) : Bool :=
  e.1 == t && decide (2 ≤ (trim e.2.1).length) && decide ((trim e.2.1).length < (trim f).length)

end Check

section Sound

variable {k : Type*} [Field k] [DecidableEq k]

lemma dvdC_sound {a b : CPoly k} (h : dvdC a b = true) : toPoly a ∣ toPoly b :=
  MO.dvd_of_rem h

lemma coprimeC_sound {a b : CPoly k} (h : coprimeC a b = true) :
    IsCoprime (toPoly a) (toPoly b) := by
  simp only [coprimeC, beq_iff_eq] at h
  have hg := egcd_spec a b
  have htr : trim (egcd a b).1 ≠ [] := fun h0 ↦ by rw [h0] at h; simp at h
  obtain ⟨hgd, hgc, hgc0⟩ := natDegree_toPoly_of_trim_ne_nil htr
  rw [h] at hgd hgc
  have hgC := eq_C_of_natDegree_eq_zero hgd
  simp only [Nat.sub_self] at hgc
  rw [hgc] at hgC
  refine ⟨Polynomial.C (lead (trim (egcd a b).1))⁻¹ * toPoly (egcd a b).2.1,
    Polynomial.C (lead (trim (egcd a b).1))⁻¹ * toPoly (egcd a b).2.2, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, hg, hgC, ← Polynomial.C_mul, inv_mul_cancel₀ hgc0,
    Polynomial.C_1]

lemma isZero_false {a : CPoly k} (h : isZero a = false) : toPoly a ≠ 0 := by
  intro h0
  rw [← isZero_iff] at h0
  rw [h0] at h
  cases h

lemma natDegree_le_trim (a : CPoly k) : (toPoly a).natDegree ≤ (trim a).length - 1 := by
  by_cases ht : trim a = []
  · have : toPoly a = 0 := by rw [← toPoly_trim, ht]; rfl
    rw [this, natDegree_zero]; exact Nat.zero_le _
  · exact (natDegree_toPoly_of_trim_ne_nil ht).1.le

lemma natDegree_eq_trim {a : CPoly k} (h : toPoly a ≠ 0) :
    (toPoly a).natDegree = (trim a).length - 1 := by
  have ht : trim a ≠ [] := fun h0 ↦ h (by rw [← toPoly_trim, h0]; rfl)
  exact (natDegree_toPoly_of_trim_ne_nil ht).1

variable {L K : Type*} [PerfectField k] [Field L] [Algebra k L] [Field K] [Algebra k K]
  [IsAlgClosed K] (S : Differential.SuperData k L)

/-- An entry is good: valid, and it represents its multiple. -/
def Good (gam : K → K → ℤ) (e : Ent k) : Prop :=
  Valid S (toPoly e.2.1) (toPoly e.2.2) ∧ Rep S gam e.1 (toPoly e.2.1) (toPoly e.2.2)

variable {S}

lemma validC_sound {f u v : CPoly k} (hf : S.p = toPoly f) (h : validC f u v = true) :
    Valid S (toPoly u) (toPoly v) := by
  simp only [validC, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨isZero_false h1, ?_, ?_⟩
  · have := dvdC_sound h2
    rwa [toPoly_sub, toPoly_mul, ← sq, ← hf] at this
  · rw [hf]; exact coprimeC_sound h3

lemma good_dflt (gam : K → K → ℤ) : Good (K := K) S gam (dflt : Ent k) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [dflt, toPoly_cons, toPoly_nil]
  · simp [dflt, toPoly_cons, toPoly_nil]
  · simp [dflt, toPoly_cons, toPoly_nil, isCoprime_one_left]
  · have := rep_zero (S := S) gam (toPoly ([] : CPoly k))
    simpa [dflt, toPoly_cons, toPoly_nil] using this

lemma good_getD {gam : K → K → ℤ} {l : List (Ent k)} (h : ∀ e ∈ l, Good S gam e) (i : ℕ) :
    Good S gam (l.getD i dflt) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact good_dflt gam
  | some e => exact h e (List.mem_of_getElem? hi)

lemma quot_of_dvdC {a b : CPoly k} (h : dvdC a b = true) :
    toPoly a * toPoly (divMod b a).1 = toPoly b := by
  have := divMod_spec b a
  unfold dvdC at h
  rw [(isZero_iff _).mp h, add_zero] at this
  rw [this, mul_comm]

set_option maxHeartbeats 1600000 in
lemma stepOK_sound (hn : S.n = 2) (hcop : Nat.Coprime S.n S.p.natDegree) {f : CPoly k}
    (hf : S.p = toPoly f) {gam : K → K → ℤ} {e1 e2 : Ent k} {s : Step k}
    (h1 : Good S gam e1) (h2 : Good S gam e2) (h : stepOK f e1 e2 s = true) :
    Good S gam (e1.1 + e2.1, s.u, s.v) := by
  simp only [stepOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv3, hd0⟩, hd1⟩, hd2⟩, hdv⟩, hc0⟩, hc12⟩, hc3⟩, hW1⟩, hW2⟩, hWc⟩,
    hV12⟩, hV3⟩, hUV⟩, hAB⟩, h0⟩, hA⟩, hB⟩ := h
  have hval3 := validC_sound hf hv3
  set q1 := (divMod e1.2.1 s.d).1 with hq1
  set q2 := (divMod e2.2.1 s.d).1 with hq2
  set q12 := (divMod (mul q1 q2) s.c).1 with hq12
  set q3 := (divMod s.u s.c).1 with hq3
  have ed1 : toPoly s.d * toPoly q1 = toPoly e1.2.1 := quot_of_dvdC hd1
  have ed2 : toPoly s.d * toPoly q2 = toPoly e2.2.1 := quot_of_dvdC hd2
  have e12 : toPoly s.c * toPoly q12 = toPoly q1 * toPoly q2 := by
    rw [quot_of_dvdC hc12, toPoly_mul]
  have e3 : toPoly s.c * toPoly q3 = toPoly s.u := quot_of_dvdC hc3
  have hq10 : toPoly q1 ≠ 0 := fun h0' ↦ h1.1.1 (by rw [← ed1, h0', mul_zero])
  have hq20 : toPoly q2 ≠ 0 := fun h0' ↦ h2.1.1 (by rw [← ed2, h0', mul_zero])
  have hU0 : toPoly q12 * toPoly q3 ≠ 0 := by
    intro h0'
    rcases mul_eq_zero.mp h0' with h0' | h0'
    · exact mul_ne_zero hq10 hq20 (by rw [← e12, h0', mul_zero])
    · exact hval3.1 (by rw [← e3, h0', mul_zero])
  have hUd : (toPoly q12 * toPoly q3).natDegree = (trim (mul q12 q3)).length - 1 := by
    rw [← natDegree_eq_trim (by rwa [toPoly_mul]), toPoly_mul]
  refine ⟨hval3, ?_⟩
  refine rep_step hn hcop h1.2 h2.2 h1.1 h2.1 hval3 ed1 ed2 ?_ e12 e3 (W := toPoly s.W)
    (V := toPoly s.V) (A := toPoly s.A) (B := toPoly s.B) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := dvdC_sound hdv; rwa [toPoly_add] at this
  · have := dvdC_sound hW1; rwa [toPoly_sub] at this
  · have := dvdC_sound hW2; rwa [toPoly_sub] at this
  · have := dvdC_sound hWc; rwa [toPoly_sub] at this
  · have := dvdC_sound hV12; rwa [toPoly_sub] at this
  · have := dvdC_sound hV3; rwa [toPoly_add] at this
  · have := dvdC_sound hUV
    rwa [toPoly_sub, toPoly_mul, toPoly_mul, ← sq, ← hf] at this
  · have := dvdC_sound hAB
    rwa [toPoly_add, toPoly_mul, toPoly_mul] at this
  · rcases h0 with h0 | h0
    · exact Or.inl (isZero_false h0)
    · exact Or.inr (isZero_false h0)
  · rw [hUd]
    rcases hA with hA | hA
    · rw [(isZero_iff _).mp hA, natDegree_zero]; exact Nat.zero_le _
    · have := natDegree_le_trim s.A
      omega
  · intro hB0
    rw [hUd]
    rcases hB with hB | hB
    · exact absurd ((isZero_iff _).mp hB) hB0
    · have h1 := natDegree_eq_trim hB0
      have h2 : 0 < (trim s.B).length :=
        List.length_pos_of_ne_nil (fun h0 ↦ hB0 (by rw [← toPoly_trim, h0]; rfl))
      have h3 := natDegree_le_trim f
      rw [hf]
      omega

lemma cancelOK_sound (hn : S.n = 2) {gam : K → K → ℤ} {e1 e2 : Ent k} {s : Step k}
    (h1 : Good S gam e1) (h2 : Good S gam e2) (h : cancelOK e1 e2 s = true) :
    Good S gam (e1.1 + e2.1, s.u, s.v) := by
  simp only [cancelOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hu, he⟩, hc⟩ := h
  have htr : trim s.u ≠ [] := fun h0 ↦ by rw [h0] at hu; simp at hu
  obtain ⟨hgd, hgc, hgc0⟩ := natDegree_toPoly_of_trim_ne_nil htr
  rw [hu] at hgd hgc
  simp only [Nat.sub_self] at hgc
  have hC : toPoly s.u = Polynomial.C (lead (trim s.u)) := by
    rw [eq_C_of_natDegree_eq_zero hgd, hgc]
  have heq : toPoly e2.2.1 = toPoly e1.2.1 := by rw [← toPoly_trim, ← he, toPoly_trim]
  have h2' := h2.2
  rw [heq] at h2'
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hC]; exact Polynomial.C_ne_zero.mpr hgc0
  · rw [hC]; exact (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hgc0)).dvd
  · rw [hC]; exact isCoprime_one_left.of_isCoprime_of_dvd_left
      (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hgc0)).dvd
  · rw [hC]
    have := dvdC_sound hc
    rw [toPoly_add] at this
    exact rep_cancel hn h1.2 h2' h1.1 this _

lemma run_sound (hn : S.n = 2) (hcop : Nat.Coprime S.n S.p.natDegree) {f : CPoly k}
    (hf : S.p = toPoly f) {gam : K → K → ℤ} :
    ∀ (steps : List (Step k)) (es es' : List (Ent k)), (∀ e ∈ es, Good S gam e) →
      run f es steps = some es' → ∀ e ∈ es', Good S gam e
  | [], es, es', h, hr => by
    simp only [run, Option.some.injEq] at hr
    subst hr; exact h
  | s :: rest, es, es', h, hr => by
    simp only [run] at hr
    split_ifs at hr with hs
    refine run_sound hn hcop hf rest _ es' ?_ hr
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact h e he
    · rw [List.mem_singleton.mp he]
      rcases Bool.or_eq_true_iff.mp hs with hs | hs
      · exact stepOK_sound hn hcop hf (good_getD h _) (good_getD h _) hs
      · exact cancelOK_sound hn (good_getD h _) (good_getD h _) hs

lemma chainEnd_good (hn : S.n = 2) (hcop : Nat.Coprime S.n S.p.natDegree) {f U0 V0 : CPoly k}
    (hf : S.p = toPoly f) (hval : validC f U0 V0 = true) {steps : List (Step k)} {e : Ent k}
    (he : chainEnd f U0 V0 steps = some e) :
    Good (K := K) S (eD K (toPoly U0) (toPoly V0)) e := by
  unfold chainEnd at he
  cases hr : run f (base U0 V0) steps with
  | none => rw [hr] at he; cases he
  | some es =>
    rw [hr] at he
    simp only [Option.bind_some] at he
    refine run_sound hn hcop hf steps _ es ?_ hr e (List.mem_of_getLast? he)
    intro e' he'
    simp only [base, List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl
    · exact good_dflt _
    · exact ⟨validC_sound hf hval, rep_base _ _⟩

end Sound

section Ends

variable {k L : Type*} [Field k] [DecidableEq k] [PerfectField k] [Field L] [Algebra k L]
  {S : Differential.SuperData k L}

lemma trim_one {a : CPoly k} (h : (trim a).length = 1) :
    ∃ c : k, c ≠ 0 ∧ toPoly a = Polynomial.C c := by
  have htr : trim a ≠ [] := fun h0 ↦ by rw [h0] at h; simp at h
  obtain ⟨hgd, hgc, hgc0⟩ := natDegree_toPoly_of_trim_ne_nil htr
  rw [h] at hgd hgc
  simp only [Nat.sub_self] at hgc
  refine ⟨_, hgc0, ?_⟩
  rw [eq_C_of_natDegree_eq_zero hgd, hgc]

/-- **A chain ending in a constant: `m Γ` is principal.** -/
theorem chain_pos (hn : S.n = 2) (hcop : Nat.Coprime S.n S.p.natDegree) {f U0 V0 : CPoly k}
    (hf : S.p = toPoly f) (hval : validC f U0 V0 = true) {steps : List (Step k)} {e : Ent k}
    (he : chainEnd f U0 V0 steps = some e) (hpos : endPos e = true) {r : ℕ}
    (α β : Fin r → k) (mu : Fin r → ℕ) (hα : Function.Injective α) (hβ0 : ∀ q, β q ≠ 0)
    (hβf : ∀ q, β q ^ 2 = S.p.eval (α q))
    (hU0 : toPoly U0 = ∏ q, (X - Polynomial.C (α q)) ^ (mu q))
    (hV0 : ∀ q, (toPoly V0).eval (α q) = β q) :
    PrincipalMulN S.p 2 S.p.natDegree α β mu e.1 := by
  have hg := chainEnd_good (K := AlgebraicClosure k) hn hcop hf hval he
  simp only [endPos, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpos
  obtain ⟨c, hc0, hc⟩ := trim_one hpos.2
  have hrep := hg.2
  rw [hc] at hrep
  exact rep_final_pos hn hcop α β mu hα hβ0 hβf _ _ hU0 hV0 hrep

/-- **A chain ending in a pair of degree in `[1, deg f)`: `t Γ` is not principal.** -/
theorem chain_neg (hn : S.n = 2) (hcop : Nat.Coprime S.n S.p.natDegree) {f U0 V0 : CPoly k}
    (hf : S.p = toPoly f) (hval : validC f U0 V0 = true) {steps : List (Step k)} {e : Ent k}
    (he : chainEnd f U0 V0 steps = some e) {t : ℕ} (hneg : endNeg f t e = true) {r : ℕ}
    (α β : Fin r → k) (mu : Fin r → ℕ) (hα : Function.Injective α) (hβ0 : ∀ q, β q ≠ 0)
    (hβf : ∀ q, β q ^ 2 = S.p.eval (α q))
    (hU0 : toPoly U0 = ∏ q, (X - Polynomial.C (α q)) ^ (mu q))
    (hV0 : ∀ q, (toPoly V0).eval (α q) = β q) :
    ¬ PrincipalMulN S.p 2 S.p.natDegree α β mu t := by
  have hg := chainEnd_good (K := AlgebraicClosure k) hn hcop hf hval he
  simp only [endNeg, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hneg
  obtain ⟨⟨ht, h2⟩, h3⟩ := hneg
  have hu0 : toPoly e.2.1 ≠ 0 := hg.1.1
  have hdu := natDegree_eq_trim hu0
  have hf0 : toPoly f ≠ 0 := by
    intro h0; have := S.hp; rw [hf, h0, natDegree_zero] at this; exact lt_irrefl _ this
  have hdf := natDegree_eq_trim hf0
  have hrep := hg.2
  rw [ht] at hrep
  refine rep_final_neg hn hcop α β mu hα hβ0 hβf _ _ hU0 hV0 hg.1 (by omega)
    (by rw [hf]; omega) hrep

end Ends

end Sup.MC
