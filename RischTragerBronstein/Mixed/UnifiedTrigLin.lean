import RischTragerBronstein.Mixed.UnifiedTrigDep
import RischTragerBronstein.Mixed.UnifiedLogDeriv
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Integer relations between the arguments of the sines and the cosines (function semantics)

`2 sin(x + eˣ) sin(eˣ) + cos(x + 2eˣ)` is `cos x`: the arguments `b₀ = x + eˣ`, `b₁ = eˣ`,
`b₂ = x + 2eˣ` satisfy `b₀ + b₁ − b₂ = 0`, and the real functions satisfy
`exp(i b₀) exp(i b₁) = exp(i b₂)`. Under the equations alone (`S′ = b′ C`, `C′ = −b′ S`,
`S² + C² = 1`) `exp(i b₂)/(exp(i b₀) exp(i b₁))` is an arbitrary constant of modulus `1`, and the
answer depends on it.

**The function semantics of the sines and the cosines** (`TrigRel`): for every integer vector `β`
with `∑ βⱼ bⱼ = 0`, `∏ (Cⱼ + i Sⱼ)^{βⱼ} = 1`, the product taken in `E[i] = E[X]/(X² + 1)`
(`QuadraticAlgebra E (−1) 0`, no field extension needed). True of `sin` and `cos` of real
functions: `exp(i ∑ βⱼ bⱼ) = 1`.

**The linearization** (`TL.lin`): an expression polynomial in the sines and the cosines (inverses
of parts without sine and cosine only) is a sum of terms `A cos(β·b) + B sin(β·b)`, `β ∈ ℤⁿ`
(product to sum); `cos(β·b)`, `sin(β·b)` are the two parts of `∏ (Cⱼ + i Sⱼ)^{βⱼ}`.

**The plan** (`TL.linPlan`, not trusted): the arguments `β·b` are written in the Laurent normal form
over the atoms `x` and the nodes (`LD.nf`); equal forms are one argument (an old one, or a new one
rebuilt from the form, e.g. `x` for `(x + eˣ) − eˣ`), opposite forms one argument with the sign of
the sine changed, the zero form the constant `1`. Every relation is checked: `∑ βⱼ bⱼ ∓ γ·b`
has the zero normal form (`TL.zt`), and a new argument has the value `γ·b` of its vector.

**`TL.linRun_tokr`**: for every correct `T` (`TOK`), `linRun T` is correct in every differential
field where the sines and the cosines satisfy `TrigRel` (`TOKR`). The new arguments get the values
`∏ (Cⱼ + i Sⱼ)^{γⱼ}`, which satisfy their equations (the derivative in `E[i]`); the old arguments
stay in the list (with the coefficient `0` when unused), so the field is generated as before.

**`TL.trigLin_spec`**: `normDep` first (`trigDepR_spec`, the proof of `trigDep_spec` with
`TrigRel` carried through), then the linearization: correct under `RealizesF` and `TrigRel`.
-/

open Polynomial Differential IntermediateField
open scoped QuadraticAlgebra

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace TL

/-! ### Integer vectors -/

/-- The coordinate `j`. -/
def vget (β : List ℤ) (j : ℕ) : ℤ := β.getD j 0

/-- The sum (the shorter vector padded with zeros). -/
def vadd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: vadd as bs

/-- The opposite. -/
def vneg (β : List ℤ) : List ℤ := β.map (fun a ↦ -a)

/-- `k eⱼ` of length `n`. -/
def vunit (n j : ℕ) (k : ℤ) : List ℤ := (List.range n).map fun i ↦ if i = j then k else 0

/-- The zero vector. -/
def vzero (β : List ℤ) : Bool := β.all (· == 0)

lemma vget_nil (j : ℕ) : vget [] j = 0 := by simp [vget]

lemma vget_cons_zero (a : ℤ) (β : List ℤ) : vget (a :: β) 0 = a := by simp [vget]

lemma vget_cons_succ (a : ℤ) (β : List ℤ) (j : ℕ) : vget (a :: β) (j + 1) = vget β j := by
  simp [vget]

lemma vget_vadd : ∀ (a b : List ℤ) (j : ℕ), vget (vadd a b) j = vget a j + vget b j
  | [], b, j => by simp [vadd, vget_nil]
  | a :: as, [], j => by simp [vadd, vget_nil]
  | a :: as, b :: bs, 0 => by simp [vadd, vget_cons_zero]
  | a :: as, b :: bs, j + 1 => by simp only [vadd, vget_cons_succ]; exact vget_vadd as bs j

lemma vget_vneg : ∀ (β : List ℤ) (j : ℕ), vget (vneg β) j = -vget β j
  | [], j => by simp [vneg, vget_nil]
  | a :: β, 0 => by simp [vneg, vget_cons_zero]
  | a :: β, j + 1 => by
    have h := vget_vneg β j
    simp only [vneg, List.map_cons, vget_cons_succ] at h ⊢
    exact h

lemma vget_vunit (n j : ℕ) (k : ℤ) (i : ℕ) (hi : i < n) :
    vget (vunit n j k) i = if i = j then k else 0 := by
  simp [vget, vunit, List.getD_eq_getElem?_getD, hi]

lemma vget_vzero : ∀ (β : List ℤ), vzero β = true → ∀ j, vget β j = 0
  | [], _, j => vget_nil j
  | a :: β, h, j => by
    simp only [vzero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => rw [vget_cons_zero, h.1]
    | succ j => rw [vget_cons_succ]; exact vget_vzero β (by simpa [vzero] using h.2) j

/-! ### `E[i]` and the products `∏ (Cⱼ + i Sⱼ)^{βⱼ}` -/

/-- `E[i]`, `i² = −1`. -/
abbrev QA (E : Type*) [Field E] := QuadraticAlgebra E (-1) 0

section Alg

variable {E : Type*} [Field E]

/-- `Cⱼ + i Sⱼ`. -/
def tp (S C : ℕ → E) (j : ℕ) : QA E := ⟨C j, S j⟩

/-- `Cⱼ − i Sⱼ`. -/
def tc (S C : ℕ → E) (j : ℕ) : QA E := ⟨C j, -S j⟩

/-- `(Cⱼ + i Sⱼ)ᵏ`, `k ∈ ℤ` (the conjugate for negative `k`). -/
def zp (S C : ℕ → E) (j : ℕ) (k : ℤ) : QA E :=
  if 0 ≤ k then tp S C j ^ k.toNat else tc S C j ^ (-k).toNat

/-- `∏_{j < n} (Cⱼ + i Sⱼ)^{βⱼ}`. -/
def pw (n : ℕ) (S C : ℕ → E) (β : List ℤ) : QA E :=
  ∏ j ∈ Finset.range n, zp S C j (vget β j)

/-- The conjugate. -/
def cj (z : QA E) : QA E := ⟨z.re, -z.im⟩

/-- `i t`. -/
def ii (t : E) : QA E := ⟨0, t⟩

lemma cj_mul (z w : QA E) : cj (z * w) = cj z * cj w := by
  ext <;> simp [cj] <;> ring

lemma cj_one : cj (1 : QA E) = 1 := by
  ext <;> simp [cj]

lemma cj_pow (z : QA E) : ∀ k : ℕ, cj (z ^ k) = cj z ^ k
  | 0 => by simp [cj_one]
  | k + 1 => by rw [pow_succ, cj_mul, cj_pow z k, pow_succ]

lemma cj_cj (z : QA E) : cj (cj z) = z := by
  ext <;> simp [cj]

lemma cj_tp (S C : ℕ → E) (j : ℕ) : cj (tp S C j) = tc S C j := by
  ext <;> simp [cj, tp, tc]

lemma cj_tc (S C : ℕ → E) (j : ℕ) : cj (tc S C j) = tp S C j := by
  ext <;> simp [cj, tp, tc]

lemma mul_cj_re (z : QA E) : (z * cj z).re = z.re ^ 2 + z.im ^ 2 := by
  simp [cj]; ring

lemma mul_cj_im (z : QA E) : (z * cj z).im = 0 := by
  simp [cj]; ring

lemma tp_mul_tc (S C : ℕ → E) (j : ℕ) (h : S j ^ 2 + C j ^ 2 = 1) :
    tp S C j * tc S C j = 1 := by
  ext
  · simp only [tp, tc, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
    linear_combination h
  · simp only [tp, tc, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
    ring

lemma zp_zero (S C : ℕ → E) (j : ℕ) : zp S C j 0 = 1 := by simp [zp]

lemma zp_neg (S C : ℕ → E) (j : ℕ) (k : ℤ) : zp S C j (-k) = cj (zp S C j k) := by
  unfold zp
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [if_pos (by omega), if_neg (by omega), cj_pow, cj_tc]
  · simp [cj_one]
  · rw [if_neg (by omega), if_pos (by omega), cj_pow, cj_tp, neg_neg]

lemma zp_units (S C : ℕ → E) (j : ℕ) (h : tp S C j * tc S C j = 1) (k : ℤ) :
    zp S C j k = ((⟨tp S C j, tc S C j, h, by rw [mul_comm]; exact h⟩ : (QA E)ˣ) ^ k :
      (QA E)ˣ) := by
  set u : (QA E)ˣ := ⟨tp S C j, tc S C j, h, by rw [mul_comm]; exact h⟩ with hu
  unfold zp
  split_ifs with hk
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, (Int.toNat_of_nonneg hk).symm⟩
    rw [zpow_natCast, Units.val_pow_eq_pow_val, Int.toNat_natCast]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    rw [neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val]
    rfl

lemma zp_add (S C : ℕ → E) (j : ℕ) (h : S j ^ 2 + C j ^ 2 = 1) (a b : ℤ) :
    zp S C j (a + b) = zp S C j a * zp S C j b := by
  have h1 := tp_mul_tc S C j h
  rw [zp_units S C j h1, zp_units S C j h1, zp_units S C j h1, zpow_add, Units.val_mul]

variable (n : ℕ) (S C : ℕ → E)

lemma pw_vadd (hN : ∀ j < n, S j ^ 2 + C j ^ 2 = 1) (a b : List ℤ) :
    pw n S C (vadd a b) = pw n S C a * pw n S C b := by
  unfold pw
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [vget_vadd, zp_add S C j (hN j (Finset.mem_range.mp hj))]

lemma cj_prod (f : ℕ → QA E) : ∀ m : ℕ, cj (∏ j ∈ Finset.range m, f j) =
    ∏ j ∈ Finset.range m, cj (f j)
  | 0 => by simp [cj_one]
  | m + 1 => by rw [Finset.prod_range_succ, Finset.prod_range_succ, cj_mul, cj_prod f m]

lemma pw_vneg (β : List ℤ) : pw n S C (vneg β) = cj (pw n S C β) := by
  unfold pw
  rw [cj_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [vget_vneg, zp_neg]

lemma pw_vzero (β : List ℤ) (h : vzero β = true) : pw n S C β = 1 := by
  unfold pw
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [vget_vzero β h j, zp_zero]

lemma pw_vunit (j : ℕ) (hj : j < n) (k : ℤ) : pw n S C (vunit n j k) = zp S C j k := by
  unfold pw
  rw [Finset.prod_eq_single j]
  · rw [vget_vunit n j k j hj, if_pos rfl]
  · intro i hi hij
    rw [vget_vunit n j k i (Finset.mem_range.mp hi), if_neg hij, zp_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr hj) h

lemma pw_mul_cj (hN : ∀ j < n, S j ^ 2 + C j ^ 2 = 1) (β : List ℤ) :
    pw n S C β * cj (pw n S C β) = 1 := by
  rw [← pw_vneg, ← pw_vadd n S C hN]
  apply pw_vzero
  have : ∀ β : List ℤ, vzero (vadd β (vneg β)) = true := by
    intro β
    induction β with
    | nil => rfl
    | cons a β ih =>
      simp only [vneg, List.map_cons, vadd, vzero, List.all_cons, Bool.and_eq_true,
        beq_iff_eq] at ih ⊢
      exact ⟨by ring, ih⟩
  exact this β

lemma pw_norm (hN : ∀ j < n, S j ^ 2 + C j ^ 2 = 1) (β : List ℤ) :
    (pw n S C β).im ^ 2 + (pw n S C β).re ^ 2 = 1 := by
  have h := congrArg QuadraticAlgebra.re (pw_mul_cj n S C hN β)
  rw [mul_cj_re, QuadraticAlgebra.re_one] at h
  linear_combination h

/-- `pw β` from a relation: `pw (β ∓ γ) = 1` gives `pw β = pw γ` or its conjugate. -/
lemma pw_of_rel (hN : ∀ j < n, S j ^ 2 + C j ^ 2 = 1) (β γ : List ℤ) (s : Bool)
    (h : pw n S C (vadd β (if s then vneg γ else γ)) = 1) :
    pw n S C β = if s then pw n S C γ else cj (pw n S C γ) := by
  rw [pw_vadd n S C hN] at h
  have h2 := pw_mul_cj n S C hN γ
  cases s
  · simp only [if_false, Bool.false_eq_true] at h ⊢
    calc pw n S C β = pw n S C β * (pw n S C γ * cj (pw n S C γ)) := by rw [h2, mul_one]
      _ = (pw n S C β * pw n S C γ) * cj (pw n S C γ) := by ring
      _ = cj (pw n S C γ) := by rw [h, one_mul]
  · simp only [if_true, pw_vneg] at h ⊢
    calc pw n S C β = pw n S C β * (pw n S C γ * cj (pw n S C γ)) := by rw [h2, mul_one]
      _ = (pw n S C β * cj (pw n S C γ)) * pw n S C γ := by ring
      _ = pw n S C γ := by rw [h, one_mul]

/-- `(cos kb, sin kb)` is `(C + i S)ᵏ`. -/
lemma csK_eq (s c : E) : ∀ k : ℕ, (⟨(UT.csK s c k).1, (UT.csK s c k).2⟩ : QA E) =
    (⟨c, s⟩ : QA E) ^ k
  | 0 => by ext <;> simp [UT.csK]
  | k + 1 => by
    rw [pow_succ, ← csK_eq s c k]
    ext
    · simp only [UT.csK, QuadraticAlgebra.re_mul]; ring
    · simp only [UT.csK, QuadraticAlgebra.im_mul]; ring

end Alg

/-! ### The derivative in `E[i]` -/

section Der

variable {E : Type*} [Field E] [Differential E]

/-- The derivative of the two parts. -/
def qd (z : QA E) : QA E := ⟨z.re′, z.im′⟩

lemma qd_mul (z w : QA E) : qd (z * w) = qd z * w + z * qd w := by
  have hr : (z * w).re = z.re * w.re - z.im * w.im := by simp; ring
  have hi : (z * w).im = z.re * w.im + z.im * w.re := by simp
  ext
  · simp only [qd, hr, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, map_sub,
      Derivation.leibniz, smul_eq_mul]
    ring
  · simp only [qd, hi, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, map_add,
      Derivation.leibniz, smul_eq_mul]
    ring

lemma qd_one : qd (1 : QA E) = 0 := by
  ext <;> simp [qd]

lemma ii_add (a b : E) : ii a + ii b = ii (a + b) := by
  ext <;> simp [ii]

lemma qd_pow (z : QA E) (t : E) (h : qd z = ii t * z) :
    ∀ k : ℕ, qd (z ^ k) = ii ((k : E) * t) * z ^ k
  | 0 => by rw [pow_zero, qd_one]; ext <;> simp [ii]
  | k + 1 => by
    rw [pow_succ, qd_mul, qd_pow z t h k, h]
    have : ii (((k + 1 : ℕ) : E) * t) = ii ((k : E) * t) + ii t := by
      rw [ii_add]; push_cast; ring_nf
    rw [this]
    ring

variable (S C : ℕ → E)

lemma qd_tp (j : ℕ) (b : E) (hS : (S j)′ = b * C j) (hC : (C j)′ = -(b * S j)) :
    qd (tp S C j) = ii b * tp S C j := by
  ext
  · simp [qd, tp, ii, hC]
  · simp [qd, tp, ii, hS]

lemma qd_tc (j : ℕ) (b : E) (hS : (S j)′ = b * C j) (hC : (C j)′ = -(b * S j)) :
    qd (tc S C j) = ii (-b) * tc S C j := by
  ext
  · simp [qd, tc, ii, hC]
  · simp [qd, tc, ii, hS]

lemma qd_zp (j : ℕ) (b : E) (hS : (S j)′ = b * C j) (hC : (C j)′ = -(b * S j)) (k : ℤ) :
    qd (zp S C j k) = ii ((k : E) * b) * zp S C j k := by
  unfold zp
  split_ifs with hk
  · rw [qd_pow _ b (qd_tp S C j b hS hC)]
    congr 2
    rw [show ((k.toNat : ℕ) : E) = ((k.toNat : ℤ) : E) by norm_cast, Int.toNat_of_nonneg hk]
  · rw [qd_pow _ (-b) (qd_tc S C j b hS hC)]
    congr 2
    rw [show (((-k).toNat : ℕ) : E) = (((-k).toNat : ℤ) : E) by norm_cast,
      Int.toNat_of_nonneg (show 0 ≤ -k by omega)]
    push_cast
    ring

lemma qd_pw (n : ℕ) (b : ℕ → E) (hS : ∀ j < n, (S j)′ = b j * C j)
    (hC : ∀ j < n, (C j)′ = -(b j * S j)) (β : List ℤ) :
    ∀ m ≤ n, qd (∏ j ∈ Finset.range m, zp S C j (vget β j)) =
      ii (∑ j ∈ Finset.range m, (vget β j : E) * b j) * ∏ j ∈ Finset.range m, zp S C j (vget β j)
  | 0, _ => by simp [qd_one]; ext <;> simp [ii]
  | m + 1, hm => by
    rw [Finset.prod_range_succ, Finset.sum_range_succ, qd_mul, qd_pw n b hS hC β m (by omega),
      qd_zp S C m (b m) (hS m (by omega)) (hC m (by omega)), ← ii_add]
    ring

end Der

/-! ### The linear combination `∑ βⱼ bⱼ` as an expression -/

/-- `∑ βⱼ bⱼ`. -/
def linC : List UE → List ℤ → UE
  | [], _ => .cst 0
  | b :: bs, β =>
    if β.headD 0 = 0 then linC bs β.tail else .add (.mul (.cst (β.headD 0 : ℚ)) b) (linC bs β.tail)

lemma vget_succ_tail (β : List ℤ) (j : ℕ) : vget β (j + 1) = vget β.tail j := by
  cases β <;> simp [vget]

lemma vget_zero_head (β : List ℤ) : vget β 0 = β.headD 0 := by
  cases β <;> simp [vget]

lemma val_linC {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) :
    ∀ (bs : List UE) (β : List ℤ), UE.val x ρ (linC bs β) =
      ∑ j ∈ Finset.range bs.length, (vget β j : E) * UE.val x ρ (UTN.arg bs j)
  | [], β => by simp [linC, UE.val]
  | b :: bs, β => by
    rw [List.length_cons, Finset.sum_range_succ']
    have hrest : ∑ j ∈ Finset.range bs.length, (vget β (j + 1) : E) *
        UE.val x ρ (UTN.arg (b :: bs) (j + 1)) = UE.val x ρ (linC bs β.tail) := by
      rw [val_linC x ρ bs β.tail]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [vget_succ_tail]
      rfl
    have h0 : UTN.arg (b :: bs) 0 = b := rfl
    have hl : linC (b :: bs) β = if β.headD 0 = 0 then linC bs β.tail
        else .add (.mul (.cst (β.headD 0 : ℚ)) b) (linC bs β.tail) := rfl
    rw [hrest, h0, vget_zero_head, hl]
    split_ifs with h
    · rw [h]; simp
    · simp only [UE.val]; push_cast; ring

/-! ### The zero test -/

/-- `u` has the zero Laurent normal form over the atoms `A`. -/
def zt (A : List UE) (u : UE) : Bool :=
  match LD.nf A (LD.nzA A) LD.rl0 u with
  | some (P, _) => (LD.clean LD.rl0 P).isEmpty
  | none => false

lemma zt_spec {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (A : List UE)
    (hA : ∀ i, LD.nzA A i = true → LD.gA x ρ A i ≠ 0) (u : UE) (h : zt A u = true) :
    UE.val x ρ u = 0 := by
  unfold zt at h
  have hrl : LD.RelOK (LD.gA x ρ A) LD.rl0 := fun i n c m h ↦ by simp [LD.rl0] at h
  split at h
  · next P M hnf =>
    obtain ⟨_, hv⟩ := LD.nf_val x ρ A (LD.nzA A) LD.rl0 hA hrl u (P, M) hnf
    have hc := LD.pev_clean (LD.gA x ρ A) LD.rl0 hrl P
    rw [List.isEmpty_iff.mp h, LD.pev_nil] at hc
    rw [hv, ← hc, zero_mul]
  · simp at h

lemma atoms_ne {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (sh : UE) (hR : Realizes x ρ sh) (hx : x′ = 1) :
    ∀ i, LD.nzA (.x :: sh.nodes) i = true → LD.gA x ρ (.x :: sh.nodes) i ≠ 0 := by
  intro i hi
  unfold LD.nzA at hi
  unfold LD.gA
  rcases hg : (UE.x :: sh.nodes)[i]? with _ | u
  · rw [List.getD_eq_getElem?_getD, hg] at hi ⊢
    simp [LD.nzAt] at hi
  · rw [List.getD_eq_getElem?_getD, hg] at hi ⊢
    simp only [Option.getD_some] at hi ⊢
    have hu : u ∈ UE.x :: sh.nodes := List.mem_of_getElem? hg
    exact nzAt_ne x ρ hR hx u (List.mem_cons.mp hu) hi

/-! ### Smart constructors -/

def mulS (a b : UE) : UE :=
  if a = .cst 0 ∨ b = .cst 0 then .cst 0 else if a = .cst 1 then b else if b = .cst 1 then a
  else .mul a b

def addS (a b : UE) : UE := if a = .cst 0 then b else if b = .cst 0 then a else .add a b

def negS (a : UE) : UE := if a = .cst 0 then .cst 0 else .neg a

def subS (a b : UE) : UE := addS a (negS b)

def halfS (a : UE) : UE := mulS (.cst (1 / 2)) a

section Smart

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma val_mulS (a b : UE) : UE.val x ρ (mulS a b) = UE.val x ρ a * UE.val x ρ b := by
  unfold mulS
  split_ifs with h1 h2 h3
  · rcases h1 with rfl | rfl <;> simp [UE.val]
  · subst h2; simp [UE.val]
  · subst h3; simp [UE.val]
  · rfl

lemma val_addS (a b : UE) : UE.val x ρ (addS a b) = UE.val x ρ a + UE.val x ρ b := by
  unfold addS
  split_ifs with h1 h2
  · subst h1; simp [UE.val]
  · subst h2; simp [UE.val]
  · rfl

lemma val_negS (a : UE) : UE.val x ρ (negS a) = -UE.val x ρ a := by
  unfold negS
  split_ifs with h1
  · subst h1; simp [UE.val]
  · rfl

lemma val_subS (a b : UE) : UE.val x ρ (subS a b) = UE.val x ρ a - UE.val x ρ b := by
  rw [subS, val_addS, val_negS]; ring

lemma val_halfS (a : UE) : UE.val x ρ (halfS a) = UE.val x ρ a / 2 := by
  rw [halfS, val_mulS]; simp [UE.val]; ring

end Smart

/-! ### The linear form -/

/-- Terms `(β, A, B)`: `A cos(β·b) + B sin(β·b)`. -/
abbrev LF := List (List ℤ × UE × UE)

/-- Merge a term into a form (equal vectors: the coefficients added). -/
def insT (t : List ℤ × UE × UE) : LF → LF
  | [] => [t]
  | s :: r => if s.1 = t.1 then (s.1, addS s.2.1 t.2.1, addS s.2.2 t.2.2) :: r else s :: insT t r

def mergeL (L : LF) : LF := L.foldr insT []

/-- The first nonzero coordinate is negative. -/
def negFirst : List ℤ → Bool
  | [] => false
  | a :: r => if a = 0 then negFirst r else decide (a < 0)

/-- `cos(−β·b) = cos(β·b)`, `sin(−β·b) = −sin(β·b)`. -/
def normT (t : List ℤ × UE × UE) : List ℤ × UE × UE :=
  if negFirst t.1 then (vneg t.1, t.2.1, negS t.2.2) else t

/-- The product of two terms (product to sum). -/
def tmul (t₁ t₂ : List ℤ × UE × UE) : LF :=
  if vzero t₂.1 then [(t₁.1, mulS t₁.2.1 t₂.2.1, mulS t₁.2.2 t₂.2.1)]
  else if vzero t₁.1 then [(t₂.1, mulS t₁.2.1 t₂.2.1, mulS t₁.2.1 t₂.2.2)]
  else
    let A₁ := t₁.2.1
    let B₁ := t₁.2.2
    let A₂ := t₂.2.1
    let B₂ := t₂.2.2
    [(vadd t₁.1 t₂.1, halfS (subS (mulS A₁ A₂) (mulS B₁ B₂)),
        halfS (addS (mulS A₁ B₂) (mulS B₁ A₂))),
      (vadd t₁.1 (vneg t₂.1), halfS (addS (mulS A₁ A₂) (mulS B₁ B₂)),
        halfS (subS (mulS B₁ A₂) (mulS A₁ B₂)))]

/-- **The linear form** of an expression polynomial in the sines and the cosines of `n`
arguments (inverses of parts without sine and cosine only); `none` beyond 400 products. -/
def lin (n : ℕ) : UTN → Option LF
  | .u e => some [(List.replicate n 0, e, .cst 0)]
  | .add a c => do
    let la ← lin n a
    let lc ← lin n c
    pure (mergeL (la ++ lc))
  | .mul a c => do
    let la ← lin n a
    let lc ← lin n c
    if 400 < la.length * lc.length then none
    else pure (mergeL ((la.flatMap fun t₁ ↦ lc.flatMap fun t₂ ↦ tmul t₁ t₂).map normT))
  | .neg a => (lin n a).map (List.map fun t ↦ (t.1, negS t.2.1, negS t.2.2))
  | .inv a => do
    let la ← lin n a
    match la with
    | [] => some []
    | [t] => if vzero t.1 then some [(t.1, .inv t.2.1, .cst 0)] else none
    | _ => none
  | .sinK j k => if j < n then some [(vunit n j k, .cst 0, .cst 1)] else none
  | .cosK j k => if j < n then some [(vunit n j k, .cst 1, .cst 0)] else none

section LinVal

variable {E : Type*} [Field E] [CharZero E] (n : ℕ) (x : E) (ρ : UE → E) (S C : ℕ → E)

/-- The value of a term. -/
noncomputable def tval (t : List ℤ × UE × UE) : E :=
  UE.val x ρ t.2.1 * (pw n S C t.1).re + UE.val x ρ t.2.2 * (pw n S C t.1).im

/-- The value of a form. -/
noncomputable def lfVal (L : LF) : E := (L.map (tval n x ρ S C)).sum

lemma lfVal_append (L₁ L₂ : LF) : lfVal n x ρ S C (L₁ ++ L₂) =
    lfVal n x ρ S C L₁ + lfVal n x ρ S C L₂ := by
  simp [lfVal]

lemma lfVal_insT (t : List ℤ × UE × UE) : ∀ L : LF,
    lfVal n x ρ S C (insT t L) = tval n x ρ S C t + lfVal n x ρ S C L
  | [] => by simp [insT, lfVal]
  | s :: r => by
    unfold insT
    split_ifs with h
    · simp only [lfVal, List.map_cons, List.sum_cons, tval, val_addS]
      rw [h]
      ring
    · have := lfVal_insT t r
      simp only [lfVal, List.map_cons, List.sum_cons] at this ⊢
      rw [this]
      ring

lemma lfVal_mergeL : ∀ L : LF, lfVal n x ρ S C (mergeL L) = lfVal n x ρ S C L
  | [] => rfl
  | t :: L => by
    change lfVal n x ρ S C (insT t (mergeL L)) = _
    rw [lfVal_insT, lfVal_mergeL L]
    simp [lfVal]

lemma tval_normT (t : List ℤ × UE × UE) : tval n x ρ S C (normT t) = tval n x ρ S C t := by
  unfold normT
  split_ifs
  · simp only [tval, pw_vneg, cj, val_negS]
    ring
  · rfl

lemma lfVal_map_normT (L : LF) : lfVal n x ρ S C (L.map normT) = lfVal n x ρ S C L := by
  simp only [lfVal, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ ↦ tval_normT n x ρ S C t

lemma tmul_val (hN : ∀ j < n, S j ^ 2 + C j ^ 2 = 1) (t₁ t₂ : List ℤ × UE × UE) :
    lfVal n x ρ S C (tmul t₁ t₂) = tval n x ρ S C t₁ * tval n x ρ S C t₂ := by
  unfold tmul
  split_ifs with h2 h1
  · simp only [lfVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tval,
      val_mulS, pw_vzero n S C _ h2, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    ring
  · simp only [lfVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tval,
      val_mulS, pw_vzero n S C _ h1, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    ring
  · simp only [lfVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tval,
      val_mulS, val_halfS, val_addS, val_subS, pw_vadd n S C hN, pw_vneg, cj,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    ring

lemma lfVal_flatMap1 (hN : ∀ j < n, S j ^ 2 + C j ^ 2 = 1) (t : List ℤ × UE × UE) :
    ∀ L₂ : LF, lfVal n x ρ S C (L₂.flatMap fun t₂ ↦ tmul t t₂) =
      tval n x ρ S C t * lfVal n x ρ S C L₂
  | [] => by simp [lfVal]
  | s :: L₂ => by
    rw [List.flatMap_cons, lfVal_append, lfVal_flatMap1 hN t L₂, tmul_val n x ρ S C hN]
    simp only [lfVal, List.map_cons, List.sum_cons]
    ring

lemma lfVal_flatMap (L₁ L₂ : LF) (hN : ∀ j < n, S j ^ 2 + C j ^ 2 = 1) :
    lfVal n x ρ S C (L₁.flatMap fun t₁ ↦ L₂.flatMap fun t₂ ↦ tmul t₁ t₂) =
      lfVal n x ρ S C L₁ * lfVal n x ρ S C L₂ := by
  induction L₁ with
  | nil => simp [lfVal]
  | cons t L₁ ih =>
    rw [List.flatMap_cons, lfVal_append, ih, lfVal_flatMap1 n x ρ S C hN t L₂]
    simp only [lfVal, List.map_cons, List.sum_cons]
    ring

/-- **The value of the linear form.** -/
theorem lin_val (hN : ∀ j < n, S j ^ 2 + C j ^ 2 = 1) :
    ∀ (e : UTN) (L : LF), lin n e = some L → lfVal n x ρ S C L = e.val x ρ S C
  | .u w, L, h => by
    obtain rfl := Option.some.inj h
    have hz : vzero (List.replicate n 0) = true := by simp [vzero]
    simp [lfVal, tval, UTN.val, pw_vzero n S C _ hz, UE.val]
  | .add a c, L, h => by
    simp only [lin, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨la, ha, lc, hc, rfl⟩ := h
    rw [lfVal_mergeL, lfVal_append, lin_val hN a la ha, lin_val hN c lc hc]
    rfl
  | .mul a c, L, h => by
    simp only [lin, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨la, ha, lc, hc, h⟩ := h
    split_ifs at h
    obtain rfl := Option.some.inj h
    rw [lfVal_mergeL, lfVal_map_normT, lfVal_flatMap n x ρ S C la lc hN, lin_val hN a la ha,
      lin_val hN c lc hc]
    rfl
  | .neg a, L, h => by
    obtain ⟨la, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [show UTN.val x ρ S C (.neg a) = -UTN.val x ρ S C a from rfl, ← lin_val hN a la ha]
    clear ha h
    induction la with
    | nil => simp [lfVal]
    | cons t la ih =>
      simp only [lfVal, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      simp only [tval, val_negS]
      ring
  | .inv a, L, h => by
    simp only [lin, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨la, ha, h⟩ := h
    have hv := lin_val hN a la ha
    rw [show UTN.val x ρ S C (.inv a) = (UTN.val x ρ S C a)⁻¹ from rfl, ← hv]
    split at h
    · obtain rfl := Option.some.inj h
      simp [lfVal]
    · next t =>
      split_ifs at h with hz
      obtain rfl := Option.some.inj h
      simp [lfVal, tval, pw_vzero n S C _ hz, UE.val]
    · simp at h
  | .sinK j k, L, h => by
    unfold lin at h
    split_ifs at h with hj
    obtain rfl := Option.some.inj h
    have h1 := congrArg QuadraticAlgebra.im (csK_eq (S j) (C j) k)
    simp only at h1
    simp only [lfVal, tval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      pw_vunit n S C j hj, UE.val, UTN.val, h1, zp]
    simp [tp]
  | .cosK j k, L, h => by
    unfold lin at h
    split_ifs at h with hj
    obtain rfl := Option.some.inj h
    have h1 := congrArg QuadraticAlgebra.re (csK_eq (S j) (C j) k)
    simp only at h1
    simp only [lfVal, tval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      pw_vunit n S C j hj, UE.val, UTN.val, h1, zp]
    simp [tp]

end LinVal

/-! ### The function semantics -/

/-- **The sines and the cosines of the functions**: an integer relation `∑ βⱼ bⱼ = 0` between
the arguments gives `∏ (Cⱼ + i Sⱼ)^{βⱼ} = 1` in `E[i]` (true of `sin`, `cos` of real
functions: `exp(i ∑ βⱼ bⱼ) = 1`). -/
def TrigRel {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (bs : List UE)
    (S C : ℕ → E) : Prop :=
  ∀ β : List ℤ, ∑ j ∈ Finset.range bs.length, (vget β j : E) * UE.val x ρ (UTN.arg bs j) = 0 →
    ∏ j ∈ Finset.range bs.length, zp S C j (vget β j) = 1

/-! ### The rewriting -/

/-- The vector of the argument `m` of the new list: `eₘ` for the old ones. -/
def gam (n : ℕ) (gs : List (List ℤ)) (m : ℕ) : List ℤ :=
  if m < n then vunit n m 1 else gs.getD (m - n) []

/-- The term of the new expression: `A cos bₘ ± B sin bₘ`, or `A` for the zero argument. -/
def termU (ta : (List ℤ × UE × UE) × Option (ℕ × Bool)) : UTN :=
  match ta.2 with
  | none => .u ta.1.2.1
  | some (m, s) =>
    .add (.mul (.u ta.1.2.1) (.cosK m 1)) (.mul (.u (if s then ta.1.2.2 else negS ta.1.2.2))
      (.sinK m 1))

/-- `a₁ + (a₂ + … + 0)`. -/
def sumU : List UTN → UTN
  | [] => .u (.cst 0)
  | a :: r => .add a (sumU r)

/-- The padding: `0 · cos bⱼ` for old arguments, `0 · s` for nodes. -/
def padU (js : List ℕ) (ns : List UE) : List UTN :=
  js.map (fun j ↦ .mul (.u (.cst 0)) (.cosK j 1)) ++ ns.map fun s ↦ .u (.mul (.cst 0) s)

/-- The new expression. -/
def buildE (L : LF) (asg : List (Option (ℕ × Bool))) (js : List ℕ) (ns : List UE) : UTN :=
  sumU ((L.zip asg).map termU ++ padU js ns)

/-- The check of a term. -/
def termOK (A : List UE) (bs : List UE) (gs : List (List ℤ))
    (ta : (List ℤ × UE × UE) × Option (ℕ × Bool)) : Bool :=
  match ta.2 with
  | none => zt A (linC bs ta.1.1)
  | some (m, s) => decide (m < bs.length + gs.length) &&
      zt A (linC bs (vadd ta.1.1 (if s then vneg (gam bs.length gs m) else gam bs.length gs m)))

/-- The check of a new argument: its value is `γ·b`. -/
def newOK (A : List UE) (bs nw : List UE) (gs : List (List ℤ)) : Bool :=
  decide (nw.length = gs.length) && (List.range nw.length).all fun k ↦
    zt A (.add (linC bs (gs.getD k [])) (.neg (nw.getD k (.cst 0))))

/-- The nodes of `u` are nodes of `v`. -/
def nodesSub (u v : UE) : Bool := u.nodes.all fun s ↦ decide (s ∈ v.nodes)

lemma nodesSub_spec {u v : UE} (h : nodesSub u v = true) : ∀ s ∈ u.nodes, s ∈ v.nodes := by
  intro s hs
  simp only [nodesSub, List.all_eq_true, decide_eq_true_eq] at h
  exact h s hs

/-- **A plan**: new arguments, their vectors, the linear form, the assignment of its terms, the
padding. -/
structure Plan where
  nw : List UE
  gs : List (List ℤ)
  L : LF
  asg : List (Option (ℕ × Bool))
  js : List ℕ
  ns : List UE

/-- **The checks of a plan.** -/
def Plan.ok (P : Plan) (bs : List UE) (e : UTN) : Bool :=
  let A := UE.x :: (e.shadow bs).nodes
  let e' := buildE P.L P.asg P.js P.ns
  let bs' := bs ++ P.nw
  decide (lin bs.length e = some P.L) && decide (P.L.length = P.asg.length) &&
    newOK A bs P.nw P.gs && ((P.L.zip P.asg).all (termOK A bs P.gs)) &&
    nodesSub (e'.shadow bs') (e.shadow bs) && nodesSub (e.shadow bs) (e'.shadow bs') &&
    (e'.idxOK bs'.length)

/-! ### The planner (not trusted) -/

/-- Laurent exponents `m − M`. -/
def zsubL : List ℕ → List ℕ → List ℤ
  | [], [] => []
  | a :: m, [] => (a : ℤ) :: zsubL m []
  | [], b :: M => -(b : ℤ) :: zsubL [] M
  | a :: m, b :: M => ((a : ℤ) - b) :: zsubL m M

def trimZ (l : List ℤ) : List ℤ := (l.reverse.dropWhile (· == 0)).reverse

def lexLe : List ℤ → List ℤ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: r, b :: s => if a < b then true else if b < a then false else lexLe r s

def insK (t : List ℤ × ℚ) : List (List ℤ × ℚ) → List (List ℤ × ℚ)
  | [] => [t]
  | s :: r => if s.1 = t.1 then (s.1, s.2 + t.2) :: r else s :: insK t r

/-- The canonical Laurent form of `u` over the atoms `A`. -/
def lkey (A : List UE) (u : UE) : Option (List (List ℤ × ℚ)) := do
  let (P, M) ← LD.nf A (LD.nzA A) LD.rl0 u
  let ts := (LD.clean LD.rl0 P).map fun t ↦ (trimZ (zsubL t.1 M), t.2)
  let ms := (ts.foldr insK []).filter fun t ↦ t.2 ≠ 0
  pure (ms.mergeSort fun a b ↦ lexLe a.1 b.1)

/-- The sign: the first coefficient positive. -/
def normKey (k : List (List ℤ × ℚ)) : List (List ℤ × ℚ) × Bool :=
  match k with
  | [] => ([], true)
  | (_, c) :: _ => if c < 0 then (k.map fun t ↦ (t.1, -t.2), false) else (k, true)

def powU (t : UE) : ℕ → UE
  | 0 => .cst 1
  | 1 => t
  | k + 1 => .mul (powU t k) t

/-- `∏ Aᵢ^{eᵢ}` for the positive exponents. -/
def monoP (A : List UE) (ex : List ℤ) : Option UE :=
  let fs := (List.range ex.length).filterMap fun i ↦
    let k := ex.getD i 0
    if 0 < k then some (powU (A.getD i (.cst 0)) k.toNat) else none
  match fs with
  | [] => none
  | f :: r => some (r.foldl .mul f)

/-- A term `c · m` of a Laurent form as an expression. -/
def termE (A : List UE) (t : List ℤ × ℚ) : UE :=
  let num := monoP A t.1
  let den := monoP A (t.1.map fun a ↦ -a)
  let m : Option UE := match num, den with
    | some p, some q => some (.mul p (.inv q))
    | some p, none => some p
    | none, some q => some (.inv q)
    | none, none => none
  match m with
  | some u => if t.2 = 1 then u else .mul (.cst t.2) u
  | none => .cst t.2

/-- A Laurent form as an expression. -/
def rebuild (A : List UE) (k : List (List ℤ × ℚ)) : UE :=
  match k.map (termE A) with
  | [] => .cst 0
  | f :: r => r.foldl .add f

def idxWhere {α : Type} (p : α → Bool) : List α → Option ℕ
  | [] => none
  | a :: r => if p a then some 0 else (idxWhere p r).map (· + 1)

/-- The assignment of the terms (accumulators: new arguments, vectors, keys, assignment). -/
def assignL (A bs : List UE) (oldK : List (Option (List (List ℤ × ℚ) × Bool))) :
    LF → List UE → List (List ℤ) → List (List (List ℤ × ℚ)) → List (Option (ℕ × Bool)) →
    Option (List UE × List (List ℤ) × List (Option (ℕ × Bool)))
  | [], nw, gs, _, acc => some (nw, gs, acc.reverse)
  | t :: L, nw, gs, nks, acc =>
    if vzero t.1 then assignL A bs oldK L nw gs nks (none :: acc)
    else do
      let k ← lkey A (linC bs t.1)
      if k.isEmpty then assignL A bs oldK L nw gs nks (none :: acc)
      else
        let (k', s) := normKey k
        match idxWhere (fun o ↦ match o with | some (kk, _) => kk == k' | none => false) oldK with
        | some j =>
          let sj := match oldK.getD j none with | some (_, b) => b | none => true
          assignL A bs oldK L nw gs nks (some (j, s == sj) :: acc)
        | none =>
          match idxWhere (· == k') nks with
          | some q => assignL A bs oldK L nw gs nks (some (bs.length + q, s) :: acc)
          | none =>
            assignL A bs oldK L (nw ++ [rebuild A k']) (gs ++ [if s then t.1 else vneg t.1])
              (nks ++ [k']) (some (bs.length + nks.length, s) :: acc)

/-- **The plan** of the linearization. -/
def linPlan (bs : List UE) (e : UTN) : Option Plan := do
  let n := bs.length
  let L ← lin n e
  if 64 < L.length then none
  let A := UE.x :: (e.shadow bs).nodes
  let oldK := bs.map fun b ↦ (lkey A b).map normKey
  let (nw, gs, asg) ← assignL A bs oldK L [] [] [] []
  let used := asg.filterMap fun o ↦ o.map (·.1)
  let js := (List.range n).filter fun j ↦ !used.contains j
  let e0 := buildE L asg js []
  let sh0 := (e0.shadow (bs ++ nw)).nodes
  let ns := ((e.shadow bs).nodes.filter fun s ↦ !sh0.contains s).dedup
  pure ⟨nw, gs, L, asg, js, ns⟩

/-- **The decision after the linearization.** -/
def linRun (T : List UE → UTN → Option Bool) (bs : List UE) (e : UTN) : Option Bool := do
  let P ← linPlan bs e
  if P.ok bs e then T (bs ++ P.nw) (buildE P.L P.asg P.js P.ns) else none

/-! ### Correctness -/

/-- **A decision function correct under the function semantics of the sines and the cosines**
(`TOK` with `TrigRel`). -/
def TOKR (T : List UE → UTN → Option Bool) : Prop :=
  ∀ (bs : List UE) (e : UTN) (ans : Bool), T bs e = some ans →
    ∀ (Kc E : Type) [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
      [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E],
    (∀ c : Kc, c′ = 0) → ∀ (x : E) (ρ : UE → E) (S C : ℕ → E), x′ = 1 →
      Realizes x ρ (e.shadow bs) →
      (∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j) →
      (∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j)) →
      (∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1) →
      TrigRel x ρ bs S C →
      (∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
        C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) →
      (ans = true ↔ HasElementaryIntegral (e.val x ρ S C))

lemma arg_append_lt (bs nw : List UE) (m : ℕ) (hm : m < bs.length) :
    UTN.arg (bs ++ nw) m = UTN.arg bs m := by
  simp only [UTN.arg, List.getD_eq_getElem?_getD, List.getElem?_append_left hm]

lemma arg_append_ge (bs nw : List UE) (m : ℕ) (hm : bs.length ≤ m) :
    UTN.arg (bs ++ nw) m = nw.getD (m - bs.length) (.cst 0) := by
  simp only [UTN.arg, List.getD_eq_getElem?_getD, List.getElem?_append_right hm]

lemma sumU_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (S C : ℕ → E) :
    ∀ l : List UTN, (sumU l).val x ρ S C = (l.map fun u ↦ u.val x ρ S C).sum
  | [] => by simp [sumU, UTN.val, UE.val]
  | a :: r => by
    simp only [sumU, UTN.val, List.map_cons, List.sum_cons]
    rw [sumU_val x ρ S C r]

lemma padU_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (S C : ℕ → E) (js : List ℕ)
    (ns : List UE) : ((padU js ns).map fun u ↦ u.val x ρ S C).sum = 0 := by
  simp [padU, UTN.val, UE.val, Function.comp_def]

lemma idxOK_sumU (n : ℕ) : ∀ l : List UTN, (sumU l).idxOK n = true → ∀ u ∈ l, u.idxOK n = true
  | [], _, u, hu => by simp at hu
  | a :: r, h, u, hu => by
    simp only [sumU, UTN.idxOK, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.1
    · exact idxOK_sumU n r h.2 u hu

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the new arguments and their sines and cosines
/-- **The linearization is correct under `TrigRel`.** -/
theorem linRun_tokr (T : List UE → UTN → Option Bool) (hT : TOK T) : TOKR (linRun T) := by
  intro bs e ans h Kc E _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hTR hG
  simp only [linRun, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨P, -, h⟩ := h
  split_ifs at h with hok
  simp only [Plan.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hlin, hlen⟩, hnew⟩, hterms⟩, hsub⟩, hsup⟩, -⟩ := hok
  obtain ⟨e', he'⟩ : ∃ e', e' = buildE P.L P.asg P.js P.ns := ⟨_, rfl⟩
  obtain ⟨bs', hbs'⟩ : ∃ bs', bs' = bs ++ P.nw := ⟨_, rfl⟩
  rw [← he', ← hbs'] at hsub hsup h
  set n := bs.length with hn
  set A := UE.x :: (e.shadow bs).nodes with hA
  have hAne := atoms_ne x ρ (e.shadow bs) hR hx
  have hN : ∀ j < n, S j ^ 2 + C j ^ 2 = 1 := hSC
  -- the new sines and cosines
  set S' : ℕ → E := fun m ↦ (pw n S C (gam n P.gs m)).im with hS'
  set C' : ℕ → E := fun m ↦ (pw n S C (gam n P.gs m)).re with hC'
  have hold : ∀ m < n, pw n S C (gam n P.gs m) = tp S C m := by
    intro m hm
    rw [gam, if_pos hm, pw_vunit n S C m hm, zp, if_pos (by norm_num)]
    simp
  have hSo : ∀ m < n, S' m = S m := fun m hm ↦ by simp only [hS', hold m hm, tp]
  have hCo : ∀ m < n, C' m = C m := fun m hm ↦ by simp only [hC', hold m hm, tp]
  simp only [newOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hnew
  obtain ⟨hnwl, hnwk⟩ := hnew
  have hlen' : bs'.length = n + P.gs.length := by
    rw [hbs', List.length_append, hnwl]
  -- the value of each new argument is `γ·b`
  have hargv : ∀ m < bs'.length, UE.val x ρ (UTN.arg bs' m) =
      ∑ j ∈ Finset.range n, (vget (gam n P.gs m) j : E) * UE.val x ρ (UTN.arg bs j) := by
    intro m hm
    by_cases hmn : m < n
    · rw [hbs', arg_append_lt bs P.nw m hmn, gam, if_pos hmn]
      rw [Finset.sum_eq_single m]
      · rw [vget_vunit n m 1 m hmn, if_pos rfl]; simp
      · intro i hi him
        rw [vget_vunit n m 1 i (Finset.mem_range.mp hi), if_neg him]; simp
      · intro hm'; exact absurd (Finset.mem_range.mpr hmn) hm'
    · push_neg at hmn
      rw [hbs', arg_append_ge bs P.nw m hmn, gam, if_neg (by omega)]
      have hk : m - n < P.nw.length := by rw [hlen'] at hm; rw [hnwl]; omega
      have h0 := zt_spec x ρ A hAne _ (hnwk (m - n) hk)
      simp only [UE.val] at h0
      rw [← val_linC x ρ bs]
      linear_combination -h0
  -- the derivative of the new arguments
  have hb' : ∀ m < bs'.length, (UE.val x ρ (UTN.arg bs' m))′ =
      ∑ j ∈ Finset.range n, (vget (gam n P.gs m) j : E) * (UE.val x ρ (UTN.arg bs j))′ := by
    intro m hm
    rw [hargv m hm, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Derivation.leibniz, Derivation.map_intCast, smul_eq_mul, smul_eq_mul]
    ring
  have hqd : ∀ m, qd (pw n S C (gam n P.gs m)) = ii (∑ j ∈ Finset.range n,
      (vget (gam n P.gs m) j : E) * (UE.val x ρ (UTN.arg bs j))′) * pw n S C (gam n P.gs m) :=
    fun m ↦ qd_pw S C n (fun j ↦ (UE.val x ρ (UTN.arg bs j))′) (fun j hj ↦ hS j hj)
      (fun j hj ↦ hCd j hj) (gam n P.gs m) n le_rfl
  have hS'd : ∀ m < bs'.length, (S' m)′ = (UE.val x ρ (UTN.arg bs' m))′ * C' m := by
    intro m hm
    have h1 := congrArg QuadraticAlgebra.im (hqd m)
    simp only [qd, ii, QuadraticAlgebra.im_mul, zero_mul, zero_add, add_zero] at h1
    simp only [hS', hC']
    rw [h1, hb' m hm]
  have hC'd : ∀ m < bs'.length, (C' m)′ = -((UE.val x ρ (UTN.arg bs' m))′ * S' m) := by
    intro m hm
    have h1 := congrArg QuadraticAlgebra.re (hqd m)
    simp only [qd, ii, QuadraticAlgebra.re_mul, zero_mul, zero_add] at h1
    simp only [hS', hC']
    rw [h1, hb' m hm]
    ring
  have hSC' : ∀ m < bs'.length, S' m ^ 2 + C' m ^ 2 = 1 :=
    fun m _ ↦ pw_norm n S C hN (gam n P.gs m)
  -- realization and generation
  have hR' : Realizes x ρ (e'.shadow bs') := realizes_mono (nodesSub_spec hsub) hR
  have hG' : ∀ z : E, z ∈ adjoin Kc (insert x ((S' '' {j | j < bs'.length} ∪
      C' '' {j | j < bs'.length}) ∪ ρ '' {s | s ∈ (e'.shadow bs').nodes})) := by
    intro z
    refine adjoin.mono Kc _ _ ?_ (hG z)
    have hnl : n ≤ bs'.length := by rw [hlen']; omega
    rintro w (rfl | (((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)) | ⟨s, hs, rfl⟩))
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ (Or.inl (Or.inl ⟨j, lt_of_lt_of_le hj hnl, ?_⟩))
      exact hSo j hj
    · refine Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨j, lt_of_lt_of_le hj hnl, ?_⟩))
      exact hCo j hj
    · exact Set.mem_insert_of_mem _ (Or.inr ⟨s, nodesSub_spec hsup s hs, rfl⟩)
  -- the value
  have hval : e'.val x ρ S' C' = e.val x ρ S C := by
    rw [← lin_val n x ρ S C hN e P.L hlin, he', buildE, sumU_val, List.map_append,
      List.sum_append, padU_val, add_zero, lfVal]
    have hz : ∀ (L : LF) (asg : List (Option (ℕ × Bool))), L.length = asg.length →
        (∀ ta ∈ L.zip asg, termOK A bs P.gs ta = true) →
        (((L.zip asg).map termU).map fun u ↦ u.val x ρ S' C').sum =
          (L.map (tval n x ρ S C)).sum := by
      intro L
      induction L with
      | nil => intro asg _ _; simp
      | cons t L ih =>
        intro asg hl hok
        cases asg with
        | nil => simp at hl
        | cons a asg =>
          simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
          rw [ih asg (by simpa using hl) fun ta hta ↦ hok ta (List.mem_cons_of_mem _ hta)]
          congr 1
          have hta := hok (t, a) (List.mem_cons_self ..)
          unfold termOK at hta
          unfold termU
          rcases a with _ | ⟨m, s⟩
          · simp only at hta ⊢
            have h0 := zt_spec x ρ A hAne _ hta
            rw [val_linC] at h0
            have h1 := hTR t.1 h0
            have h1' : pw n S C t.1 = 1 := h1
            simp only [UTN.val, tval, h1', QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
            ring
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hta
            have h0 := zt_spec x ρ A hAne _ hta.2
            rw [val_linC] at h0
            have h1 := hTR _ h0
            have h2 := pw_of_rel n S C hN t.1 (gam n P.gs m) s h1
            simp only [UTN.val, tval, UT.csK, hS', hC']
            cases s
            · simp only [if_false, Bool.false_eq_true, val_negS] at h2 ⊢
              rw [h2]
              simp only [cj]
              ring
            · simp only [if_true] at h2 ⊢
              rw [h2]
              ring
    exact hz P.L P.asg hlen (fun ta hta ↦ by
      simp only [List.all_eq_true] at hterms; exact hterms ta hta)
  have key := hT _ _ ans h Kc E hC x ρ S' C' hx hR' hS'd hC'd hSC' hG'
  rw [hval] at key
  exact key

/-- `TOK` is `TOKR`. -/
theorem tokr_of_tok (T : List UE → UTN → Option Bool) (hT : TOK T) : TOKR T :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC _ hG ↦
    hT bs e ans h _ _ hC x ρ S C hx hR hS hCd hSC hG

set_option maxHeartbeats 1600000 in
-- the field generated over the sines and the cosines
/-- **`trigDep` for a decision function correct under `TrigRel`** (the proof of
`trigDep_spec`, `TrigRel` carried to the normal form: the arguments keep their values). -/
theorem trigDepR_spec (T : List UE → UTN → Option Bool) (hT : TOKR T)
    (bs : List UE) (e : UTN) (ans : Bool)
    (h : trigDep T bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hRF : RealizesF x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hTR : TrigRel x ρ bs S C)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold trigDep at h
  split_ifs at h with hd
  simp only [depOK, Bool.and_eq_true] at hd
  obtain ⟨D, hDdef⟩ : ∃ D : DepPlan, D = depPlan (e.shadow bs) := ⟨_, rfl⟩
  rw [← hDdef] at h hd
  have hok := DepPlan.ok_spec _ hd.1
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = D.rho (e.shadow bs) ρ := ⟨_, rfl⟩
  have hR' : Realizes x ρ' ((e.mapU D.sub).shadow (bs.map D.sub)) := by
    rw [shadow_mapU, hρ']
    exact DepPlan.realizes_sub hok x ρ hRF
  have hvs : ∀ u : UE, (∀ t ∈ u.nodes, t ∈ (e.shadow bs).nodes) →
      UE.val x ρ' (D.sub u) = UE.val x ρ u := fun u hu ↦ by
    rw [hρ']
    exact DepPlan.val_sub hok x ρ hRF u hu
  have hlen : (bs.map D.sub).length = bs.length := List.length_map _
  have harg : ∀ j < bs.length,
      UE.val x ρ' (UTN.arg (bs.map D.sub) j) = UE.val x ρ (UTN.arg bs j) := fun j hj ↦ by
    rw [arg_map]
    exact hvs _ fun s hs ↦
      List.mem_append_left _ (UTN.nodes_sumL bs _ (UTN.arg_mem bs j hj) s hs)
  have hval : ∀ e' : UTN, (∀ s ∈ (e'.core).nodes, s ∈ (e.shadow bs).nodes) →
      (e'.mapU D.sub).val x ρ' S C = e'.val x ρ S C := by
    intro e'
    induction e' with
    | u w => intro hw; exact hvs w hw
    | add a c iha ihc =>
      intro hw
      simp only [UTN.mapU, UTN.val]
      rw [iha (fun s hs ↦ hw s (List.mem_append_left _ hs)),
        ihc (fun s hs ↦ hw s (List.mem_append_right _ hs))]
    | mul a c iha ihc =>
      intro hw
      simp only [UTN.mapU, UTN.val]
      rw [iha (fun s hs ↦ hw s (List.mem_append_left _ hs)),
        ihc (fun s hs ↦ hw s (List.mem_append_right _ hs))]
    | neg a iha =>
      intro hw
      simp only [UTN.mapU, UTN.val]
      rw [iha hw]
    | inv a iha =>
      intro hw
      simp only [UTN.mapU, UTN.val]
      rw [iha hw]
    | sinK j k => intro _; rfl
    | cosK j k => intro _; rfl
  have hG' : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < (bs.map D.sub).length} ∪
      C '' {j | j < (bs.map D.sub).length}) ∪
        ρ' '' {s | s ∈ ((e.mapU D.sub).shadow (bs.map D.sub)).nodes})) := by
    rw [shadow_mapU, hlen]
    intro z
    obtain ⟨SC, hSCdef⟩ : ∃ SC : Set E,
        SC = S '' {j | j < bs.length} ∪ C '' {j | j < bs.length} := ⟨_, rfl⟩
    rw [← hSCdef] at hG ⊢
    have hG1 : Gen (adjoin Kc SC) x ρ (e.shadow bs) := by
      intro w
      have h1 := hG w
      rw [← Set.union_insert, ← adjoin_adjoin_left] at h1
      exact h1
    have h3 : z ∈ (adjoin (adjoin Kc SC)
        (insert x (ρ' '' {t | t ∈ (D.sub (e.shadow bs)).nodes}))).restrictScalars Kc := by
      rw [hρ']
      exact DepPlan.gen_sub hok x ρ hRF hG1 z
    rw [adjoin_adjoin_left, Set.union_insert] at h3
    exact h3
  have hTR' : TrigRel x ρ' (bs.map D.sub) S C := by
    intro β hβ
    rw [hlen] at hβ ⊢
    refine hTR β ?_
    rw [← hβ]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [harg j (Finset.mem_range.mp hj)]
  have key := hT _ _ ans h Kc E hC x ρ' S C hx hR'
    (fun j hj ↦ by rw [harg j (hlen ▸ hj)]; exact hS j (hlen ▸ hj))
    (fun j hj ↦ by rw [harg j (hlen ▸ hj)]; exact hCd j (hlen ▸ hj))
    (fun j hj ↦ hSC j (hlen ▸ hj)) hTR' hG'
  rw [hval e fun s hs ↦ List.mem_append_right _ hs] at key
  exact key

/-- **The linearization after `normDep`.** -/
def trigLin (T : List UE → UTN → Option Bool) (bs : List UE) (e : UTN) : Option Bool :=
  if depOK (e.shadow bs) then trigDep (linRun T) bs e else linRun T bs e

/-- **Integer relations between the arguments, in the function semantics.** For a correct `T`
(`TOK`), an answer of `trigLin T` is the decision for the value of `e` in every differential
field generated over its constants by `x`, the values `S j`, `C j` of the sines and the cosines of
the arguments and the values of the other nodes, when the exponentials and the roots satisfy
`RealizesF` and the sines and the cosines satisfy `TrigRel` (`∏ (Cⱼ + i Sⱼ)^{βⱼ} = 1` whenever
`∑ βⱼ bⱼ = 0`). -/
theorem trigLin_spec (T : List UE → UTN → Option Bool) (hT : TOK T)
    (bs : List UE) (e : UTN) (ans : Bool)
    (h : trigLin T bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hRF : RealizesF x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hTR : TrigRel x ρ bs S C)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold trigLin at h
  split_ifs at h
  · exact trigDepR_spec (linRun T) (linRun_tokr T hT) bs e ans h hC x ρ S C hx hRF hS hCd hSC
      hTR hG
  · exact linRun_tokr T hT bs e ans h Kc E hC x ρ S C hx hRF.realizes hS hCd hSC hTR hG

end Spec

end TL

end Uni
