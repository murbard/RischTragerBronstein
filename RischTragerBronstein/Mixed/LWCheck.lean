import RischTragerBronstein.Mixed.RealModel
import RischTragerBronstein.Mixed.UnifiedPairPoly
import RischTragerBronstein.Mixed.UnifiedClassDec

/-!
# Discharging `W ≠ 0` by the theorem of Lindemann–Weierstrass (a150)

Several deciders answer *not elementary* under the hypothesis that a constant `W` (an expression
in `i = κ` and exponential nodes) does not vanish in the realizations of the reading
(`runRealK_spec`, `runTrigNK_spec`). This file checks such a `W` and proves it nonzero.

**The normal form** (`nf`): `W` is read as a sum of terms
`(a + b j) · exp(h_r + j h_i) · ∏ u_p ^ v_p` with `a, b, h_r, h_i ∈ ℚ`, `j = ±i`, `u_p` the
values of *pivot* nodes (`Tm`, `Tm.ev`); the leaves are rational numbers, `κ` (the term `j`) and
nodes read by a table (`look`). Products of sums are expanded, an inverse is taken of one term
only. `nf_sound`: the value of `W` under any realization `ρ'` that agrees with the table is
`φ` of the value of the normal form.

**The test** (`lwOK`): every term has the same monomial `∏ u_p ^ v_p`, and after merging the
terms with the same constant exponent `h_r + j h_i`, one merged coefficient is nonzero. Then the
value is `∏ u_p^{v_p}` times `∑ c_k e^{β_k}` with distinct algebraic `β_k` and algebraic
`c_k`, not all zero: not zero by **`lindemannWeierstrass_ne_zero`** (`lw_ne`).

**The real functions** (`runRealK_real`): for `runRealK` (sums of exponentials of polynomials,
`exp(x²) + exp(x² + 1)`), the table reads `exp(p)` for a polynomial `p` as `e^{p − p_s} u_s`,
`p_s` the pivot of its class (`p − p_s` constant), and the theorem: a `some (some w)` answer with
`lwChk e w` means that the function has no elementary integral, with no hypothesis left.

**Sines and cosines** (`tokn_real`): for the deciders `TOKN` (`tDecideXPCKM`, `tDecideXLCKM`,
`tDecideXBCKM`: `runTrigNK` on the reading through `τⱼ = exp(i bⱼ)`), the model is the germ field
of the shadow and the nodes `τⱼ` (`eT`), with `sin bⱼ = (τⱼ − 1/τⱼ)/(2i)`, `cos bⱼ = (τⱼ + 1/τⱼ)/2`
(`sinG`, `cosG`). The hypotheses of `TOKN` are proved, the generation included, and the table
`lookT` reads `exp(i b)` for a polynomial argument `b` as `e^{j(B − B_k)} u_k`, where
`u_k = C_k + j S_k` (`= τ_k` or `1/τ_k` as `j = i` or `j = −i`); this is `lwChkT`.

`#print axioms runRealK_real`, `#print axioms tokn_real`: `propext`, `Classical.choice`,
`Quot.sound`, `RTB.Schanuel.schanuel`.
-/

open Polynomial Differential Filter

set_option linter.unusedSectionVars false

namespace Uni.LW

open CPoly Biquad

/-! ### Terms and their values -/

/-- A term `(a + b j) · exp(hr + j hi) · ∏ u_p ^ v_p`. -/
structure Tm where
  a : ℚ
  b : ℚ
  hr : ℚ
  hi : ℚ
  v : List ℤ

/-- Sum of exponent vectors. -/
def vadd : List ℤ → List ℤ → List ℤ
  | [], w => w
  | k :: v, [] => k :: v
  | k :: v, l :: w => (k + l) :: vadd v w

/-- Negated exponent vector. -/
def vneg (v : List ℤ) : List ℤ := v.map (- ·)

def Tm.mul (s t : Tm) : Tm :=
  ⟨s.a * t.a - s.b * t.b, s.a * t.b + s.b * t.a, s.hr + t.hr, s.hi + t.hi, vadd s.v t.v⟩

def Tm.neg (s : Tm) : Tm := ⟨-s.a, -s.b, s.hr, s.hi, s.v⟩

def Tm.inv (s : Tm) : Tm :=
  ⟨s.a / (s.a ^ 2 + s.b ^ 2), -s.b / (s.a ^ 2 + s.b ^ 2), -s.hr, -s.hi, vneg s.v⟩

/-- **The normal form** of an expression, with the table `look` for the nodes. -/
def nf (look : UE → Option Tm) : UE → Option (List Tm)
  | .x => none
  | .cst q => some [⟨q, 0, 0, 0, []⟩]
  | .add a b => (nf look a).bind fun L ↦ (nf look b).map fun R ↦ L ++ R
  | .mul a b => (nf look a).bind fun L ↦ (nf look b).map fun R ↦
      L.flatMap fun s ↦ R.map fun t ↦ s.mul t
  | .neg a => (nf look a).map fun L ↦ L.map Tm.neg
  | .inv a => (nf look a).bind fun L ↦ match L with
      | [s] => if s.a ^ 2 + s.b ^ 2 = 0 then none else some [s.inv]
      | _ => none
  | .root n a => if n = 2 ∧ a = .cst (-1) then some [⟨0, 1, 0, 0, []⟩]
      else (look (.root n a)).map ([·])
  | .exp a => (look (.exp a)).map ([·])
  | .log a => (look (.log a)).map ([·])
  | .atan a => (look (.atan a)).map ([·])

variable {E : Type*} [Field E] [Algebra ℂ E]

/-- The monomial `∏ u_p ^ v_p`. -/
noncomputable def mono : List E → List ℤ → E
  | u :: us, k :: v => u ^ k * mono us v
  | _, _ => 1

/-- The value of a term. -/
noncomputable def Tm.ev (j : ℂ) (us : List E) (s : Tm) : E :=
  algebraMap ℂ E ((s.a + s.b * j) * Complex.exp (s.hr + j * s.hi)) * mono us s.v

lemma mono_vadd : ∀ (us : List E), (∀ u ∈ us, u ≠ 0) → ∀ v w : List ℤ,
    mono us (vadd v w) = mono us v * mono us w
  | [], _, v, w => by cases v <;> cases w <;> simp [mono]
  | u :: us, hu, [], w => by simp [mono, vadd]
  | u :: us, hu, k :: v, [] => by simp [mono, vadd]
  | u :: us, hu, k :: v, l :: w => by
    simp only [vadd, mono]
    rw [mono_vadd us (fun u' h ↦ hu u' (List.mem_cons_of_mem _ h)) v w,
      zpow_add₀ (hu u List.mem_cons_self)]
    ring

lemma mono_vneg : ∀ (us : List E) (v : List ℤ), mono us (vneg v) = (mono us v)⁻¹
  | [], v => by cases v <;> simp [mono]
  | u :: us, [] => by simp [mono, vneg]
  | u :: us, k :: v => by
    have := mono_vneg us v
    simp only [vneg, List.map_cons, mono] at this ⊢
    rw [this, zpow_neg, mul_inv]

lemma mono_ne : ∀ (us : List E), (∀ u ∈ us, u ≠ 0) → ∀ v : List ℤ, mono us v ≠ 0
  | [], _, v => by cases v <;> simp [mono]
  | u :: us, _, [] => by simp [mono]
  | u :: us, hu, k :: v => by
    simp only [mono]
    exact mul_ne_zero (zpow_ne_zero _ (hu u List.mem_cons_self))
      (mono_ne us (fun u' h ↦ hu u' (List.mem_cons_of_mem _ h)) v)

lemma mono_zero : ∀ (us : List E) (v : List ℤ), v.all (fun k ↦ decide (k = 0)) = true →
    mono us v = 1
  | [], v, _ => by cases v <;> simp [mono]
  | u :: us, [], _ => by simp [mono]
  | u :: us, k :: v, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [mono, h.1, zpow_zero, one_mul]
    exact mono_zero us v h.2

lemma mono_single : ∀ (us : List E) (k : ℕ), mono us (List.replicate k 0 ++ [1]) = us.getD k 1
  | [], k => by cases k <;> simp [mono]
  | u :: us, 0 => by simp [mono]
  | u :: us, k + 1 => by
    simp only [List.replicate_succ, List.cons_append, mono, zpow_zero, one_mul,
      List.getD_cons_succ]
    exact mono_single us k

variable (j : ℂ) (us : List E)

lemma ev_mul (hj : j ^ 2 = -1) (hus : ∀ u ∈ us, u ≠ 0) (s t : Tm) :
    (s.mul t).ev j us = s.ev j us * t.ev j us := by
  simp only [Tm.ev, Tm.mul]
  rw [mono_vadd us hus]
  have : ((((s.a * t.a - s.b * t.b : ℚ) : ℂ) + ((s.a * t.b + s.b * t.a : ℚ) : ℂ) * j) *
      Complex.exp (((s.hr + t.hr : ℚ) : ℂ) + j * ((s.hi + t.hi : ℚ) : ℂ))) =
      (((s.a : ℂ) + (s.b : ℂ) * j) * Complex.exp ((s.hr : ℂ) + j * (s.hi : ℂ))) *
      (((t.a : ℂ) + (t.b : ℂ) * j) * Complex.exp ((t.hr : ℂ) + j * (t.hi : ℂ))) := by
    have he : Complex.exp (((s.hr + t.hr : ℚ) : ℂ) + j * ((s.hi + t.hi : ℚ) : ℂ)) =
        Complex.exp ((s.hr : ℂ) + j * (s.hi : ℂ)) * Complex.exp ((t.hr : ℂ) + j * (t.hi : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [he]; push_cast
    linear_combination (-(s.b : ℂ) * t.b * Complex.exp ((s.hr : ℂ) + j * (s.hi : ℂ)) *
      Complex.exp ((t.hr : ℂ) + j * (t.hi : ℂ))) * hj
  rw [this, map_mul]; ring

lemma ev_neg (s : Tm) : s.neg.ev j us = -s.ev j us := by
  simp only [Tm.ev, Tm.neg]
  rw [← neg_mul, ← map_neg]
  congr 2
  push_cast; ring

lemma coef_ne (hj : j ^ 2 = -1) {a b : ℚ} (h : a ^ 2 + b ^ 2 ≠ 0) : (a : ℂ) + b * j ≠ 0 := by
  intro h0
  by_cases hb : b = 0
  · subst hb
    apply h; simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h0; simp [h0]
  · have hjq : j = ((-a / b : ℚ) : ℂ) := by
      push_cast
      have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
      field_simp
      linear_combination h0
    rw [hjq] at hj
    have : (-a / b) ^ 2 = (-1 : ℚ) := by exact_mod_cast hj
    nlinarith [sq_nonneg (-a / b)]

lemma ev_inv (hj : j ^ 2 = -1) (s : Tm) (hd : s.a ^ 2 + s.b ^ 2 ≠ 0) :
    s.inv.ev j us = (s.ev j us)⁻¹ := by
  simp only [Tm.ev, Tm.inv]
  rw [mono_vneg, mul_inv, ← map_inv₀]
  congr 2
  have hc := coef_ne j hj hd
  have hd' : ((s.a : ℂ) ^ 2 + (s.b : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd
  push_cast
  rw [mul_inv, ← Complex.exp_neg]
  congr 1
  · field_simp
    linear_combination (-(s.b : ℂ) ^ 2) * hj
  · ring_nf

lemma sum_flatMap (hj : j ^ 2 = -1) (hus : ∀ u ∈ us, u ≠ 0) (L R : List Tm) :
    ((L.flatMap fun s ↦ R.map fun t ↦ s.mul t).map (Tm.ev j us)).sum =
      (L.map (Tm.ev j us)).sum * (R.map (Tm.ev j us)).sum := by
  induction L with
  | nil => simp
  | cons s L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
      add_mul, List.map_map]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun t _ ↦ ev_mul j us hj hus s t

variable {M : Type*} [Field M]

/-- **The normal form is sound**: the value of the expression is `φ` of the value of its normal
form, for a realization that agrees with the table. -/
theorem nf_sound (hj : j ^ 2 = -1) (hus : ∀ u ∈ us, u ≠ 0) (φ : E →+* M) (x' : M)
    (ρ' : UE → M) (look : UE → Option Tm) (hκ : ρ' UT.kap = φ (algebraMap ℂ E j))
    (hlook : ∀ n t, look n = some t → ρ' n = φ (t.ev j us)) :
    ∀ (w : UE) (L : List Tm), nf look w = some L → UE.val x' ρ' w = φ ((L.map (Tm.ev j us)).sum)
  | .x, L, h => by simp [nf] at h
  | .cst q, L, h => by
    simp only [nf, Option.some.injEq] at h; subst h
    simp [Tm.ev, mono, UE.val]
  | .add a b, L, h => by
    obtain ⟨L₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨L₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, nf_sound hj hus φ x' ρ' look hκ hlook a L₁ h₁,
      nf_sound hj hus φ x' ρ' look hκ hlook b L₂ h₂, List.map_append, List.sum_append, map_add]
  | .mul a b, L, h => by
    obtain ⟨L₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨L₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, nf_sound hj hus φ x' ρ' look hκ hlook a L₁ h₁,
      nf_sound hj hus φ x' ρ' look hκ hlook b L₂ h₂, sum_flatMap j us hj hus, map_mul]
  | .neg a, L, h => by
    obtain ⟨L₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, nf_sound hj hus φ x' ρ' look hκ hlook a L₁ h₁, List.map_map]
    have : (L₁.map (Tm.ev j us ∘ Tm.neg)) = L₁.map (fun s ↦ -Tm.ev j us s) :=
      List.map_congr_left fun s _ ↦ ev_neg j us s
    have hn : ∀ L : List Tm, (L.map fun s ↦ -Tm.ev j us s).sum = -(L.map (Tm.ev j us)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [this, hn, map_neg]
  | .inv a, L, h => by
    obtain ⟨L₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    match L₁, h with
    | [s], h =>
      by_cases hd : s.a ^ 2 + s.b ^ 2 = 0
      · simp [hd] at h
      · simp only [hd, if_false, Option.some.injEq] at h; subst h
        rw [UE.val, nf_sound hj hus φ x' ρ' look hκ hlook a [s] h₁]
        simp [ev_inv j us hj s hd, map_inv₀]
    | [], h => simp at h
    | _ :: _ :: _, h => simp at h
  | .root n a, L, h => by
    by_cases hk : n = 2 ∧ a = .cst (-1)
    · obtain ⟨rfl, rfl⟩ := hk
      simp only [nf, and_self, if_true, Option.some.injEq] at h; subst h
      change ρ' UT.kap = _
      rw [hκ]; simp [Tm.ev, mono]
    · simp only [nf, hk, if_false] at h
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      change ρ' _ = _
      rw [hlook _ _ ht]; simp
  | .exp a, L, h => by
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    change ρ' _ = _
    rw [hlook _ _ ht]; simp
  | .log a, L, h => by
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    change ρ' _ = _
    rw [hlook _ _ ht]; simp
  | .atan a, L, h => by
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    change ρ' _ = _
    rw [hlook _ _ ht]; simp

/-! ### The test -/

/-- Insert a coefficient `c` at the key `k`. -/
def mergeIns (k c : ℚ × ℚ) : List ((ℚ × ℚ) × (ℚ × ℚ)) → List ((ℚ × ℚ) × (ℚ × ℚ))
  | [] => [(k, c)]
  | (k', c') :: rest => if k = k' then (k', (c'.1 + c.1, c'.2 + c.2)) :: rest
      else (k', c') :: mergeIns k c rest

/-- The terms merged by their constant exponents. -/
def merge (L : List Tm) : List ((ℚ × ℚ) × (ℚ × ℚ)) :=
  L.foldr (fun s acc ↦ mergeIns (s.hr, s.hi) (s.a, s.b) acc) []

/-- **The test**: one monomial, and a nonzero merged coefficient. -/
def lwOK : List Tm → Bool
  | [] => false
  | s :: L => (s :: L).all (fun t ↦ (vadd t.v (vneg s.v)).all (fun k ↦ decide (k = 0))) &&
      (merge (s :: L)).any (fun kc ↦ decide (kc.2 ≠ (0, 0)))

/-- The value of a merged entry. -/
noncomputable def cv (kc : (ℚ × ℚ) × (ℚ × ℚ)) : ℂ :=
  ((kc.2.1 : ℂ) + kc.2.2 * j) * Complex.exp (kc.1.1 + j * kc.1.2)

lemma sum_mergeIns (k c : ℚ × ℚ) : ∀ acc : List ((ℚ × ℚ) × (ℚ × ℚ)),
    ((mergeIns k c acc).map (cv j)).sum = cv j (k, c) + (acc.map (cv j)).sum
  | [] => by simp [mergeIns]
  | (k', c') :: rest => by
    unfold mergeIns
    split_ifs with hk
    · subst hk; simp only [List.map_cons, List.sum_cons, cv]; push_cast; ring
    · simp only [List.map_cons, List.sum_cons, sum_mergeIns k c rest]; ring

lemma keys_mergeIns (k c : ℚ × ℚ) : ∀ acc : List ((ℚ × ℚ) × (ℚ × ℚ)),
    (acc.map Prod.fst).Nodup → ((mergeIns k c acc).map Prod.fst).Nodup ∧
      ∀ k'' ∈ (mergeIns k c acc).map Prod.fst, k'' = k ∨ k'' ∈ acc.map Prod.fst
  | [], _ => by simp [mergeIns]
  | (k', c') :: rest, hn => by
    unfold mergeIns
    split_ifs with hk
    · refine ⟨by simpa using hn, fun k'' hk'' ↦ Or.inr (by simpa using hk'')⟩
    · rw [List.map_cons, List.nodup_cons] at hn
      obtain ⟨h1, h2⟩ := keys_mergeIns k c rest hn.2
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm ↦ ?_, h1⟩
        rcases h2 k' hm with h | h
        · exact hk h.symm
        · exact hn.1 h
      · intro k'' hk''
        rw [List.map_cons, List.mem_cons] at hk''
        rcases hk'' with rfl | h
        · exact Or.inr (by simp)
        · rcases h2 k'' h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)

lemma merge_sum (L : List Tm) :
    ((merge L).map (cv j)).sum = (L.map fun t ↦ cv j ((t.hr, t.hi), (t.a, t.b))).sum := by
  induction L with
  | nil => simp [merge]
  | cons s L ih =>
    simp only [merge, List.foldr_cons] at ih ⊢
    rw [sum_mergeIns, ih, List.map_cons, List.sum_cons]

lemma merge_nodup (L : List Tm) : ((merge L).map Prod.fst).Nodup := by
  induction L with
  | nil => simp [merge]
  | cons s L ih =>
    simp only [merge, List.foldr_cons] at ih ⊢
    exact (keys_mergeIns _ _ _ ih).1

lemma isAlg_j (hj : j ^ 2 = -1) : IsAlgebraic ℚ j :=
  ⟨X ^ 2 + 1, by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this, by simp [hj]⟩

lemma isAlg_lin (hj : j ^ 2 = -1) (r s : ℚ) : IsAlgebraic ℚ ((r : ℂ) + s * j) := by
  have hr : IsAlgebraic ℚ (r : ℂ) := by
    simpa using (isAlgebraic_algebraMap (A := ℂ) r)
  have hs : IsAlgebraic ℚ (s : ℂ) := by
    simpa using (isAlgebraic_algebraMap (A := ℂ) s)
  exact hr.add (hs.mul (isAlg_j j hj))

lemma lin_inj (hj : j ^ 2 = -1) {r s r' s' : ℚ} (h : (r : ℂ) + j * s = r' + j * s') :
    r = r' ∧ s = s' := by
  by_cases hs : s = s'
  · subst hs; exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩
  · exfalso
    have hd : ((s - s' : ℚ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hs
    have hjq : j = (((r' - r) / (s - s') : ℚ) : ℂ) := by
      push_cast at hd ⊢
      field_simp
      linear_combination h
    rw [hjq] at hj
    have : ((r' - r) / (s - s')) ^ 2 = (-1 : ℚ) := by exact_mod_cast hj
    nlinarith [sq_nonneg ((r' - r) / (s - s'))]

/-- **Lindemann–Weierstrass on the merged list**. -/
lemma merged_ne (hj : j ^ 2 = -1) (ML : List ((ℚ × ℚ) × (ℚ × ℚ)))
    (hn : (ML.map Prod.fst).Nodup) (h : ML.any (fun kc ↦ decide (kc.2 ≠ (0, 0))) = true) :
    (ML.map (cv j)).sum ≠ 0 := by
  have hsum : (ML.map (cv j)).sum = ∑ i : Fin ML.length,
      ((ML[i].2.1 : ℂ) + ML[i].2.2 * j) * Complex.exp (ML[i].1.1 + j * ML[i].1.2) := by
    rw [← Fin.sum_univ_getElem (ML.map (cv j))]
    exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ (fun i ↦ by simp [cv])
  rw [hsum]
  apply RTB.Schanuel.lindemannWeierstrass_ne_zero
  · intro i i' hii
    have := lin_inj j hj hii
    have hk : ML[i].1 = ML[i'].1 := Prod.ext this.1 this.2
    have := (List.Nodup.getElem_inj_iff hn (i := i) (hi := by simp) (j := i')
      (hj := by simp)).mp (by simpa using hk)
    exact Fin.ext this
  · intro i
    have := isAlg_lin j hj (ML[i].1.1) (ML[i].1.2)
    rwa [mul_comm] at this
  · intro i; exact isAlg_lin j hj _ _
  · obtain ⟨kc, hkc, hne⟩ := List.any_eq_true.mp h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hkc
    refine ⟨⟨i, hi⟩, coef_ne j hj ?_⟩
    intro h0
    change ML[i].2.1 ^ 2 + ML[i].2.2 ^ 2 = 0 at h0
    apply (decide_eq_true_iff.mp hne)
    have h1 : ML[i].2.1 = 0 := by nlinarith [sq_nonneg ML[i].2.1, sq_nonneg ML[i].2.2]
    have h2 : ML[i].2.2 = 0 := by nlinarith [sq_nonneg ML[i].2.1, sq_nonneg ML[i].2.2]
    exact Prod.ext h1 h2

/-- **The value of a normal form that passes the test is not zero.** -/
theorem lw_ne (hj : j ^ 2 = -1) (hus : ∀ u ∈ us, u ≠ 0) (L : List Tm) (h : lwOK L = true) :
    (L.map (Tm.ev j us)).sum ≠ 0 := by
  match L, h with
  | s :: L', h =>
    simp only [lwOK, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hv, hm⟩ := h
    have hev : ∀ t ∈ s :: L', t.ev j us =
        algebraMap ℂ E (cv j ((t.hr, t.hi), (t.a, t.b))) * mono us s.v := by
      intro t ht
      have h1 := mono_zero us _ (List.all_eq_true.mpr (hv t ht))
      rw [mono_vadd us hus, mono_vneg] at h1
      have h2 : mono us t.v = mono us s.v := by
        have hne := mono_ne us hus s.v
        field_simp at h1
        exact h1
      simp only [Tm.ev, cv, h2]
    rw [List.map_congr_left hev, List.sum_map_mul_right]
    have hs : (List.map (fun a ↦ algebraMap ℂ E (cv j ((a.hr, a.hi), a.a, a.b))) (s :: L')).sum =
        algebraMap ℂ E (((s :: L').map fun t ↦ cv j ((t.hr, t.hi), (t.a, t.b))).sum) := by
      rw [map_list_sum, List.map_map]; rfl
    rw [hs, ← merge_sum]
    exact mul_ne_zero ((_root_.map_ne_zero _).mpr (merged_ne j hj _ (merge_nodup _) hm))
      (mono_ne us hus _)

/-! ### The table for sums of exponentials of polynomials -/

/-- A constant coefficient list. -/
def isC (q : CPoly ℚ) : Bool := (q.drop 1).all fun c ↦ decide (c = 0)

/-- A polynomial with rational coefficients (`polyOf`, with inverses of nonzero constants). -/
def polyQ : UE → Option (CPoly ℚ)
  | .x => some [0, 1]
  | .cst q => some [q]
  | .add a b => (polyQ a).bind fun p ↦ (polyQ b).map fun q ↦ CPoly.add p q
  | .mul a b => (polyQ a).bind fun p ↦ (polyQ b).map fun q ↦ CPoly.mul p q
  | .neg a => (polyQ a).map CPoly.neg
  | .inv a => (polyQ a).bind fun p ↦
      if isC p = true ∧ p.headD 0 ≠ 0 then some [(p.headD 0)⁻¹] else none
  | .root _ _ => none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

/-- The exponential nodes with a polynomial argument. -/
def tab (nodes : List UE) : List (UE × CPoly ℚ) :=
  nodes.filterMap fun n ↦ match n with
    | .exp a => (polyQ a).map fun p ↦ (a, p)
    | _ => none

/-- One pivot for each class of non-constant polynomials up to constants. -/
def pivots (T : List (UE × CPoly ℚ)) : List (UE × CPoly ℚ) :=
  T.foldl (fun acc ap ↦ if isC ap.2 || acc.any (fun bq ↦ isC (CPoly.sub ap.2 bq.2)) then acc
    else acc ++ [ap]) []

/-- The pivots are exponential nodes with their polynomials. -/
def pvOK (nodes : List UE) (pv : List (UE × CPoly ℚ)) : Bool :=
  pv.all fun bq ↦ decide (UE.exp bq.1 ∈ nodes) && decide (polyQ bq.1 = some bq.2)

/-- **The table**: `exp(i·0) = 1`; `exp(p)` for a node with a polynomial argument is
`e^{p − p_k} u_k` with the pivot `k` of its class, or the constant `e^p`. -/
def lookR (nodes : List UE) (pv : List (UE × CPoly ℚ)) (n : UE) : Option Tm :=
  if n = UT.tau (.cst 0) then some ⟨1, 0, 0, 0, []⟩ else
  match n with
  | .exp a =>
    if UE.exp a ∈ nodes then
      match polyQ a with
      | none => none
      | some p =>
        if isC p then some ⟨1, 0, p.headD 0, 0, []⟩ else
        match pv.findIdx? (fun bq ↦ isC (CPoly.sub p bq.2)) with
        | none => none
        | some k => some ⟨1, 0, (CPoly.sub p (pv.getD k default).2).headD 0, 0,
            List.replicate k 0 ++ [1]⟩
    else none
  | _ => none

/-- **The check of `W ≠ 0`** for an expression `e` without `i`. -/
def lwChk (e w : UE) : Bool :=
  let pv := pivots (tab e.nodes)
  pvOK e.nodes pv && match nf (lookR e.nodes pv) w with
    | some L => lwOK L
    | none => false

lemma toPoly_zero_of_all : ∀ q : CPoly ℚ, q.all (fun c ↦ decide (c = 0)) = true →
    CPoly.toPoly q = 0
  | [], _ => rfl
  | c :: q, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [CPoly.toPoly_cons, h.1, toPoly_zero_of_all q h.2]; simp

lemma isC_P {q : CPoly ℚ} (h : isC q = true) (z : ℂ) : P z q = ((q.headD 0 : ℚ) : ℂ) := by
  cases q with
  | nil => simp [P]
  | cons c q =>
    simp only [isC, List.drop_succ_cons, List.drop_zero] at h
    simp [P, CPoly.toPoly_cons, toPoly_zero_of_all q h]

lemma fv_poly (ov : UE → Option ℂ) :
    ∀ (a : UE) (p : CPoly ℚ), polyQ a = some p → ∀ z, RM.fv ov a z = P z p
  | .x, p, h, z => by obtain rfl := Option.some.inj h; simp [RM.fv, P_X]
  | .cst q, p, h, z => by obtain rfl := Option.some.inj h; simp [RM.fv, P_cst]
  | .add a b, p, h, z => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [RM.fv, Pi.add_apply]; rw [fv_poly ov a p₁ h₁, fv_poly ov b p₂ h₂, P_add]
  | .mul a b, p, h, z => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [RM.fv, Pi.mul_apply]; rw [fv_poly ov a p₁ h₁, fv_poly ov b p₂ h₂, P_mul]
  | .neg a, p, h, z => by
    obtain ⟨p₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [RM.fv, Pi.neg_apply]; rw [fv_poly ov a p₁ h₁, P_neg]
  | .inv a, p, h, z => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    simp only [RM.fv, Pi.inv_apply]
    rw [fv_poly ov a p₁ h₁, isC_P hc.1, P_cst, Rat.cast_inv]
  | .root _ _, _, h, _ => by simp [polyQ] at h
  | .exp _, _, h, _ => by simp [polyQ] at h
  | .log _, _, h, _ => by simp [polyQ] at h
  | .atan _, _, h, _ => by simp [polyQ] at h

section Real

open RM RTB.Germ RTB.Germ.Mer

variable {z₀ : ℂ} {e : UE}

local notation "ov₀" => (fun _ : UE ↦ (none : Option ℂ))

/-- A node `exp(p)` with constant `p`: the constant `e^p`. -/
lemma ρR_expC (hg : Good z₀ ov₀ e) {a : UE} (ha : UE.exp a ∈ e.nodes) {p : CPoly ℚ}
    (hp : polyQ a = some p) (hc : isC p = true) :
    ρR z₀ ov₀ e (.exp a) = algebraMap ℂ (RM.RF z₀ ov₀ e) (Complex.exp ((p.headD 0 : ℚ) : ℂ)) := by
  refine ρR_const ha ?_ (good_of_node e hg _ ha)
  rw [fv_exp_none rfl]
  funext z
  rw [fv_poly _ a p hp z, isC_P hc]

/-- Two nodes `exp(p)`, `exp(q)` with constant `p − q = h`: `e^p = e^h e^q`. -/
lemma ρR_expR (hg : Good z₀ ov₀ e) {a b : UE} (ha : UE.exp a ∈ e.nodes)
    (hb : UE.exp b ∈ e.nodes) {p q : CPoly ℚ} (hp : polyQ a = some p) (hq : polyQ b = some q)
    (hc : isC (CPoly.sub p q) = true) :
    ρR z₀ ov₀ e (.exp a) = algebraMap ℂ (RM.RF z₀ ov₀ e)
      (Complex.exp (((CPoly.sub p q).headD 0 : ℚ) : ℂ)) * ρR z₀ ov₀ e (.exp b) := by
  have hga := good_of_node e hg _ ha
  have hgb := good_of_node e hg _ hb
  apply Subtype.ext
  rw [IntermediateField.coe_mul, ρR_coe ha, ρR_coe hb, ρM_eq (mer _ hga), ρM_eq (mer _ hgb)]
  change _ = algebraMap ℂ (Mer z₀) _ * _
  rw [Mer.algebraMap_eq, mk_mul, mk_eq_mk]
  refine Eventually.of_forall fun z ↦ ?_
  simp only [Pi.mul_apply]
  rw [fv_exp_none rfl, fv_exp_none rfl]
  simp only
  rw [fv_poly _ a p hp z, fv_poly _ b q hq z, ← Complex.exp_add, ← isC_P hc z, P_sub]
  ring_nf

lemma lookR_sound (hg : Good z₀ ov₀ e) (nodes : List UE) (hsub : ∀ s ∈ nodes, s ∈ e.nodes)
    (pv : List (UE × CPoly ℚ))
    (hpv : pvOK nodes pv = true) (j : ℂ) {M : Type*} [Field M] (φ : RM.RF z₀ ov₀ e →+* M)
    (ρ' : UE → M) (n : UE) (h0 : ρ' (UT.tau (.cst 0)) = 1 ∨ n ≠ UT.tau (.cst 0))
    (hρ : ∀ s ∈ nodes, ρ' s = φ (ρR z₀ ov₀ e s)) (t : Tm) (ex : List (RM.RF z₀ ov₀ e))
    (ht : lookR nodes pv n = some t) :
    ρ' n = φ (t.ev j ((pv.map fun bq ↦ ρR z₀ ov₀ e (.exp bq.1)) ++ ex)) := by
  unfold lookR at ht
  split_ifs at ht with hn
  · obtain rfl := Option.some.inj ht
    rcases h0 with h0 | h0
    · rw [hn, h0]; simp [Tm.ev, mono]
    · exact absurd hn h0
  · match n, ht with
    | .exp a, ht =>
      simp only at ht
      split_ifs at ht with ha
      match hp : polyQ a, ht with
      | none, ht => simp at ht
      | some p, ht =>
        simp only at ht
        split_ifs at ht with hc
        · obtain rfl := Option.some.inj ht
          rw [hρ _ ha, ρR_expC hg (hsub _ ha) hp hc]
          simp [Tm.ev, mono]
        · cases hk : pv.findIdx? (fun bq ↦ isC (CPoly.sub p bq.2)) with
          | none => rw [hk] at ht; simp at ht
          | some k =>
            rw [hk] at ht
            obtain rfl := Option.some.inj ht
            obtain ⟨hkl, hkp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
            have hmem := List.getElem_mem hkl
            simp only [pvOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpv
            obtain ⟨hb, hq⟩ := hpv _ hmem
            rw [hρ _ ha, ρR_expR hg (hsub _ ha) (hsub _ hb) hp hq hkp]
            have hkl' : k < (pv.map fun bq ↦ ρR z₀ ov₀ e (.exp bq.1)).length := by simpa using hkl
            simp only [Tm.ev, mono_single, List.getD_append _ _ _ _ hkl',
              List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hkl, Option.map_some, Option.getD_some]
            simp

/-- **`runRealK` decides the functions, `W ≠ 0` discharged**: an answer `some r` of `runRealK D`
for a correct `D` means that the function `e(z)` has no elementary integral (in the differential
field of the germs at `z₀` of the functions), when the constant `W` of `r = some W` passes the
check `lwChk` (Lindemann–Weierstrass). -/
theorem runRealK_real (D : UE → Option (Option UE)) (hD : UOKN D) {e : UE} {r : Option UE}
    (h : runRealK D e = some r) (z₀ : ℂ) (hg : Good z₀ ov₀ e)
    (hw : ∀ w, r = some w → lwChk e w = true) :
    ¬ HasElementaryIntegral (gR z₀ ov₀ e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov₀ e)
  refine runRealK_spec D hD e r h (fun _ ↦ rfl) (xR z₀ ov₀ e) (ρR z₀ ov₀ e) (xR_deriv e)
    (realizes_R e hg) (gen_R e hg) ?_
  intro w hwr M _ φ i hi ρ' hκ h0 hρ
  have hchk := hw w hwr
  simp only [lwChk, Bool.and_eq_true] at hchk
  obtain ⟨hpv, hL⟩ := hchk
  set pv := pivots (tab e.nodes)
  match hn : nf (lookR e.nodes pv) w, hL with
  | some L, hL =>
    -- `i = φ(j)` with `j = ±I`
    have hI : (φ (algebraMap ℂ _ Complex.I)) ^ 2 = -1 := by
      rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_neg, map_one, map_one]
    obtain ⟨j, hj, hij⟩ : ∃ j : ℂ, j ^ 2 = -1 ∧ i = φ (algebraMap ℂ _ j) := by
      have : (i - φ (algebraMap ℂ _ Complex.I)) * (i + φ (algebraMap ℂ _ Complex.I)) = 0 := by
        linear_combination hi - hI
      rcases mul_eq_zero.mp this with h | h
      · exact ⟨Complex.I, Complex.I_sq, by linear_combination h⟩
      · exact ⟨-Complex.I, by rw [neg_sq, Complex.I_sq], by
          rw [map_neg, map_neg]; linear_combination h⟩
    set us := pv.map fun bq ↦ ρR z₀ ov₀ e (.exp bq.1)
    have hus : ∀ u ∈ us, u ≠ 0 := by
      intro u hu
      obtain ⟨bq, hbq, rfl⟩ := List.mem_map.mp hu
      simp only [pvOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpv
      exact ((realizes_R e hg).2.1 _ (hpv bq hbq).1).2
    rw [nf_sound j us hj hus φ (φ (xR z₀ ov₀ e)) ρ' (lookR e.nodes pv) (by rw [hκ, hij])
      (fun n t ht ↦ by
        have := lookR_sound hg e.nodes (fun _ h ↦ h) pv hpv j φ ρ' n (Or.inl h0) hρ t [] ht
        rwa [List.append_nil] at this) w L hn]
    exact (map_ne_zero φ).mpr (lw_ne j us hj hus L hL)


lemma ρR_exp_diff (hg : Good z₀ ov₀ e) {a b : UE} (ha : UE.exp a ∈ e.nodes)
    (hb : UE.exp b ∈ e.nodes) (c : ℂ) (hc : ∀ z, fv ov₀ a z = c + fv ov₀ b z) :
    ρR z₀ ov₀ e (.exp a) = algebraMap ℂ (RM.RF z₀ ov₀ e) (Complex.exp c) * ρR z₀ ov₀ e (.exp b) := by
  have hga := good_of_node e hg _ ha
  have hgb := good_of_node e hg _ hb
  apply Subtype.ext
  rw [IntermediateField.coe_mul, ρR_coe ha, ρR_coe hb, ρM_eq (mer _ hga), ρM_eq (mer _ hgb)]
  change _ = algebraMap ℂ (Mer z₀) _ * _
  rw [Mer.algebraMap_eq, mk_mul, mk_eq_mk]
  refine Eventually.of_forall fun z ↦ ?_
  simp only [Pi.mul_apply]
  rw [fv_exp_none rfl, fv_exp_none rfl]
  simp only
  rw [hc z, Complex.exp_add]

lemma ρR_exp_cst (hg : Good z₀ ov₀ e) {a : UE} (ha : UE.exp a ∈ e.nodes) (c : ℂ)
    (hc : ∀ z, fv ov₀ a z = c) :
    ρR z₀ ov₀ e (.exp a) = algebraMap ℂ (RM.RF z₀ ov₀ e) (Complex.exp c) := by
  refine ρR_const ha ?_ (good_of_node e hg _ ha)
  rw [fv_exp_none rfl]
  funext z
  rw [hc z]

lemma alg_deriv (c : ℂ) : (algebraMap ℂ (RM.RF z₀ ov₀ e) c)′ = 0 := by
  letI := cDiff
  apply Subtype.ext
  rw [DF_deriv]
  exact deriv_algebraMap _

end Real

/-! ### Sines and cosines: `runTrigNK` and the deciders `TOKN` -/

/-- The argument of a node `exp(i b)`. -/
def tauArg? : UE → Option UE
  | .exp (.mul k b) => if k = UT.kap then some b else none
  | _ => none

lemma tauArg?_eq : ∀ {n b : UE}, tauArg? n = some b → n = UT.tau b
  | .exp (.mul k b'), b, h => by
    simp only [tauArg?] at h
    split_ifs at h with hk
    obtain rfl := Option.some.inj h
    rw [hk]; rfl
  | .x, _, h => by simp [tauArg?] at h
  | .cst _, _, h => by simp [tauArg?] at h
  | .add _ _, _, h => by simp [tauArg?] at h
  | .mul _ _, _, h => by simp [tauArg?] at h
  | .neg _, _, h => by simp [tauArg?] at h
  | .inv _, _, h => by simp [tauArg?] at h
  | .root _ _, _, h => by simp [tauArg?] at h
  | .log _, _, h => by simp [tauArg?] at h
  | .atan _, _, h => by simp [tauArg?] at h
  | .exp .x, _, h => by simp [tauArg?] at h
  | .exp (.cst _), _, h => by simp [tauArg?] at h
  | .exp (.add _ _), _, h => by simp [tauArg?] at h
  | .exp (.neg _), _, h => by simp [tauArg?] at h
  | .exp (.inv _), _, h => by simp [tauArg?] at h
  | .exp (.root _ _), _, h => by simp [tauArg?] at h
  | .exp (.exp _), _, h => by simp [tauArg?] at h
  | .exp (.log _), _, h => by simp [tauArg?] at h
  | .exp (.atan _), _, h => by simp [tauArg?] at h

lemma tauArg?_tau (b : UE) : tauArg? (UT.tau b) = some b := by
  simp [tauArg?, UT.tau]

/-- The arguments with a polynomial value. -/
def tabT (bs : List UE) : List (ℕ × CPoly ℚ) :=
  (List.range bs.length).filterMap fun m ↦ (polyQ (UTN.arg bs m)).map fun p ↦ (m, p)

/-- One pivot for each class of non-constant polynomial arguments up to constants. -/
def pivotsT (T : List (ℕ × CPoly ℚ)) : List (ℕ × CPoly ℚ) :=
  T.foldl (fun acc ap ↦ if isC ap.2 || acc.any (fun bq ↦ isC (CPoly.sub ap.2 bq.2)) then acc
    else acc ++ [ap]) []

/-- The trigonometric pivots are arguments with their polynomials. -/
def pvTOK (bs : List UE) (pt : List (ℕ × CPoly ℚ)) : Bool :=
  pt.all fun mq ↦ decide (mq.1 < bs.length) && decide (polyQ (UTN.arg bs mq.1) = some mq.2)

/-- **The table with sines and cosines**: `exp(i b)` for an argument `b = bₘ` with a polynomial
value `B` is `e^{j(B − B_k)} u_k` (`u_k = C_k + j S_k = e^{j B_k}`), or `e^{j B}` for a constant;
the other nodes as in `lookR`. -/
def lookT (nodes : List UE) (pv : List (UE × CPoly ℚ)) (bs : List UE) (pt : List (ℕ × CPoly ℚ))
    (n : UE) : Option Tm :=
  match tauArg? n with
  | none => lookR nodes pv n
  | some b =>
    match bs.findIdx? (fun b' ↦ decide (b' = b)) with
    | none => none
    | some _ =>
      match polyQ b with
      | none => none
      | some B =>
        if isC B then some ⟨1, 0, 0, B.headD 0, []⟩ else
        match pt.findIdx? (fun mq ↦ isC (CPoly.sub B mq.2)) with
        | none => none
        | some k => some ⟨1, 0, 0, (CPoly.sub B (pt.getD k default).2).headD 0,
            List.replicate (pv.length + k) 0 ++ [1]⟩

/-- **The check of `W ≠ 0`** for the deciders with sines and cosines (`runTrigNK`). -/
def lwChkT (bs : List UE) (e : UTN) (w : UE) : Bool :=
  let nodes := (e.shadow bs).nodes
  let pv := pivots (tab nodes)
  let pt := pivotsT (tabT bs)
  pvOK nodes pv && pvTOK bs pt && match nf (lookT nodes pv bs pt) w with
    | some L => lwOK L
    | none => false

section Trig

open RM RTB.Germ RTB.Germ.Mer

local notation "ov₀" => (fun _ : UE ↦ (none : Option ℂ))

/-- The expression of the model: the shadow and the nodes `exp(i bⱼ)`. -/
def eT (bs : List UE) (e : UTN) : UE := .add (e.shadow bs) (UTN.sumL (bs.map UT.tau))

lemma sumL_mem_nodes : ∀ (L : List UE) (t : UE), t ∈ L → ∀ s ∈ t.nodes, s ∈ (UTN.sumL L).nodes
  | [], _, h, _, _ => by cases h
  | b :: L, t, h, s, hs => by
    simp only [UTN.sumL, UE.nodes]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_left _ hs
    · exact List.mem_append_right _ (sumL_mem_nodes L t h s hs)

lemma arg_eq {bs : List UE} {j : ℕ} (hj : j < bs.length) : UTN.arg bs j = bs[j] := by
  simp [UTN.arg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

lemma arg_mem {bs : List UE} {j : ℕ} (hj : j < bs.length) : UTN.arg bs j ∈ bs := by
  rw [arg_eq hj]; exact List.getElem_mem hj

variable {z₀ : ℂ} {bs : List UE} {e : UTN}

lemma tau_mem {j : ℕ} (hj : j < bs.length) : UT.tau (UTN.arg bs j) ∈ (eT bs e).nodes := by
  have : UT.tau (UTN.arg bs j) ∈ (UT.tau (UTN.arg bs j)).nodes := by simp [UT.tau, UE.nodes]
  exact List.mem_append_right _ (sumL_mem_nodes _ _ (List.mem_map_of_mem (arg_mem hj)) _ this)

lemma kap_mem {j : ℕ} (hj : j < bs.length) : UT.kap ∈ (eT bs e).nodes := by
  have : UT.kap ∈ (UT.tau (UTN.arg bs j)).nodes := by simp [UT.tau, UT.kap, UE.nodes]
  exact List.mem_append_right _ (sumL_mem_nodes _ _ (List.mem_map_of_mem (arg_mem hj)) _ this)

lemma shadow_sub : ∀ s ∈ (e.shadow bs).nodes, s ∈ (eT bs e).nodes :=
  fun _ h ↦ List.mem_append_left _ h

lemma fv_kap (z : ℂ) : fv ov₀ UT.kap z = Complex.I := by
  simp only [UT.kap, fv]
  push_cast
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
    show (Real.pi : ℂ) * Complex.I * (2 : ℂ)⁻¹ = ((Real.pi : ℂ) / 2) * Complex.I by ring,
    Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

variable (z₀ bs e)

/-- `τⱼ = exp(i bⱼ)`. -/
noncomputable def tauG (j : ℕ) : RM.RF z₀ ov₀ (eT bs e) := ρR z₀ ov₀ (eT bs e) (UT.tau (UTN.arg bs j))

/-- `sin bⱼ = (τⱼ − 1/τⱼ)/(2i)`. -/
noncomputable def sinG (j : ℕ) : RM.RF z₀ ov₀ (eT bs e) :=
  algebraMap ℂ _ (2 * Complex.I)⁻¹ * (tauG z₀ bs e j - (tauG z₀ bs e j)⁻¹)

/-- `cos bⱼ = (τⱼ + 1/τⱼ)/2`. -/
noncomputable def cosG (j : ℕ) : RM.RF z₀ ov₀ (eT bs e) :=
  algebraMap ℂ _ (1 / 2) * (tauG z₀ bs e j + (tauG z₀ bs e j)⁻¹)

variable {z₀ bs e}

lemma A_I : algebraMap ℂ (RM.RF z₀ ov₀ (eT bs e)) (2 * Complex.I)⁻¹ *
    algebraMap ℂ _ Complex.I = algebraMap ℂ _ (1 / 2) := by
  rw [← map_mul]; congr 1
  rw [mul_inv, Complex.inv_I]
  linear_combination (-1 / 2 : ℂ) * Complex.I_sq

lemma B_I : algebraMap ℂ (RM.RF z₀ ov₀ (eT bs e)) (1 / 2) * algebraMap ℂ _ Complex.I =
    -algebraMap ℂ _ (2 * Complex.I)⁻¹ := by
  rw [← map_mul, ← map_neg]; congr 1
  rw [mul_inv, Complex.inv_I]; ring

lemma A_sq : algebraMap ℂ (RM.RF z₀ ov₀ (eT bs e)) (2 * Complex.I)⁻¹ ^ 2 =
    -algebraMap ℂ _ (1 / 2) ^ 2 := by
  rw [← map_pow, ← map_pow, ← map_neg]; congr 1
  rw [mul_inv, Complex.inv_I]
  linear_combination (1 / 4 : ℂ) * Complex.I_sq

lemma two_B : (2 : RM.RF z₀ ov₀ (eT bs e)) * algebraMap ℂ _ (1 / 2) = 1 := by
  rw [← map_ofNat (algebraMap ℂ (RM.RF z₀ ov₀ (eT bs e))) 2, ← map_mul]; norm_num

lemma E_I (hg : Good z₀ ov₀ (eT bs e)) (j : ℕ) (hj : j < bs.length) :
    cosG z₀ bs e j + algebraMap ℂ _ Complex.I * sinG z₀ bs e j = tauG z₀ bs e j := by
  have h := A_I (z₀ := z₀) (bs := bs) (e := e)
  simp only [cosG, sinG]
  linear_combination (tauG z₀ bs e j - (tauG z₀ bs e j)⁻¹) * h + tauG z₀ bs e j * two_B

lemma E_nI (hg : Good z₀ ov₀ (eT bs e)) (j : ℕ) (hj : j < bs.length) :
    cosG z₀ bs e j + algebraMap ℂ _ (-Complex.I) * sinG z₀ bs e j = (tauG z₀ bs e j)⁻¹ := by
  have h := A_I (z₀ := z₀) (bs := bs) (e := e)
  simp only [cosG, sinG, map_neg]
  linear_combination -(tauG z₀ bs e j - (tauG z₀ bs e j)⁻¹) * h + (tauG z₀ bs e j)⁻¹ * two_B

lemma τ_ne (hg : Good z₀ ov₀ (eT bs e)) {j : ℕ} (hj : j < bs.length) : tauG z₀ bs e j ≠ 0 :=
  ((realizes_R _ hg).2.1 _ (tau_mem hj)).2

lemma ρR_kap (hg : Good z₀ ov₀ (eT bs e)) {j : ℕ} (hj : j < bs.length) :
    ρR z₀ ov₀ (eT bs e) UT.kap = algebraMap ℂ _ Complex.I :=
  ρR_const (kap_mem hj) (funext fv_kap) (good_of_node _ hg _ (kap_mem hj))

lemma τ_deriv (hg : Good z₀ ov₀ (eT bs e)) {j : ℕ} (hj : j < bs.length) :
    (tauG z₀ bs e j)′ = algebraMap ℂ _ Complex.I *
      (UE.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e)) (UTN.arg bs j))′ * tauG z₀ bs e j := by
  have h := ((realizes_R _ hg).2.1 _ (tau_mem hj)).1
  have hv : UE.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e)) (.mul UT.kap (UTN.arg bs j)) =
      ρR z₀ ov₀ (eT bs e) UT.kap * UE.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
        (UTN.arg bs j) := rfl
  change (ρR z₀ ov₀ (eT bs e) (UE.exp (.mul UT.kap (UTN.arg bs j))))′ = _ at h
  unfold tauG
  rw [show UT.tau (UTN.arg bs j) = UE.exp (.mul UT.kap (UTN.arg bs j)) from rfl, h, hv,
    ρR_kap hg hj, Derivation.leibniz, alg_deriv, smul_zero, add_zero, smul_eq_mul]

lemma τinv_deriv (hg : Good z₀ ov₀ (eT bs e)) {j : ℕ} (hj : j < bs.length) :
    ((tauG z₀ bs e j)⁻¹)′ = -(algebraMap ℂ _ Complex.I *
      (UE.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e)) (UTN.arg bs j))′) *
        (tauG z₀ bs e j)⁻¹ := by
  have hne := τ_ne hg hj
  have h1 : tauG z₀ bs e j * (tauG z₀ bs e j)⁻¹ = 1 := mul_inv_cancel₀ hne
  have h2 := congrArg (fun y ↦ y′) h1
  simp only [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, τ_deriv hg hj] at h2
  apply mul_left_cancel₀ hne
  linear_combination h2

variable (z₀ bs e)

/-- **The functions decide, with `W ≠ 0` checked, for the deciders `TOKN` with sines and
cosines** (`tDecideXPCKM`, `tDecideXLCKM`, `tDecideXBCKM`): in the field of the germs at `z₀`
generated by `z`, the functions of the nodes of the shadow and `exp(i bⱼ)`, with `sin bⱼ`,
`cos bⱼ` read as `sinG`, `cosG`, a `some r` answer means that the value of `e` has no elementary
integral, when the constant `W` of `r = some W` passes `lwChkT`. -/
theorem tokn_real (Dc : List UE → UTN → Option (Option UE)) (hT : TOKN Dc) {r : Option UE}
    (h : Dc bs e = some r) (hg : Good z₀ ov₀ (eT bs e))
    (hw : ∀ w, r = some w → lwChkT bs e w = true) :
    ¬ HasElementaryIntegral (UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (sinG z₀ bs e) (cosG z₀ bs e) e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov₀ (eT bs e))
  set F := RM.RF z₀ ov₀ (eT bs e)
  set x := xR z₀ ov₀ (eT bs e)
  set ρ := ρR z₀ ov₀ (eT bs e)
  have hRe := realizes_R _ hg
  refine hT bs e r h ℂ F (fun _ ↦ rfl) x ρ (sinG z₀ bs e) (cosG z₀ bs e) (xR_deriv _) ?_ ?_ ?_ ?_ ?_ ?_
  · -- `Realizes` on the shadow
    obtain ⟨r1, r2, r3, r4, r5⟩ := hRe
    exact ⟨fun n a hm ↦ r1 n a (shadow_sub _ hm), fun a hm ↦ r2 a (shadow_sub _ hm),
      fun a hm ↦ r3 a (shadow_sub _ hm), fun a hm ↦ r4 a (shadow_sub _ hm),
      fun c hm ↦ r5 c (shadow_sub _ hm)⟩
  · intro j hj
    simp only [sinG, Derivation.leibniz, alg_deriv, smul_zero, add_zero, smul_eq_mul, map_sub,
      τ_deriv hg hj, τinv_deriv hg hj, cosG]
    have hA0 : (algebraMap ℂ (RM.RF z₀ ov₀ (eT bs e)) (2 * Complex.I)⁻¹)′ = 0 := alg_deriv _
    linear_combination (UE.val x ρ (UTN.arg bs j))′ * (tauG z₀ bs e j + (tauG z₀ bs e j)⁻¹) * A_I
      + (tauG z₀ bs e j - (tauG z₀ bs e j)⁻¹) * hA0
  · intro j hj
    simp only [cosG, Derivation.leibniz, alg_deriv, smul_zero, add_zero, smul_eq_mul, map_add,
      τ_deriv hg hj, τinv_deriv hg hj, sinG]
    have hB0 : (algebraMap ℂ (RM.RF z₀ ov₀ (eT bs e)) (1 / 2))′ = 0 := alg_deriv _
    linear_combination (UE.val x ρ (UTN.arg bs j))′ * (tauG z₀ bs e j - (tauG z₀ bs e j)⁻¹) * B_I
      + (tauG z₀ bs e j + (tauG z₀ bs e j)⁻¹) * hB0
  · intro j hj
    have hτσ : tauG z₀ bs e j * (tauG z₀ bs e j)⁻¹ = 1 := mul_inv_cancel₀ (τ_ne hg hj)
    simp only [sinG, cosG]
    linear_combination (tauG z₀ bs e j - (tauG z₀ bs e j)⁻¹) ^ 2 * A_sq +
      4 * algebraMap ℂ F (1 / 2) ^ 2 * hτσ + (2 * algebraMap ℂ F (1 / 2) + 1) * two_B
  · -- generation
    intro z
    have hz := gen_R _ hg z
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hz
    rintro y (rfl | ⟨s, hs, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    · rcases List.mem_append.mp hs with hs | hs
      · exact IntermediateField.subset_adjoin _ _
          (Set.mem_insert_of_mem _ (Or.inr ⟨s, hs, rfl⟩))
      · obtain ⟨t, ht, hst⟩ := UTN.sumL_nodes _ s hs
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        rw [← arg_eq hj] at hst
        simp only [UT.tau, UT.kap, UE.nodes, List.nil_append, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hst
        rcases hst with (rfl | hst) | rfl
        · rw [show UE.root 2 (UE.cst (-1)) = UT.kap from rfl, ρR_kap hg hj]
          exact IntermediateField.algebraMap_mem _ _
        · have : s ∈ (e.shadow bs).nodes :=
            List.mem_append_left _ (sumL_mem_nodes _ _ (arg_mem hj) _ hst)
          exact IntermediateField.subset_adjoin _ _
            (Set.mem_insert_of_mem _ (Or.inr ⟨s, this, rfl⟩))
        · change tauG z₀ bs e j ∈ _
          rw [← E_I hg j hj]
          refine IntermediateField.add_mem _ ?_ (IntermediateField.mul_mem _
            (IntermediateField.algebraMap_mem _ _) ?_)
          · exact IntermediateField.subset_adjoin _ _
              (Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨j, hj, rfl⟩)))
          · exact IntermediateField.subset_adjoin _ _
              (Set.mem_insert_of_mem _ (Or.inl (Or.inl ⟨j, hj, rfl⟩)))
  · -- `W ≠ 0`
    intro w hwr M _ φ i hi ρ' hκ hτ hρ
    have hchk := hw w hwr
    simp only [lwChkT, Bool.and_eq_true] at hchk
    obtain ⟨⟨hpv, hpt⟩, hL⟩ := hchk
    set nodes := (e.shadow bs).nodes
    set pv := pivots (tab nodes)
    set pt := pivotsT (tabT bs)
    match hn : nf (lookT nodes pv bs pt) w, hL with
    | some L, hL =>
      have hI : (φ (algebraMap ℂ F Complex.I)) ^ 2 = -1 := by
        rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_neg, map_one, map_one]
      obtain ⟨jj, hjj, hij⟩ : ∃ jj : ℂ, (jj = Complex.I ∨ jj = -Complex.I) ∧
          i = φ (algebraMap ℂ F jj) := by
        have : (i - φ (algebraMap ℂ F Complex.I)) * (i + φ (algebraMap ℂ F Complex.I)) = 0 := by
          linear_combination hi - hI
        rcases mul_eq_zero.mp this with h | h
        · exact ⟨Complex.I, Or.inl rfl, by linear_combination h⟩
        · exact ⟨-Complex.I, Or.inr rfl, by rw [map_neg, map_neg]; linear_combination h⟩
      have hj2 : jj ^ 2 = -1 := by
        rcases hjj with rfl | rfl
        · exact Complex.I_sq
        · rw [neg_sq, Complex.I_sq]
      -- `C m + jj S m` is `τ m` or `1/τ m`
      have hE : ∀ m < bs.length, cosG z₀ bs e m + algebraMap ℂ F jj * sinG z₀ bs e m =
          if jj = Complex.I then tauG z₀ bs e m else (tauG z₀ bs e m)⁻¹ := by
        intro m hm
        rcases hjj with rfl | rfl
        · rw [if_pos rfl]; exact E_I hg m hm
        · rw [if_neg (by
            intro h
            have := congrArg Complex.im h
            simp at this
            norm_num at this)]
          exact E_nI hg m hm
      have hEne : ∀ m < bs.length, cosG z₀ bs e m + algebraMap ℂ F jj * sinG z₀ bs e m ≠ 0 := by
        intro m hm
        rw [hE m hm]
        split_ifs
        · exact τ_ne hg hm
        · exact inv_ne_zero (τ_ne hg hm)
      -- transport of `τ m = e^{i c} τ k` to `E m = e^{jj c} E k`
      have hEt : ∀ m < bs.length, ∀ k < bs.length, ∀ c : ℂ,
          tauG z₀ bs e m = algebraMap ℂ F (Complex.exp (Complex.I * c)) * tauG z₀ bs e k →
          cosG z₀ bs e m + algebraMap ℂ F jj * sinG z₀ bs e m =
            algebraMap ℂ F (Complex.exp (jj * c)) *
              (cosG z₀ bs e k + algebraMap ℂ F jj * sinG z₀ bs e k) := by
        intro m hm k hk c hc
        rw [hE m hm, hE k hk]
        rcases hjj with rfl | rfl
        · simp only [if_true]; exact hc
        · have hne : -Complex.I ≠ Complex.I := by
            intro h
            have := congrArg Complex.im h
            simp at this
            norm_num at this
          simp only [hne, if_false]
          rw [hc, mul_inv, ← map_inv₀, ← Complex.exp_neg, neg_mul_eq_neg_mul]
      have hEc : ∀ m < bs.length, ∀ c : ℂ,
          tauG z₀ bs e m = algebraMap ℂ F (Complex.exp (Complex.I * c)) →
          cosG z₀ bs e m + algebraMap ℂ F jj * sinG z₀ bs e m =
            algebraMap ℂ F (Complex.exp (jj * c)) := by
        intro m hm c hc
        rw [hE m hm]
        rcases hjj with rfl | rfl
        · simp only [if_true]; exact hc
        · have hne : -Complex.I ≠ Complex.I := by
            intro h
            have := congrArg Complex.im h
            simp at this
            norm_num at this
          simp only [hne, if_false]
          rw [hc, ← map_inv₀, ← Complex.exp_neg, neg_mul_eq_neg_mul]
      simp only [pvTOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpt
      set usE := pv.map fun bq ↦ ρ (.exp bq.1)
      set usT := pt.map fun mq ↦ cosG z₀ bs e mq.1 + algebraMap ℂ F jj * sinG z₀ bs e mq.1
      have hpv' := hpv
      simp only [pvOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpv'
      have hus : ∀ u ∈ usE ++ usT, u ≠ 0 := by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · obtain ⟨bq, hbq, rfl⟩ := List.mem_map.mp hu
          exact (hRe.2.1 _ (shadow_sub _ (hpv' bq hbq).1)).2
        · obtain ⟨mq, hmq, rfl⟩ := List.mem_map.mp hu
          exact hEne _ (hpt mq hmq).1
      have hfvT : ∀ m < bs.length, ∀ B : CPoly ℚ, polyQ (UTN.arg bs m) = some B →
          ∀ z, fv ov₀ (.mul UT.kap (UTN.arg bs m)) z = Complex.I * P z B := by
        intro m hm B hB z
        simp only [fv, Pi.mul_apply]
        rw [fv_kap, fv_poly _ _ B hB z]
      rw [nf_sound jj (usE ++ usT) hj2 hus φ (φ x) ρ' (lookT nodes pv bs pt)
        (by rw [hκ, hij]) ?_ w L hn]
      · exact (map_ne_zero φ).mpr (lw_ne jj _ hj2 hus L hL)
      -- the table
      intro n t ht
      unfold lookT at ht
      cases hta : tauArg? n with
      | none =>
        rw [hta] at ht
        exact lookR_sound hg nodes shadow_sub pv hpv jj φ ρ' n
          (Or.inr fun h ↦ by rw [h, tauArg?_tau] at hta; exact absurd hta (by simp)) hρ t usT ht
      | some b =>
        rw [hta] at ht
        have hnb := tauArg?_eq hta
        subst hnb
        simp only at ht
        cases hm : bs.findIdx? (fun b' ↦ decide (b' = b)) with
        | none => rw [hm] at ht; simp at ht
        | some m =>
          rw [hm] at ht
          obtain ⟨hml, hmp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hm
          have hbm : UTN.arg bs m = b := by rw [arg_eq hml]; simpa using hmp
          simp only at ht
          cases hB : polyQ b with
          | none => rw [hB] at ht; simp at ht
          | some B =>
            rw [hB] at ht
            simp only at ht
            have hτm := hτ m hml
            rw [hbm] at hτm
            rw [hτm, hij, ← map_mul, ← map_add]
            congr 1
            rw [← hbm] at hB
            split_ifs at ht with hc
            · obtain rfl := Option.some.inj ht
              have h1 := hEc m hml ((B.headD 0 : ℚ) : ℂ) (by
                unfold tauG
                refine ρR_exp_cst hg (tau_mem hml) _ fun z ↦ ?_
                rw [hfvT m hml B hB z, isC_P hc])
              rw [h1]; simp [Tm.ev, mono] <;> rfl
            · cases hk : pt.findIdx? (fun mq ↦ isC (CPoly.sub B mq.2)) with
              | none => rw [hk] at ht; simp at ht
              | some k =>
                rw [hk] at ht
                obtain rfl := Option.some.inj ht
                obtain ⟨hkl, hkp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
                obtain ⟨hk1, hk2⟩ := hpt _ (List.getElem_mem hkl)
                have h1 := hEt m hml pt[k].1 hk1 (((CPoly.sub B pt[k].2).headD 0 : ℚ) : ℂ) (by
                  unfold tauG
                  refine ρR_exp_diff hg (tau_mem hml) (tau_mem hk1) _ fun z ↦ ?_
                  rw [hfvT m hml B hB z, hfvT _ hk1 _ hk2 z, ← isC_P hkp z, P_sub]
                  ring)
                rw [h1]
                have hidx : pv.length + k < usE.length + usT.length := by simp [usE, usT, hkl]
                have hget : (usE ++ usT).getD (pv.length + k) 1 =
                    cosG z₀ bs e pt[k].1 + algebraMap ℂ F jj * sinG z₀ bs e pt[k].1 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [usE]),
                    show pv.length + k - usE.length = k by simp [usE]]
                  simp [usT, List.getElem?_eq_getElem hkl]
                simp only [Tm.ev, mono_single, hget, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hkl, Option.getD_some]
                first | (simp; done) | (simp; left; rfl)

end Trig

end Uni.LW
