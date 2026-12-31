import RischTragerBronstein.Computable.CPoly
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# (a255) A checked certificate for the sign of a rational polynomial on a real domain

`posCert gs A cands B fuel = true` proves (`posCert_spec`): at every real `t` where all the
polynomials of `gs` are positive, `0 ≤ A(t)`. The certificate is

* candidates `(o, h, m)` with `A m = o h²` as polynomials and `m = 1` or `m ∈ gs` (`candOK`):
  where the domain polynomials are positive and `o > 0`, `A ≥ 0`;
* a cover of `[-B, B]` by intervals with rational end points found by bisection (`cover`), on
  each of which the interval value (`encl`, Horner in interval arithmetic over `ℚ`) of some `o`
  is positive or that of some `g ∈ gs` is `≤ 0`;
* the same on the two rays `t ≥ B`, `t ≤ -B` by the lower bound `rayLB` (all the partial Horner
  sums at `B` non-negative).

Everything is exact rational arithmetic; the candidates and `B` are proposals (the theorem holds
for any of them). It replaces the sampled sign tests of the reading of the radicals
(`CLI/RadSign.lean`, `RF.positiveOn`).
-/

namespace RTB.RealSign

/-- The value of a coefficient list (constant coefficient first) at a real point. -/
noncomputable def ev (f : CPoly ℚ) (t : ℝ) : ℝ := f.foldr (fun a acc ↦ (a : ℝ) + t * acc) 0

@[simp] lemma ev_nil (t : ℝ) : ev [] t = 0 := rfl

@[simp] lemma ev_cons (a : ℚ) (f : CPoly ℚ) (t : ℝ) : ev (a :: f) t = (a : ℝ) + t * ev f t := rfl

lemma ev_add (p q : CPoly ℚ) (t : ℝ) : ev (CPoly.add p q) t = ev p t + ev q t := by
  induction p generalizing q with
  | nil => simp [CPoly.add]
  | cons a p ih =>
    cases q with
    | nil => simp [CPoly.add]
    | cons b q =>
      simp only [CPoly.add, ev_cons, ih]
      push_cast
      ring

lemma ev_smul (c : ℚ) (p : CPoly ℚ) (t : ℝ) : ev (CPoly.smul c p) t = (c : ℝ) * ev p t := by
  induction p with
  | nil => simp [CPoly.smul]
  | cons a p ih =>
    have h : CPoly.smul c (a :: p) = (c * a) :: CPoly.smul c p := rfl
    rw [h, ev_cons, ev_cons, ih]
    push_cast
    ring

lemma ev_neg (p : CPoly ℚ) (t : ℝ) : ev (CPoly.neg p) t = -ev p t := by
  show ev (CPoly.smul (-1) p) t = -ev p t
  rw [ev_smul]
  push_cast
  ring

lemma ev_mul (p q : CPoly ℚ) (t : ℝ) : ev (CPoly.mul p q) t = ev p t * ev q t := by
  induction p with
  | nil => simp [CPoly.mul]
  | cons a p ih =>
    simp only [CPoly.mul, ev_add, ev_smul, ev_cons, ih]
    push_cast
    ring

lemma ev_isZero (p : CPoly ℚ) (h : CPoly.isZero p = true) (t : ℝ) : ev p t = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [CPoly.isZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h ih
    rw [ev_cons, ih h.2, h.1]
    simp

lemma ev_beq (p q : CPoly ℚ) (h : CPoly.beq p q = true) (t : ℝ) : ev p t = ev q t := by
  have h0 : ev (CPoly.sub p q) t = 0 := ev_isZero (CPoly.sub p q) h t
  have h1 : ev (CPoly.sub p q) t = ev p t - ev q t := by
    show ev (CPoly.add p (CPoly.neg q)) t = _
    rw [ev_add, ev_neg]
    ring
  linarith

/-- `ev` is the evaluation of the polynomial denoted by the list. -/
lemma ev_eq_eval₂ (f : CPoly ℚ) (t : ℝ) :
    ev f t = Polynomial.eval₂ (Rat.castHom ℝ) t (CPoly.toPoly f) := by
  induction f with
  | nil => simp
  | cons a f ih => simp [ih]

/-! ### Interval values -/

/-- An interval `(lo, hi)` that contains the values of `f` on `[a, b]` (Horner). -/
def encl (a b : ℚ) : CPoly ℚ → ℚ × ℚ
  | [] => (0, 0)
  | c :: f =>
    let r := encl a b f
    (c + min (min (a * r.1) (a * r.2)) (min (b * r.1) (b * r.2)),
     c + max (max (a * r.1) (a * r.2)) (max (b * r.1) (b * r.2)))

lemma mul_lower (a b l h t v : ℝ) (ha : a ≤ t) (hb : t ≤ b) (hl : l ≤ v) (hh : v ≤ h) :
    min (min (a * l) (a * h)) (min (b * l) (b * h)) ≤ t * v := by
  rcases le_total 0 v with hv | hv
  · have h1 : a * v ≤ t * v := by nlinarith [mul_nonneg (sub_nonneg.2 ha) hv]
    rcases le_total 0 a with h0 | h0
    · have h2 : a * l ≤ a * v := by nlinarith [mul_nonneg h0 (sub_nonneg.2 hl)]
      exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans h2 h1)
    · have h2 : a * h ≤ a * v := by nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 hh)]
      exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (le_trans h2 h1)
  · have h1 : b * v ≤ t * v := by nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hv)]
    rcases le_total 0 b with h0 | h0
    · have h2 : b * l ≤ b * v := by nlinarith [mul_nonneg h0 (sub_nonneg.2 hl)]
      exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (le_trans h2 h1)
    · have h2 : b * h ≤ b * v := by nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 hh)]
      exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans h2 h1)

lemma mul_upper (a b l h t v : ℝ) (ha : a ≤ t) (hb : t ≤ b) (hl : l ≤ v) (hh : v ≤ h) :
    t * v ≤ max (max (a * l) (a * h)) (max (b * l) (b * h)) := by
  rcases le_total 0 v with hv | hv
  · have h1 : t * v ≤ b * v := by nlinarith [mul_nonneg (sub_nonneg.2 hb) hv]
    rcases le_total 0 b with h0 | h0
    · have h2 : b * v ≤ b * h := by nlinarith [mul_nonneg h0 (sub_nonneg.2 hh)]
      exact le_trans (le_trans h1 h2) (le_trans (le_max_right _ _) (le_max_right _ _))
    · have h2 : b * v ≤ b * l := by nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 hl)]
      exact le_trans (le_trans h1 h2) (le_trans (le_max_left _ _) (le_max_right _ _))
  · have h1 : t * v ≤ a * v := by nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hv)]
    rcases le_total 0 a with h0 | h0
    · have h2 : a * v ≤ a * h := by nlinarith [mul_nonneg h0 (sub_nonneg.2 hh)]
      exact le_trans (le_trans h1 h2) (le_trans (le_max_right _ _) (le_max_left _ _))
    · have h2 : a * v ≤ a * l := by nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 hl)]
      exact le_trans (le_trans h1 h2) (le_trans (le_max_left _ _) (le_max_left _ _))

lemma encl_spec (a b : ℚ) (f : CPoly ℚ) (t : ℝ) (ha : (a : ℝ) ≤ t) (hb : t ≤ (b : ℝ)) :
    (((encl a b f).1 : ℚ) : ℝ) ≤ ev f t ∧ ev f t ≤ (((encl a b f).2 : ℚ) : ℝ) := by
  induction f with
  | nil => simp [encl]
  | cons c f ih =>
    obtain ⟨hl, hh⟩ := ih
    have e1 : (encl a b (c :: f)).1 = c + min (min (a * (encl a b f).1) (a * (encl a b f).2))
        (min (b * (encl a b f).1) (b * (encl a b f).2)) := rfl
    have e2 : (encl a b (c :: f)).2 = c + max (max (a * (encl a b f).1) (a * (encl a b f).2))
        (max (b * (encl a b f).1) (b * (encl a b f).2)) := rfl
    rw [e1, e2, ev_cons]
    push_cast
    constructor
    · have := mul_lower (a : ℝ) b _ _ t (ev f t) ha hb hl hh
      linarith
    · have := mul_upper (a : ℝ) b _ _ t (ev f t) ha hb hl hh
      linarith

/-! ### Bisection -/

/-- A cover of `[a, b]` by at most `2^k` intervals accepted by `leaf`; `bad` (not trusted) stops
the bisection of an interval early. -/
def cover (leaf bad : ℚ → ℚ → Bool) : ℕ → ℚ → ℚ → Bool
  | 0, a, b => leaf a b
  | k + 1, a, b => leaf a b ||
      (!bad a b && cover leaf bad k a ((a + b) / 2) && cover leaf bad k ((a + b) / 2) b)

lemma cover_spec {P : ℝ → Prop} {leaf bad : ℚ → ℚ → Bool}
    (hleaf : ∀ a b, leaf a b = true → ∀ t : ℝ, (a : ℝ) ≤ t → t ≤ (b : ℝ) → P t) :
    ∀ (k : ℕ) (a b : ℚ), cover leaf bad k a b = true →
      ∀ t : ℝ, (a : ℝ) ≤ t → t ≤ (b : ℝ) → P t := by
  intro k
  induction k with
  | zero =>
    intro a b h
    simp only [cover] at h
    exact hleaf a b h
  | succ k ih =>
    intro a b h t ha hb
    simp only [cover, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨_, h1⟩, h2⟩
    · exact hleaf a b h t ha hb
    · rcases le_total t (((a + b) / 2 : ℚ) : ℝ) with hm | hm
      · exact ih a _ h1 t ha hm
      · exact ih _ b h2 t hm hb

/-! ### Rays -/

/-- A lower bound of `f` on `[B, ∞)` (`0 ≤ B`): Horner at `B` while the partial values are
non-negative. -/
def rayLB (B : ℚ) : CPoly ℚ → Option ℚ
  | [] => some 0
  | c :: f =>
    match rayLB B f with
    | some l => if 0 ≤ l then some (c + B * l) else none
    | none => none

lemma rayLB_spec (B : ℚ) (hB : 0 ≤ B) (f : CPoly ℚ) :
    ∀ l : ℚ, rayLB B f = some l → ∀ t : ℝ, (B : ℝ) ≤ t → (l : ℝ) ≤ ev f t := by
  induction f with
  | nil =>
    intro l h t _
    simp [rayLB] at h
    subst h
    simp
  | cons c f ih =>
    intro l h t ht
    cases hr : rayLB B f with
    | none => simp [rayLB, hr] at h
    | some l' =>
      by_cases h0 : 0 ≤ l'
      · simp [rayLB, hr, h0] at h
        subst h
        have h1 := ih l' hr t ht
        have hB' : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
        have h0' : (0 : ℝ) ≤ (l' : ℝ) := by exact_mod_cast h0
        have h2 : (B : ℝ) * (l' : ℝ) ≤ t * ev f t := mul_le_mul ht h1 h0' (le_trans hB' ht)
        rw [ev_cons]
        push_cast
        linarith
      · simp [rayLB, hr, h0] at h

/-- `f(-x)`. -/
def refl : CPoly ℚ → CPoly ℚ
  | [] => []
  | c :: f => c :: CPoly.neg (refl f)

lemma ev_refl (f : CPoly ℚ) (t : ℝ) : ev (refl f) t = ev f (-t) := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    simp only [refl, ev_cons, ev_neg, ih]
    ring

/-- `0 < o` on `[B, ∞)`. -/
def rayPos (B : ℚ) (o : CPoly ℚ) : Bool :=
  match rayLB B o with
  | some l => decide (0 < l)
  | none => false

/-- `g ≤ 0` on `[B, ∞)`. -/
def rayNonpos (B : ℚ) (g : CPoly ℚ) : Bool :=
  match rayLB B (CPoly.neg g) with
  | some l => decide (0 ≤ l)
  | none => false

lemma rayPos_spec (B : ℚ) (hB : 0 ≤ B) (o : CPoly ℚ) (h : rayPos B o = true) (t : ℝ)
    (ht : (B : ℝ) ≤ t) : 0 < ev o t := by
  unfold rayPos at h
  cases hr : rayLB B o with
  | none => simp [hr] at h
  | some l =>
    simp [hr] at h
    have h2 := rayLB_spec B hB o l hr t ht
    have h3 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast h
    linarith

lemma rayNonpos_spec (B : ℚ) (hB : 0 ≤ B) (g : CPoly ℚ) (h : rayNonpos B g = true) (t : ℝ)
    (ht : (B : ℝ) ≤ t) : ev g t ≤ 0 := by
  unfold rayNonpos at h
  cases hr : rayLB B (CPoly.neg g) with
  | none => simp [hr] at h
  | some l =>
    simp [hr] at h
    have h2 := rayLB_spec B hB (CPoly.neg g) l hr t ht
    have h3 : (0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast h
    rw [ev_neg] at h2
    linarith

/-! ### The certificate -/

/-- What is certified at a point: some `o` is positive or some domain polynomial is not. -/
def Q (gs os : List (CPoly ℚ)) (t : ℝ) : Prop :=
  (∃ o ∈ os, 0 < ev o t) ∨ (∃ g ∈ gs, ev g t ≤ 0)

/-- The test of an interval `[a, b]`. -/
def leaf (gs os : List (CPoly ℚ)) (a b : ℚ) : Bool :=
  os.any (fun o ↦ decide (0 < (encl a b o).1)) || gs.any (fun g ↦ decide ((encl a b g).2 ≤ 0))

lemma leaf_spec (gs os : List (CPoly ℚ)) (a b : ℚ) (h : leaf gs os a b = true) (t : ℝ)
    (ha : (a : ℝ) ≤ t) (hb : t ≤ (b : ℝ)) : Q gs os t := by
  simp only [leaf, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨o, ho, h1⟩ | ⟨g, hg, h1⟩
  · refine Or.inl ⟨o, ho, ?_⟩
    have h2 := (encl_spec a b o t ha hb).1
    have h3 : (0 : ℝ) < (((encl a b o).1 : ℚ) : ℝ) := by exact_mod_cast h1
    linarith
  · refine Or.inr ⟨g, hg, ?_⟩
    have h2 := (encl_spec a b g t ha hb).2
    have h3 : (((encl a b g).2 : ℚ) : ℝ) ≤ 0 := by exact_mod_cast h1
    linarith

/-- The test of the ray `[B, ∞)`. -/
def rayLeaf (gs os : List (CPoly ℚ)) (B : ℚ) : Bool :=
  os.any (rayPos B) || gs.any (rayNonpos B)

lemma rayLeaf_spec (gs os : List (CPoly ℚ)) (B : ℚ) (hB : 0 ≤ B)
    (h : rayLeaf gs os B = true) (t : ℝ) (ht : (B : ℝ) ≤ t) : Q gs os t := by
  simp only [rayLeaf, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨o, ho, h1⟩ | ⟨g, hg, h1⟩
  · exact Or.inl ⟨o, ho, rayPos_spec B hB o h1 t ht⟩
  · exact Or.inr ⟨g, hg, rayNonpos_spec B hB g h1 t ht⟩

lemma Q_refl (gs os : List (CPoly ℚ)) (t : ℝ) (h : Q (gs.map refl) (os.map refl) (-t)) :
    Q gs os t := by
  rcases h with ⟨o, ho, h1⟩ | ⟨g, hg, h1⟩
  · rcases List.mem_map.1 ho with ⟨o', ho', rfl⟩
    rw [ev_refl, neg_neg] at h1
    exact Or.inl ⟨o', ho', h1⟩
  · rcases List.mem_map.1 hg with ⟨g', hg', rfl⟩
    rw [ev_refl, neg_neg] at h1
    exact Or.inr ⟨g', hg', h1⟩

/-- A candidate `(o, h, m)` for `A` on the domain `gs`: `A m = o h²` as polynomials, with
`m = 1` or `m ∈ gs`. -/
def candOK (gs : List (CPoly ℚ)) (A : CPoly ℚ) (c : CPoly ℚ × CPoly ℚ × CPoly ℚ) : Bool :=
  (decide (c.2.2 = [1]) || decide (c.2.2 ∈ gs)) &&
    CPoly.beq (CPoly.mul A c.2.2) (CPoly.mul c.1 (CPoly.mul c.2.1 c.2.1))

lemma candOK_spec (gs : List (CPoly ℚ)) (A : CPoly ℚ) (c : CPoly ℚ × CPoly ℚ × CPoly ℚ)
    (h : candOK gs A c = true) (t : ℝ) (hd : ∀ g ∈ gs, 0 < ev g t) (ho : 0 < ev c.1 t) :
    0 ≤ ev A t := by
  simp only [candOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hm, hb⟩ := h
  have he := ev_beq _ _ hb t
  rw [ev_mul, ev_mul, ev_mul] at he
  have hm' : 0 < ev c.2.2 t := by
    rcases hm with hm | hm
    · rw [hm]
      simp
    · exact hd _ hm
  by_contra hneg
  have hneg' : ev A t < 0 := not_le.1 hneg
  have h1 : ev A t * ev c.2.2 t < 0 := mul_neg_of_neg_of_pos hneg' hm'
  have h2 : 0 ≤ ev c.1 t * (ev c.2.1 t * ev c.2.1 t) :=
    mul_nonneg (le_of_lt ho) (mul_self_nonneg _)
  linarith

/-- The value of a coefficient list at a rational point. -/
def evQ (f : CPoly ℚ) (t : ℚ) : ℚ := f.foldr (fun a acc ↦ a + t * acc) 0

/-- (Not trusted: it only stops the bisection.) The middle of `[a, b]` is a point of the domain
where `A < 0`. -/
def badMid (gs : List (CPoly ℚ)) (A : CPoly ℚ) (a b : ℚ) : Bool :=
  let m := (a + b) / 2
  decide (evQ A m < 0) && gs.all fun g ↦ decide (0 < evQ g m)

/-- **The sign certificate**: the candidates are valid, `[-B, B]` is covered by accepted
intervals, and the rays `t ≥ B`, `t ≤ -B` are accepted. -/
def posCert (gs : List (CPoly ℚ)) (A : CPoly ℚ) (cands : List (CPoly ℚ × CPoly ℚ × CPoly ℚ))
    (B : ℚ) (fuel : ℕ) : Bool :=
  cands.all (candOK gs A) && decide (0 ≤ B) &&
    rayLeaf gs (cands.map (·.1)) B &&
    rayLeaf (gs.map refl) ((cands.map (·.1)).map refl) B &&
    cover (leaf gs (cands.map (·.1))) (badMid gs A) fuel (-B) B

/-- **`posCert` is sound**: at every real point where all the polynomials of `gs` are positive,
`A` is non-negative. -/
theorem posCert_spec (gs : List (CPoly ℚ)) (A : CPoly ℚ)
    (cands : List (CPoly ℚ × CPoly ℚ × CPoly ℚ)) (B : ℚ) (fuel : ℕ)
    (h : posCert gs A cands B fuel = true) (t : ℝ) (hd : ∀ g ∈ gs, 0 < ev g t) :
    0 ≤ ev A t := by
  simp only [posCert, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc, hB⟩, hr1⟩, hr2⟩, hcov⟩ := h
  have hQ : Q gs (cands.map (·.1)) t := by
    rcases le_total t (-(B : ℝ)) with h1 | h1
    · apply Q_refl
      exact rayLeaf_spec _ _ B hB hr2 (-t) (by linarith)
    · rcases le_total t (B : ℝ) with h2 | h2
      · exact cover_spec (P := Q gs (cands.map (·.1))) (leaf_spec gs _) fuel (-B) B hcov t
          (by push_cast; linarith) h2
      · exact rayLeaf_spec _ _ B hB hr1 t h2
  rcases hQ with ⟨o, ho, h1⟩ | ⟨g, hg, h1⟩
  · rcases List.mem_map.1 ho with ⟨c, hc', rfl⟩
    exact candOK_spec gs A c (hc c hc') t hd h1
  · exact absurd (hd g hg) (not_lt.2 h1)

/-- `posCert_spec` for the polynomials of Mathlib (evaluated in `ℝ` through `ℚ → ℝ`): where every `g ∈ gs` is positive at the real
point `t`, `0 ≤ A(t)`. -/
theorem posCert_eval₂ (gs : List (CPoly ℚ)) (A : CPoly ℚ)
    (cands : List (CPoly ℚ × CPoly ℚ × CPoly ℚ)) (B : ℚ) (fuel : ℕ)
    (h : posCert gs A cands B fuel = true) (t : ℝ)
    (hd : ∀ g ∈ gs, 0 < Polynomial.eval₂ (Rat.castHom ℝ) t (CPoly.toPoly g)) :
    0 ≤ Polynomial.eval₂ (Rat.castHom ℝ) t (CPoly.toPoly A) := by
  rw [← ev_eq_eval₂]
  exact posCert_spec gs A cands B fuel h t fun g hg ↦ by
    rw [ev_eq_eval₂]
    exact hd g hg

end RTB.RealSign

